#!/usr/bin/env python3
"""
Tiny zero-dependency LAN server for `auroradoc` (`docs/map/walkthrough.html`).

Features:
- Listens on `0.0.0.0:8437` (configurable via `--host` / `--port`) with transparent gzip compression;
- Injects a tiny SSE live-reload client (`/__auroradoc/events`) over HTTP without mutating
  `docs/map/walkthrough.html` on disk, hot-reloading every connected LAN browser tab whenever
  `walkthrough.html` is regenerated while preserving `window.location.hash` / scroll state;
- Provides a strictly path-jailed read-only source preview endpoint
  `/__auroradoc/source?repo=<alias>&path=<relpath>&L=<start>-<end>` for `dwwn` and local sibling
  ancestor repositories (`../dregg-winter-workshop`, `../qsag`, `../displayed-self`, `../obend`,
  `../trjitt`, `../dragons-net`, `../minidregg`, `../fn`) so LAN devices without `file://` access
  can inspect primary `.lean` and `.rs` files directly.
"""

from __future__ import annotations

import argparse
import gzip
import html
import json
import os
import socket
import subprocess
import sys
import threading
import time
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, urlparse


REPO_ROOT = Path(__file__).resolve().parent.parent
WALKTHROUGH_HTML = REPO_ROOT / "docs" / "map" / "walkthrough.html"

ALLOWED_REPOS: dict[str, Path] = {
    "dwwn": REPO_ROOT,
    "dww": REPO_ROOT.parent / "dregg-winter-workshop",
    "dregg-winter-workshop": REPO_ROOT.parent / "dregg-winter-workshop",
    "qsag": REPO_ROOT.parent / "qsag",
    "displayed-self": REPO_ROOT.parent / "displayed-self",
    "obend": REPO_ROOT.parent / "obend",
    "trjitt": REPO_ROOT.parent / "trjitt",
    "dragons-net": REPO_ROOT.parent / "dragons-net",
    "minidregg": REPO_ROOT.parent / "minidregg",
    "fn": REPO_ROOT.parent / "fn",
    "lean-audit-kit": REPO_ROOT.parent / "lean-audit-kit",
}

ALLOWED_EXTS = {".lean", ".rs", ".toml", ".md", ".py", ".c", ".h", ".S", ".comp"}

LIVE_RELOAD_SNIPPET = b"""
<script>
(function() {
  try {
    const es = new EventSource('/__auroradoc/events');
    let knownStamp = null;
    es.onmessage = function(ev) {
      if (!ev.data) return;
      if (knownStamp === null) { knownStamp = ev.data; return; }
      if (ev.data !== knownStamp) {
        knownStamp = ev.data;
        window.location.reload();
      }
    };
  } catch (_) {}
})();
</script>
"""


def current_stamp() -> str:
    try:
        st = WALKTHROUGH_HTML.stat()
        return f"{st.st_mtime_ns}:{st.st_size}"
    except FileNotFoundError:
        return "missing"


def discover_lan_ips() -> list[str]:
    ips: list[str] = []
    try:
        out = subprocess.check_output(["ifconfig"], text=True, stderr=subprocess.DEVNULL)
        for line in out.splitlines():
            line = line.strip()
            if line.startswith("inet "):
                parts = line.split()
                if len(parts) >= 2 and parts[1] != "127.0.0.1":
                    if parts[1] not in ips:
                        ips.append(parts[1])
    except Exception:
        pass
    if not ips:
        try:
            s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
            s.connect(("10.255.255.255", 1))
            ips.append(s.getsockname()[0])
            s.close()
        except Exception:
            pass
    return ips


class AuroradocHandler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, fmt: str, *args: object) -> None:
        sys.stderr.write(f"[auroradoc] {self.address_string()} - {fmt % args}\n")

    def _send_bytes(
        self,
        body: bytes,
        content_type: str,
        status: int = HTTPStatus.OK,
        allow_gzip: bool = True,
    ) -> None:
        accept_enc = self.headers.get("Accept-Encoding", "")
        use_gz = allow_gzip and "gzip" in accept_enc and len(body) > 1024
        payload = gzip.compress(body, compresslevel=5) if use_gz else body
        self.send_response(status)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(payload)))
        self.send_header("Cache-Control", "no-cache")
        if use_gz:
            self.send_header("Content-Encoding", "gzip")
        self.end_headers()
        self.wfile.write(payload)

    def do_GET(self) -> None:
        parsed = urlparse(self.path)
        route = parsed.path

        if route in ("/", "/index.html", "/walkthrough.html", "/docs/map/walkthrough.html"):
            if not WALKTHROUGH_HTML.exists():
                self._send_bytes(
                    b"<h1>walkthrough.html is currently rebuilding...</h1>",
                    "text/html; charset=utf-8",
                    status=HTTPStatus.SERVICE_UNAVAILABLE,
                )
                return
            raw = WALKTHROUGH_HTML.read_bytes()
            idx = raw.rfind(b"</body>")
            if idx != -1:
                raw = raw[:idx] + LIVE_RELOAD_SNIPPET + raw[idx:]
            else:
                raw = raw + LIVE_RELOAD_SNIPPET
            self._send_bytes(raw, "text/html; charset=utf-8")
            return

        if route == "/__auroradoc/health":
            info = {
                "ok": True,
                "stamp": current_stamp(),
                "bytes": WALKTHROUGH_HTML.stat().st_size if WALKTHROUGH_HTML.exists() else 0,
                "availableRepos": [k for k, p in ALLOWED_REPOS.items() if p.is_dir()],
            }
            self._send_bytes(
                json.dumps(info, indent=2).encode("utf-8"),
                "application/json; charset=utf-8",
            )
            return

        if route == "/__auroradoc/events":
            self.send_response(HTTPStatus.OK)
            self.send_header("Content-Type", "text/event-stream; charset=utf-8")
            self.send_header("Cache-Control", "no-cache")
            self.send_header("Connection", "keep-alive")
            self.end_headers()
            last = None
            try:
                while True:
                    st = current_stamp()
                    if st != last:
                        last = st
                        msg = f"data: {st}\n\n".encode("utf-8")
                        self.wfile.write(msg)
                        self.wfile.flush()
                    else:
                        self.wfile.write(b": keepalive\n\n")
                        self.wfile.flush()
                    time.sleep(1.5)
            except (BrokenPipeError, ConnectionResetError, OSError):
                return

        if route == "/__auroradoc/source":
            qs = parse_qs(parsed.query)
            repo_key = (qs.get("repo") or ["dwwn"])[0]
            rel_str = (qs.get("path") or [""])[0].lstrip("/")
            line_spec = (qs.get("L") or [""])[0]

            base = ALLOWED_REPOS.get(repo_key)
            if base is None or not base.is_dir() or not rel_str:
                self._send_bytes(
                    b"Unknown or unavailable repository alias.",
                    "text/plain; charset=utf-8",
                    status=HTTPStatus.NOT_FOUND,
                )
                return

            try:
                base_resolved = base.resolve()
                target = (base_resolved / rel_str).resolve()
                if not target.is_relative_to(base_resolved) or not target.is_file():
                    raise ValueError("outside root")
            except Exception:
                self._send_bytes(
                    b"File not found inside repository boundary.",
                    "text/plain; charset=utf-8",
                    status=HTTPStatus.NOT_FOUND,
                )
                return

            if target.suffix not in ALLOWED_EXTS or target.stat().st_size > 4_000_000:
                self._send_bytes(
                    b"Unsupported file extension or file > 4 MB.",
                    "text/plain; charset=utf-8",
                    status=HTTPStatus.FORBIDDEN,
                )
                return

            hi_start, hi_end = 0, 0
            if line_spec:
                parts = line_spec.lstrip("Ll").split("-")
                try:
                    hi_start = int(parts[0])
                    hi_end = int(parts[1].lstrip("Ll")) if len(parts) > 1 else hi_start
                except ValueError:
                    hi_start, hi_end = 0, 0

            lines = target.read_text(encoding="utf-8", errors="replace").splitlines()
            rows: list[str] = []
            for ln, text in enumerate(lines, 1):
                cls = " class='hi'" if (hi_start and hi_start <= ln <= hi_end) else ""
                rows.append(
                    f"<tr id='L{ln}'{cls}><td class='ln'><a href='#L{ln}'>{ln}</a></td>"
                    f"<td class='src'>{html.escape(text)}</td></tr>"
                )
            page = (
                "<!DOCTYPE html><html><head><meta charset='utf-8'>"
                f"<title>{html.escape(repo_key)}/{html.escape(rel_str)}</title>"
                "<style>"
                "body{background:#0a0e16;color:#e2e8f0;font:12.5px/1.45 'JetBrains Mono','SF Mono',monospace;margin:0}"
                "header{position:sticky;top:0;background:#0f1522;border-bottom:1px solid #1e293b;padding:10px 16px;"
                "display:flex;justify-content:space-between;align-items:center}"
                "a{color:#38bdf8;text-decoration:none} table{border-collapse:collapse;width:100%}"
                "td.ln{width:56px;text-align:right;padding:0 12px;color:#64748b;user-select:none;border-right:1px solid #1e293b}"
                "td.src{white-space:pre;padding:0 14px} tr.hi{background:rgba(56,189,248,0.16)}"
                "</style></head><body>"
                f"<header><div><strong>{html.escape(repo_key)}</strong> :: {html.escape(rel_str)} "
                f"({len(lines)} lines)</div><a href='/'>← Back to auroradoc</a></header>"
                f"<table>{''.join(rows)}</table>"
                + (f"<script>document.getElementById('L{hi_start}')?.scrollIntoView({{block:'center'}});</script>" if hi_start else "")
                + "</body></html>"
            )
            self._send_bytes(page.encode("utf-8"), "text/html; charset=utf-8")
            return

        self._send_bytes(
            b"Not found",
            "text/plain; charset=utf-8",
            status=HTTPStatus.NOT_FOUND,
        )


def main() -> int:
    ap = argparse.ArgumentParser(description="Serve auroradoc over LAN with SSE hot-reload.")
    ap.add_argument("--host", default="0.0.0.0", help="Bind address (default: 0.0.0.0)")
    ap.add_argument("--port", type=int, default=8437, help="TCP port (default: 8437)")
    args = ap.parse_args()

    ThreadingHTTPServer.allow_reuse_address = True
    srv = ThreadingHTTPServer((args.host, args.port), AuroradocHandler)
    urls = [f"http://127.0.0.1:{args.port}/"] + [
        f"http://{ip}:{args.port}/" for ip in discover_lan_ips()
    ]
    print("auroradoc LAN server listening (SSE hot-reload + jailed ancestor source preview):")
    for u in urls:
        print(f"  -> {u}")
    sys.stdout.flush()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        srv.server_close()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
