#!/usr/bin/env python3
"""Thin compatibility shim delegating to `tools/build_walkthrough.py` (auroradoc v2)."""
from __future__ import annotations

import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
WALKTHROUGH = ROOT / "tools" / "build_walkthrough.py"


def main(argv: list[str] | None = None) -> int:
    args = [a for a in (argv if argv is not None else sys.argv[1:]) if a not in ("--root",)]
    return subprocess.call([sys.executable, "-B", str(WALKTHROUGH), *args])


if __name__ == "__main__":
    raise SystemExit(main())
