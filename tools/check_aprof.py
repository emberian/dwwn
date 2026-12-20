#!/usr/bin/env python3
"""Cross-check APRF v1 fixtures with the emitted C verifier on Linux."""
import argparse
import ctypes
from pathlib import Path
import re
import subprocess
import tempfile


def run(*args):
    subprocess.run(args, check=True)


def stack_check(graph):
    """Check cumulative stack, including all non-inlined helpers in this object."""
    text = graph.read_text()
    frames = {name: int(size) for name, size in re.findall(
        r'node: \{ title: "([^"]+)" label: "[^"]*?([0-9]+) bytes \((?:static|dynamic,bounded)\)', text)}
    calls = {}
    edges = re.findall(r'edge: \{ sourcename: "([^"]+)" targetname: "([^"]+)"', text)
    if not edges or len(edges) != text.count("edge: {"):
        raise ValueError("cannot read GCC stack usage graph")
    for caller, callee in edges:
        calls.setdefault(caller, set()).add(callee)

    def depth(name, path):
        if name in path or name not in frames:
            raise ValueError(("unbounded or missing stack frame", path, name))
        below = max((depth(t, path + [name]) for t in calls.get(name, ())), default=0)
        return frames[name] + below

    for root in ("aurora_verify_aprof",
                 "aurora_verify_circuit384", "aurora_verify_circuit384_with_scratch"):
        size = depth(root, [])
        if size >= 3000:
            raise AssertionError((root, size, "stack budget exceeded"))
        print(f"{root} cumulative stack bound {size} bytes", flush=True)


def check(directory, source, pclmul):
    flags = ['gcc', '-O3', '-std=c99', '-Wall', '-Werror']
    if pclmul:
        flags.append('-mpclmul')
    print(' '.join(flags), flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for opt in ('-O2', '-O3'):
            run(*flags, opt, '-pedantic', '-ffreestanding', '-fcallgraph-info=su', '-Wvla',
                '-c', source, '-o', root / 'verify.o')
            stack_check(root / 'verify.ci')
            # Link without any C runtime. This resolves the linker's own TLS
            # address table and rejects calls to external helpers.
            run('ld', '-static', '--no-undefined', '-e', 'aurora_verify_circuit384',
                root / 'verify.o', '-o', root / 'freestanding')
            imports = subprocess.check_output(['nm', '-u', root / 'freestanding'], text=True)
            if imports.strip():
                raise AssertionError(('freestanding imports', imports))
        run(*flags, '-DAURORA_APROF_MAIN', source, '-o', root / 'verify')
        run(*flags, '-shared', '-fPIC', source, '-o', root / 'verify.so')
        verify = ctypes.CDLL(str(root / 'verify.so')).aurora_verify_aprof
        verify.argtypes = (ctypes.c_void_p, ctypes.c_size_t)
        verify.restype = ctypes.c_int
        for w in range(1, 4):
            for m in range(1, 4):
                path = directory / f'w{w}-m{m}.aprof'
                raw = path.read_bytes()
                if not 26 < len(raw) < 46080 or raw[:5] != b'APRF\x01':
                    raise ValueError(path)
                run(root / 'verify', path)
                offset, tags, payloads = 5, [], []
                for tag in range(1, 8):
                    size = int.from_bytes(raw[offset+1:offset+3], 'little')
                    if raw[offset] != tag or not size:
                        raise ValueError((path, tag, offset))
                    tags.append(offset)
                    payloads.append(offset+3+size//2)
                    offset += 3+size
                if offset != len(raw) or raw[8:10] != bytes([w, m]):
                    raise ValueError((path, offset))
                bad = root / 'flip.aprof'
                def reject_file(index):
                    buf = bytearray(raw)
                    buf[index] ^= 128 if index in tags else 1
                    bad.write_bytes(buf)
                    rc = subprocess.run([root / 'verify', bad]).returncode
                    if not 0 < rc < 64:
                        raise RuntimeError((path, index, rc))
                    return rc
                tag_rc = list(map(reject_file, tags))
                body_rc = list(map(reject_file, payloads))
                print(f'{path.name} {len(raw)} bytes rc=0 tag_rc={tag_rc} payload_rc={body_rc}', flush=True)
                # Check all bits in-process, including the length bytes, magic and version.
                for i in range(len(raw)):
                    if not verify(raw, i):
                        raise RuntimeError((path, 'truncation', i))
                    for bit in range(8):
                        mutated = raw[:i] + bytes([raw[i] ^ (1 << bit)]) + raw[i+1:]
                        if not verify(mutated, len(raw)):
                            raise RuntimeError((path, i, bit))
                if not verify(raw + b'\x00', len(raw)+1):
                    raise RuntimeError((path, 'trailing data'))
                print(f'{len(raw)*8} bit flips and {len(raw)+1} length mutations rejected', flush=True)


def check_lean(directory, executable):
    """Use the actual CLI and require one rejection per file in every batch."""
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for w in range(1, 4):
            for m in range(1, 4):
                path = directory / f'w{w}-m{m}.aprof'
                run(executable, path)
                raw = path.read_bytes()
                for start in range(0, 8 * len(raw), 256):
                    paths = []
                    for bit in range(start, min(start+256, 8*len(raw))):
                        modified = bytearray(raw)
                        modified[bit//8] ^= 1 << (bit % 8)
                        bad = root / f'{bit-start}.aprof'
                        bad.write_bytes(modified)
                        paths.append(bad)
                    result = subprocess.run([executable, *paths], capture_output=True, text=True)
                    expected = [f'FAIL {p}' for p in paths]
                    if result.returncode != 1 or result.stdout or result.stderr.splitlines() != expected:
                        raise RuntimeError((path, start, result.returncode, result.stdout, result.stderr[:400]))
                print(f'{path.name} Lean rejected {8*len(raw)} bit flips', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('source', type=Path)
    parser.add_argument('--lean', type=Path, help='Also run all single-bit flips through aurora-verify')
    options = parser.parse_args()
    if options.lean:
        check_lean(options.directory, options.lean)
    for mode in [True, False]:
        check(options.directory, options.source, mode)
