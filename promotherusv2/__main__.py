#!/usr/bin/env python3
"""CLI: python3 -m promotherusv2 <input.lua> [-o <output.lua>] [--report]"""
import argparse
import sys
import time

from .deobfuscate import deobfuscate_source


def main(argv=None):
    ap = argparse.ArgumentParser(prog="promotherusv2", description="Deobfuscate Prometheus-obfuscated Lua")
    ap.add_argument("input", help="obfuscated Lua file")
    ap.add_argument("-o", "--output", help="output file (default: <input>.deobfuscated.lua)")
    ap.add_argument("--report", action="store_true", help="print pass report to stderr")
    args = ap.parse_args(argv)

    with open(args.input, "rb") as f:
        src = f.read().decode("latin-1")
    logs = []
    t0 = time.time()
    try:
        out = deobfuscate_source(src, log=logs.append)
    except Exception as e:
        print(f"promotherusv2: failed: {e}", file=sys.stderr)
        if args.report:
            import traceback
            traceback.print_exc()
        return 1
    if args.report:
        print(f"promotherusv2: {len(src)} -> {len(out)} bytes in {time.time()-t0:.2f}s", file=sys.stderr)
        for msg in logs:
            print(f"  pass: {msg}", file=sys.stderr)
    out_path = args.output or (args.input[:-4] + ".deobfuscated.lua" if args.input.endswith(".lua") else args.input + ".deobfuscated")
    with open(out_path, "w", encoding="latin-1") as f:
        f.write(out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
