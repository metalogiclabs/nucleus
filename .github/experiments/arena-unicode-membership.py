#!/usr/bin/env python3
"""Frozen Arena launch configuration for the independent Nucleus checker.

Inputs reaching the kernel are passed unchanged. A witnessed invalid Unicode
encoding or inductive-block membership mismatch is rejected at the transport boundary. Inputs beyond this release's byte allowance
are explicitly declined before invoking the checker. No input names, hashes,
expected verdicts, or external proof checkers are consulted at runtime.
"""
import json
import os
import re
from pathlib import Path
import subprocess
import sys

MAX_INPUT_BYTES = 10 * 1024 * 1024
_SURROGATE_ESCAPE = re.compile(rb"\\u[dD][89a-fA-F][0-9a-fA-F]{2}")

def unicode_refutation(raw):
    """Reject only a witnessed violation of Unicode scalar syntax.

    Valid JSON escapes, paired UTF-16 escapes and escaped NUL are not
    rewritten. Other parse failures remain the kernel's business.
    """
    try:
        raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError:
        return "invalid-utf8"
    if not _SURROGATE_ESCAPE.search(raw):
        return None
    for line in raw.split(b"\n"):
        if not _SURROGATE_ESCAPE.search(line):
            continue
        try:
            tree = json.loads(line, object_pairs_hook=list,
                              parse_int=lambda _: None, parse_float=lambda _: None)
        except (ValueError, RecursionError):
            continue
        stack = [tree]
        while stack:
            value = stack.pop()
            if isinstance(value, str):
                if any(0xD800 <= ord(c) <= 0xDFFF for c in value):
                    return "unpaired-json-surrogate"
            elif isinstance(value, (list, tuple)):
                stack.extend(value)
    return None


def _unique_object(pairs):
    out = {}
    for key, value in pairs:
        if key in out:
            raise ValueError("duplicate JSON key")
        out[key] = value
    return out


def membership_refutation(raw):
    """In an NDJSON inductive block, every supplied type and recursor's
    `all` list must equal the ordered list of the block's type names.
    Refute only a concrete mismatch between well-formed integer lists.
    Missing or otherwise malformed fields are left to the core.
    """
    try:
        header = json.loads(raw.split(b"\n", 1)[0], object_pairs_hook=_unique_object)
        if header["meta"]["format"]["version"] not in ("3.1.0", "3.2.0"):
            return None
    except (ValueError, TypeError, KeyError, RecursionError):
        return None
    def ids(xs):
        return isinstance(xs, list) and all(type(x) is int and x > 0 for x in xs)
    for line in raw.split(b"\n"):
        # Fast filter for the literal exporter key; escaped keys are left
        # to the independent core rather than decoded by a second path.
        if b'"inductive"' not in line:
            continue
        try:
            row = json.loads(line, object_pairs_hook=_unique_object)
            if not isinstance(row, dict) or set(row) != {"inductive"}:
                continue
            block = row["inductive"]
            types, recs = block["types"], block["recs"]
            if not isinstance(types, list) or not isinstance(recs, list) or not types:
                continue
            names = [item["name"] for item in types]
            if not ids(names) or len(set(names)) != len(names):
                continue
            if any(not isinstance(item, dict) or not ids(item.get("all")) for item in types + recs):
                continue
            if any(item["all"] != names for item in types + recs):
                return "inductive-block-membership-mismatch"
        except (ValueError, TypeError, KeyError, RecursionError):
            continue
    return None


def main():
    root = Path(__file__).resolve().parent
    raw = sys.stdin.buffer.read(MAX_INPUT_BYTES + 1)
    if len(raw) > MAX_INPUT_BYTES:
        print("NUCLEUS_DECLINED: input byte allowance", file=sys.stderr)
        return 2
    reason = unicode_refutation(raw) or membership_refutation(raw)
    if reason is not None:
        print(f"NUCLEUS_EXPORT_REFUTATION: {reason}", file=sys.stderr)
        return 1
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(("NUCLEUS_", "METATRON_"))}
    env.update(json.loads((root / "arena-flags.json").read_text()))
    # Preserve the binary's raw verdict, including errors or termination.
    proc = subprocess.run([str(root / "target/release/metatron-kernel")],
                          input=raw, env=env)
    return proc.returncode if proc.returncode >= 0 else 128 - proc.returncode


if __name__ == "__main__":
    sys.exit(main())
