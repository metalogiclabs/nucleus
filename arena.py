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
    """Refute membership mismatches and duplicate declarations by resolved name.

    Compare membership sets independently of export row order. Name aliases
    share one identity, while string and numeric components remain distinct.
    Unresolved or ambiguous names confer no rejection authority.
    """
    try:
        header = json.loads(raw.split(b"\n", 1)[0], object_pairs_hook=_unique_object)
        if header["meta"]["format"]["version"] not in ("3.1.0", "3.2.0"):
            return None
    except (ValueError, TypeError, KeyError, RecursionError):
        return None
    table = {0: 0}
    canonical = {}
    declared = set()
    def nat(x):
        return type(x) is int and x >= 0
    def resolve(xs):
        if not isinstance(xs, list) or not all(nat(x) and x in table and x != 0 for x in xs):
            return None
        return [table[x] for x in xs]
    for line in raw.split(b"\n")[1:]:
        try:
            row = json.loads(line, object_pairs_hook=_unique_object)
            if not isinstance(row, dict):
                return None
            declarations = []
            if "in" in row:
                i = row["in"]
                if not nat(i) or i in table or i == 0:
                    return None
                if set(row) == {"in", "str"}:
                    part = row["str"]
                    if not isinstance(part, dict) or set(part) != {"pre", "str"} or type(part["str"]) is not str:
                        return None
                    tag, value = "str", part["str"]
                elif set(row) == {"in", "num"}:
                    part = row["num"]
                    if not isinstance(part, dict) or set(part) != {"pre", "i"} or not nat(part["i"]):
                        return None
                    tag, value = "num", part["i"]
                else:
                    return None
                pre = part["pre"]
                if not nat(pre) or pre not in table:
                    return None
                key = (table[pre], tag, value)
                table[i] = canonical.setdefault(key, len(canonical) + 1)
            elif set(row) == {"inductive"}:
                block = row["inductive"]
                types, recs = block["types"], block["recs"]
                if not isinstance(types, list) or not isinstance(recs, list) or not types:
                    return None
                names = resolve([item["name"] for item in types])
                if names is None:
                    return None
                if len(set(names)) != len(names):
                    return "duplicate-declaration-name"
                all_lists = [resolve(item["all"]) for item in types + recs]
                if any(xs is None for xs in all_lists):
                    return None
                if any(set(xs) != set(names) for xs in all_lists):
                    return "inductive-block-membership-mismatch"
                ctors = block["ctors"]
                if not isinstance(ctors, list):
                    return None
                declarations = types + ctors + recs
            elif len(row) == 1 and next(iter(row)) in ("def", "thm", "axiom", "quot"):
                declarations = [next(iter(row.values()))]
            if not all(isinstance(item, dict) for item in declarations):
                return None
            introduced = resolve([item.get("name") for item in declarations])
            if introduced is None:
                return None
            for name in introduced:
                if name in declared:
                    return "duplicate-declaration-name"
                declared.add(name)
        except (ValueError, TypeError, KeyError, RecursionError):
            return None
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


def entrypoint():
    # Operational exceptions do not establish malformed input or a false
    # judgment. Python's default exception exit (1) is the Arena REJECT code.
    try:
        return main()
    except Exception as error:
        try:
            print(f"NUCLEUS_EXPORT_ERROR: {type(error).__name__}", file=sys.stderr)
        except Exception:
            pass
        return 3


if __name__ == "__main__":
    sys.exit(entrypoint())
