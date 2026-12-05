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


def declaration_identity_refutation(raw):
    """Check necessary identity constraints on native 3.2 safe declarations.

    Do not treat serialized recursor names as authority: a single
    nonnested family generates its own .rec, regardless of stored
    recursor spelling. No acceptance or inference from a table.
    """
    try:
        lines = raw.splitlines()
        header = json.loads(lines[0], object_pairs_hook=_unique_object)
        if header["meta"]["format"]["version"] != "3.2.0":
            return None
        names = {0: ()}
        admitted = set()
        def resolve(i):
            if type(i) is not int or i == 0:
                raise ValueError("unresolved name")
            return names[i]
        def insert(n):
            if n in admitted:
                return True
            admitted.add(n)
            return False
        for line in lines[1:]:
            row = json.loads(line, object_pairs_hook=_unique_object)
            if not isinstance(row, dict):
                return None
            if "in" in row:
                i = row["in"]
                if type(i) is not int or i <= 0 or i in names:
                    return None
                if set(row) == {"in","str"}:
                    part = row["str"]
                    if set(part) != {"pre","str"} or type(part["str"]) is not str:
                        return None
                    key = ("str", part["str"])
                elif set(row) == {"in","num"}:
                    part = row["num"]
                    if set(part) != {"pre","i"} or type(part["i"]) is not int or part["i"] < 0:
                        return None
                    key = ("num", part["i"])
                else:
                    return None
                pre = part["pre"]
                if type(pre) is not int or pre not in names:
                    return None
                names[i] = names[pre] + (key,)
            elif set(row) == {"def"} or set(row) == {"thm"} or set(row) == {"axiom"}:
                kind = next(iter(row))
                item = row[kind]
                if kind == "def" and item["safety"] != "safe":
                    continue
                if kind == "axiom" and item["isUnsafe"] is not False:
                    continue
                n = resolve(item["name"])
                if kind != "axiom" and [resolve(x) for x in item["all"]] != [n]:
                    return None
                if insert(n):
                    return "duplicate-safe-declaration-name"
            elif set(row) == {"inductive"}:
                b = row["inductive"]
                ts, cs, rs = b["types"], b["ctors"], b["recs"]
                if len(ts) != 1 or ts[0]["isUnsafe"] is not False or ts[0]["numNested"] != 0:
                    # Avoid conclusions across blocks we do not model.
                    return None
                ty = ts[0]
                n = resolve(ty["name"])
                if [resolve(x) for x in ty["all"]] != [n]:
                    return None
                listed = [resolve(x) for x in ty["ctors"]]
                actual = [resolve(c["name"]) for c in cs]
                if listed != actual or any(c["isUnsafe"] is not False or resolve(c["induct"]) != n for c in cs):
                    return None
                # Kernel creates the ordinary recursor even when
                # an incoming record is omitted or misnamed.
                generated = n + (("str", "rec"),)
                for key in [n, *listed, generated]:
                    if insert(key):
                        return "duplicate-generated-declaration-name"
            elif set(row) == {"quot"} or set(row) == {"opaque"}:
                return None
        return None
    except (ValueError, TypeError, KeyError, IndexError, AttributeError, RecursionError):
        return None


def source_scope_refutation(raw):
    """Refute only scope contradictions in actually used safe roots.

    Legacy and renovated exports share binder scope and universe arity.
    A partial/unsafe record is not an admitted safe declaration. Do not
    infer rejection from unreferenced table nodes or unresolved records.
    """
    try:
        lines = raw.splitlines()
        meta = json.loads(lines[0], object_pairs_hook=_unique_object)
        if meta["meta"]["format"]["version"] not in ("3.1.0", "3.2.0"):
            return None
        names = {0: ()}
        levels = {0: ("zero",)}
        expr = {}
        known = {}
        skipped = set()
        budget = 200000
        def idx(i):
            if type(i) is not int or i < 0:
                raise ValueError("invalid index")
            return i
        def n(i):
            if idx(i) == 0:
                raise ValueError("anonymous constant name")
            return names[i]
        def lparams(item):
            return [n(x) for x in item["levelParams"]]
        def root_check(roots, params, local):
            nonlocal budget
            stack = [(idx(x), 0) for x in roots]
            seen, seenl, lev, violations = set(), set(), [], set()
            while stack:
                budget -= 1
                if budget < 0:
                    raise ValueError("scope budget")
                i, d = stack.pop()
                if (i,d) in seen:
                    continue
                seen.add((i,d))
                tag, v = expr[i]
                if tag == "bvar":
                    if idx(v) >= d:
                        violations.add("loose-bound-variable")
                elif tag == "sort":
                    lev.append(idx(v))
                elif tag == "const":
                    name = n(v["name"])
                    us = v["us"]
                    if not isinstance(us,list):
                        raise ValueError("invalid universe vector")
                    lev.extend(map(idx,us))
                    arity = local.get(name,known.get(name))
                    if arity is not None and len(us) != arity:
                        violations.add("constant-universe-arity")
                    if name in skipped and name not in local and name not in known:
                        violations.add("unsafe-constant-in-safe-root")
                elif tag == "app":
                    stack.extend((idx(v[k]),d) for k in ("fn","arg"))
                elif tag in ("forallE","lam"):
                    stack.extend([(idx(v["type"]),d),(idx(v["body"]),d+1)])
                elif tag == "letE":
                    stack.extend([(idx(v["type"]),d),(idx(v["value"]),d),(idx(v["body"]),d+1)])
                elif tag == "proj":
                    stack.append((idx(v["struct"]),d))
                elif tag not in ("natVal","strVal"):
                    raise ValueError("unknown expression")
            while lev:
                budget -= 1
                if budget < 0:
                    raise ValueError("scope budget")
                i = lev.pop()
                if i in seenl:
                    continue
                seenl.add(i)
                tag, *v = levels[i]
                if tag == "param" and n(v[0]) not in params:
                    violations.add("undeclared-universe-in-source-root")
                elif tag in ("succ","max","imax"):
                    lev.extend(map(idx,v))
            return sorted(violations)[0] if violations else None
        for line in lines[1:]:
            row = json.loads(line, object_pairs_hook=_unique_object)
            if not isinstance(row, dict):
                return None
            if "in" in row:
                i = idx(row["in"])
                if i in names:
                    return None
                if set(row) == {"in","str"}:
                    p = row["str"]
                    if set(p) != {"pre","str"} or type(p["str"]) is not str:
                        return None
                    part = ("str",p["str"])
                elif set(row) == {"in","num"}:
                    p = row["num"]
                    if set(p) != {"pre","i"}:
                        return None
                    part = ("num",idx(p["i"]))
                else:
                    return None
                names[i] = names[idx(p["pre"])] + (part,)
            elif "il" in row:
                i = idx(row["il"])
                tag, = set(row)-{"il"}
                v = row[tag]
                if i in levels or tag not in ("param","succ","max","imax"):
                    return None
                if tag == "param":
                    n(v)
                    levels[i] = (tag,v)
                elif tag == "succ":
                    if idx(v) not in levels:
                        return None
                    levels[i] = (tag,v)
                else:
                    if not isinstance(v,list) or len(v)!=2 or any(idx(x) not in levels for x in v):
                        return None
                    levels[i] = (tag,*v)
            elif "ie" in row:
                i = idx(row["ie"])
                tag, = set(row)-{"ie"}
                if i in expr or tag not in ("bvar","sort","const","app","forallE","lam","letE","proj","natVal","strVal"):
                    return None
                v = row[tag]
                # Require the same earlier-expression ownership that the
                # transport promises; no future table entries are consulted.
                children = (
                    [v["fn"],v["arg"]] if tag=="app" else
                    [v["type"],v["body"]] if tag in ("forallE","lam") else
                    [v["type"],v["value"],v["body"]] if tag=="letE" else
                    [v["struct"]] if tag=="proj" else []
                )
                if any(idx(x) not in expr for x in children):
                    return None
                expr[i] = (tag,v)
            elif set(row)=={"inductive"}:
                b = row["inductive"]
                ts, cs = b["types"], b["ctors"]
                if not isinstance(ts,list) or not isinstance(cs,list) or not ts:
                    return None
                if any(a["isUnsafe"] is not False for a in ts+cs):
                    return None
                local = {n(a["name"]):len(lparams(a)) for a in ts+cs}
                for a in ts+cs:
                    r = root_check([a["type"]],lparams(a),local)
                    if r:
                        return r
                known.update(local)
                skipped.difference_update(local)
                # Nonnested recursors are generated, not named by stored
                # records. A generated declaration may supersede a skip.
                for a in ts:
                    skipped.discard(n(a["name"])+(("str","rec"),))
                if any(a.get("numNested") for a in ts):
                    skipped.clear()
            elif set(row) in ({"def"},{"thm"},{"axiom"}):
                kind = next(iter(row))
                a = row[kind]
                name, ps = n(a["name"]), lparams(a)
                if (kind=="def" and a["safety"] in ("unsafe","partial")) or (kind=="axiom" and a["isUnsafe"] is True):
                    if name not in known:
                        skipped.add(name)
                    continue
                if (kind=="def" and a["safety"]!="safe") or (kind=="axiom" and a["isUnsafe"] is not False):
                    return None
                if kind!="axiom" and [n(x) for x in a["all"]] != [name]:
                    return None
                r = root_check([a["type"]]+([a["value"]] if kind!="axiom" else []),ps,{})
                if r:
                    return r
                known[name] = len(ps)
                skipped.discard(name)
            elif set(row)=={"quot"}:
                skipped.clear()
            else:
                return None
        return None
    except (ValueError,TypeError,KeyError,IndexError,AttributeError,RecursionError):
        return None


def main():
    root = Path(__file__).resolve().parent
    raw = sys.stdin.buffer.read(MAX_INPUT_BYTES + 1)
    if len(raw) > MAX_INPUT_BYTES:
        print("NUCLEUS_DECLINED: input byte allowance", file=sys.stderr)
        return 2
    reason = unicode_refutation(raw) or membership_refutation(raw) or declaration_identity_refutation(raw) or source_scope_refutation(raw)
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
