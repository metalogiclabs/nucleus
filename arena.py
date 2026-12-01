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
    """Refute only resolved semantic-name membership mismatches, not raw IDs.

    Compare membership sets, not the physical ordering of export rows.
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
                if names is None or len(set(names)) != len(names):
                    return None
                all_lists = [resolve(item["all"]) for item in types + recs]
                if any(xs is None for xs in all_lists):
                    return None
                if any(set(xs) != set(names) for xs in all_lists):
                    return "inductive-block-membership-mismatch"
        except (ValueError, TypeError, KeyError, RecursionError):
            return None
    return None



def scope_refutation(raw):
    """Carry binder depth and universe support from the DAG to safe roots.

    Each summary is exact for the handled expression grammar. Unresolved
    records, names, aliases, unsupported schemas and resource bounds decline.
    No rejection is inferred from an unused expression table entry.
    """
    def need(b):
        if not b: raise ValueError("unresolved scope")
    def nat(x):
        need(type(x) is int and 0 <= x < 2**64)
        return x
    def exact(obj,keys):
        need(isinstance(obj,dict) and set(obj)==set(keys.split()))
    def summary(*xs):
        ps=frozenset().union(*(x[1] for x in xs))
        need(len(ps)<=64)
        return max((x[0] for x in xs),default=0),ps
    def bind(x):
        return max(0,x[0]-1),x[1]
    try:
        lines=raw.splitlines()
        if not lines or len(lines)>65_537:return None
        header=json.loads(lines[0],object_pairs_hook=_unique_object)
        exact(header,"meta")
        if header["meta"]["format"]["version"] not in ("3.1.0","3.2.0"):return None
        names={0:0};intern={};levels={0:frozenset()};expr={};roots=[];decls=set()
        empty=frozenset()
        def name(i):return names[nat(i)]
        def level(i):return levels[nat(i)]
        def en(i):return expr[nat(i)]
        def register(d,kind):
            schemas={
              "def":"all hints levelParams name safety type value",
              "thm":"all levelParams name type value",
              "axiom":"isUnsafe levelParams name type",
              "quot":"kind levelParams name type",
              "ind":"all ctors isRec isUnsafe levelParams name numIndices numNested numParams type",
              "ctor":"cidx induct isUnsafe levelParams name numFields numParams type",
              "rec":"all isUnsafe k levelParams name numIndices numMinors numMotives numParams rules type",
            }
            if kind=="ind":
                extras={"isReflexive"} if "isReflexive" in d else {"isImpredicative","isK","hasProjections","hasEta","hasLargeElim"}
                need(set(d)==set(schemas[kind].split())|extras)
            else:exact(d,schemas[kind])
            n=name(d["name"]);need(n!=0 and n not in decls);decls.add(n)
            ps=[name(i) for i in d["levelParams"]];need(len(ps)==len(set(ps)) and len(ps)<=64)
            if kind in ("ind","ctor","rec","axiom"):need(type(d["isUnsafe"]) is bool)
            safe=d["safety"]=="safe" if kind=="def" else not d.get("isUnsafe",False)
            if safe and kind not in ("rec","quot"):
                bound=frozenset(ps)
                roots.append((en(d["type"]),bound))
                if kind in ("def","thm"):roots.append((en(d["value"]),bound))
        for line in lines[1:]:
            r=json.loads(line,object_pairs_hook=_unique_object);need(isinstance(r,dict))
            if "in" in r:
                i=nat(r["in"]);need(i not in names and i!=0)
                k="str" if "str" in r else "num";exact(r,"in "+k)
                d=r[k];exact(d,"pre "+("str" if k=="str" else "i"))
                v=d["str"] if k=="str" else nat(d["i"])
                if k=="str":need(type(v) is str)
                names[i]=intern.setdefault((name(d["pre"]),k,v),len(intern)+1)
            elif "il" in r:
                i=nat(r["il"]);need(i not in levels)
                k,=set(r)-{"il"}
                if k=="param":s=frozenset([name(r[k])])
                elif k=="succ":s=level(r[k])
                elif k in ("max","imax"):
                    a,b=r[k];s=level(a)|level(b);need(len(s)<=64)
                else:raise ValueError("unsupported level")
                levels[i]=s
            elif "ie" in r:
                i=nat(r["ie"]);need(i not in expr)
                k,=set(r)-{"ie"};v=r[k]
                if k=="bvar":s=nat(v)+1,empty
                elif k=="sort":s=0,level(v)
                elif k=="const":
                    exact(v,"name us");name(v["name"])
                    s=summary(*((0,level(l)) for l in v["us"]))
                elif k=="app":exact(v,"fn arg");s=summary(en(v["fn"]),en(v["arg"]))
                elif k in ("lam","forallE"):
                    exact(v,"binderInfo body name type");name(v["name"])
                    need(v["binderInfo"] in ("default","implicit","strictImplicit","instImplicit"))
                    s=summary(en(v["type"]),bind(en(v["body"])))
                elif k=="letE":
                    exact(v,"name type value body nondep");name(v["name"]);need(type(v["nondep"]) is bool)
                    s=summary(en(v["type"]),en(v["value"]),bind(en(v["body"])))
                elif k=="proj":
                    exact(v,"typeName idx struct");name(v["typeName"]);nat(v["idx"]);s=en(v["struct"])
                elif k in ("natVal","strVal"):
                    need(type(v) is str);s=0,empty
                else:raise ValueError("unsupported expression")
                expr[i]=s
            elif set(r)=={"inductive"}:
                d=r["inductive"];exact(d,"types ctors recs")
                for k,kind in (("types","ind"),("ctors","ctor"),("recs","rec")):
                    for a in d[k]:register(a,kind)
            elif len(r)==1 and next(iter(r)) in ("def","thm","axiom","quot"):
                k=next(iter(r));register(r[k],k)
            else:raise ValueError("unsupported record")
        # Every checked declaration root is closed in term variables and
        # only uses universe parameter names declared by that root.
        for (depth,params),bound in roots:
            if depth:return "source-root-loose-bound-variable"
            if not params<=bound:return "source-root-undeclared-universe"
        return None
    except (KeyError,TypeError,ValueError,RecursionError,UnicodeError,OverflowError):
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
    if proc.returncode==2:
        reason=scope_refutation(raw)
        if reason is not None:
            print(f"NUCLEUS_EXPORT_REFUTATION: {reason}",file=sys.stderr)
            return 1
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
