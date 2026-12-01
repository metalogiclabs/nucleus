#!/usr/bin/env python3
"""Exact structural-interning exposure census. No proof or source is rewritten."""
import argparse,hashlib,io,json,tarfile,zipfile
from pathlib import Path

def main():
    p=argparse.ArgumentParser()
    p.add_argument("qualification",type=Path)
    p.add_argument("corpus",type=Path)
    p.add_argument("--output",type=Path,default=Path("compression-receipt.json"))
    a=p.parse_args()
    assert hashlib.sha256(a.qualification.read_bytes()).hexdigest()=="58909b216ecae47219fadc96f6db08f3ce6412a3225bb1297cfdd3c665097b75"
    assert hashlib.sha256(a.corpus.read_bytes()).hexdigest()=="f850345d438ebcf04d81896629b60776ce03af5085b245b056eda2d6a2b6c402"
    with zipfile.ZipFile(a.qualification) as q:
        expected={x["name"]:x for x in json.loads(q.read("latest-rows.json"))}
    with zipfile.ZipFile(a.corpus) as z:
        tar=tarfile.open(fileobj=io.BytesIO(z.read("lean-arena-tests.tar.gz")))
        inputs={m.name.split("/",1)[1].removesuffix(".ndjson"):tar.extractfile(m).read()
                for m in tar.getmembers() if m.isfile() and m.name.endswith(".ndjson")}
    rows=[]
    for name,x in expected.items():
        if x["exit"]!=2 or x["expected"]!="accept":continue
        raw=inputs[name];assert hashlib.sha256(raw).hexdigest()==x["sha256"]
        rs=[json.loads(l) for l in raw.splitlines()]
        expr={o["ie"]:o for o in rs if "ie"in o}
        def intern(alpha):
            memo={};tab={};visiting=set()
            def key(i):
                if i in memo:return memo[i]
                if i in visiting:raise ValueError("cycle")
                visiting.add(i);d=expr[i];k=next(k for k in d if k!="ie");v=d[k]
                if k=="app":v=(key(v["fn"]),key(v["arg"]))
                elif k in ("lam","forallE"):v=(None if alpha else v["name"],v["binderInfo"],key(v["type"]),key(v["body"]))
                elif k=="letE":v=(None if alpha else v["name"],v["nondep"],key(v["type"]),key(v["value"]),key(v["body"]))
                elif k=="proj":v=(v["typeName"],v["idx"],key(v["struct"]))
                elif k=="const":v=(v["name"],tuple(v["us"]))
                else:v=json.dumps(v,sort_keys=True,separators=(",",":"))
                n=tab.setdefault((k,v),len(tab));memo[i]=n;visiting.remove(i);return n
            for i in expr:key(i)
            return len(tab)
        try:exact=intern(False);alpha=intern(True)
        except (RecursionError,KeyError,ValueError) as e:
            rows.append(dict(name=name,status=type(e).__name__));continue
        rows.append(dict(name=name,sha256=x["sha256"],records=len(rs)-1,expressions=len(expr),exact_unique=exact,
                         alpha_unique=alpha,exact_remaining_records=len(rs)-1-len(expr)+exact,
                         alpha_remaining_records=len(rs)-1-len(expr)+alpha))
    good=[r for r in rows if "expressions"in r]
    large=[r for r in good if r["records"]>4096]
    summary=dict(cases=len(rows),checked=len(good),skipped=len(rows)-len(good),
                 over_cap=len(large),exact_below_cap=sum(r["exact_remaining_records"]<=4096 for r in large),
                 alpha_below_cap=sum(r["alpha_remaining_records"]<=4096 for r in large),
                 expressions=sum(r["expressions"] for r in good),exact_unique=sum(r["exact_unique"] for r in good),
                 alpha_unique=sum(r["alpha_unique"] for r in good))
    print(json.dumps(summary,sort_keys=True))
    a.output.write_text(json.dumps({"summary":summary,"rows":rows},indent=2,sort_keys=True)+"\n")
    assert summary==dict(cases=71,checked=71,skipped=0,over_cap=23,exact_below_cap=0,alpha_below_cap=0,
                         expressions=769624,exact_unique=769618,alpha_unique=769618)
if __name__=="__main__":main()
