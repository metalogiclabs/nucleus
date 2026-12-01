#!/usr/bin/env python3
"""Bounded experimental distinction learner, not a kernel or verdict oracle.

The diagnostic build must preserve all frozen exits. Candidate predicates are
predeclared, compiled into isolated binaries, and selected using a training
partition. Reference outcomes are used only in research, never at runtime.
"""
import argparse
import collections
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile
import zipfile

def patch(path, changes):
    p=Path(path);s=p.read_text()
    for a,b in changes:
        assert s.count(a)==1,(path,a,s.count(a))
        s=s.replace(a,b)
    p.write_text(s)

def prepare(mode):
    n="src/renovation/nullary.rs"
    r="src/renovation.rs"
    c="src/renovation/nullary/composite.rs"
    if mode=="diagnostic":
        patch(n,[(
            'fn need(ok:bool)->Option<()> { ok.then_some(()) }',
            '#[track_caller]\nfn need(ok:bool)->Option<()> { if !ok { let p=std::panic::Location::caller(); eprintln!("LEARN_GUARD {}:{}",p.file(),p.line()); } ok.then_some(()) }'
        )])
        patch(r,[(
            '    // Whole-export admission remains unchanged, including strict table checks.',
            '    if whole_export.is_none(){eprintln!("LEARN_BOUNDARY record-cap");}\n    // Whole-export admission remains unchanged, including strict table checks.'
        )])
        patch(c,[
            ('    need(rows.len()<=MAX_RECORDS)?;', '    eprintln!("LEARN_ROUTE composite");\n    need(rows.len()<=MAX_RECORDS)?;'),
            ('    for row in rows{','    for (row_no,row) in rows.iter().enumerate(){'),
            ('            let cert=prior.certify(&tables,block)?;',
             '            let cert=prior.certify(&tables,block).or_else(||{let t=&block["types"][0];eprintln!("LEARN_STOP family row={} members={} params={} indices={} recursive={} nested={}",row_no,block["types"].as_array().map_or(0,|v|v.len()),t["numParams"],t["numIndices"],t["isRec"],t["numNested"]);None})?;'),
            ('            need(renovated && eq_certified && quotient_count<4)?;',
             '            need(renovated && eq_certified && quotient_count<4).or_else(||{eprintln!("LEARN_STOP quotient-prerequisite");None})?;'),
            ('            if keys(row,&["ie","letE"]){tables.add_ordinary_let(row)?;}',
             '            if keys(row,&["ie","letE"]){tables.add_ordinary_let(row).or_else(||{eprintln!("LEARN_STOP let-record");None})?;}'),
            ('            else if keys(row,&["ie","proj"]){tables.add_projection(row)?;}',
             '            else if keys(row,&["ie","proj"]){tables.add_projection(row).or_else(||{eprintln!("LEARN_STOP projection-record");None})?;}'),
            ('            else if keys(row,&["ie","natVal"]){need(nat_certified)?;tables.add_nat_literal(row)?;}',
             '            else if keys(row,&["ie","natVal"]){need(nat_certified).or_else(||{eprintln!("LEARN_STOP nat-certificate");None})?;tables.add_nat_literal(row).or_else(||{eprintln!("LEARN_STOP nat-record");None})?;}'),
            ('            else{tables.add(row)?;}',
             '            else{tables.add(row).or_else(||{eprintln!("LEARN_STOP table {:?}",row.as_object().map(|o|o.keys().collect::<Vec<_>>()));None})?;}'),
            ('    let export=crate::parser::parse_composite_native(meta,&ordinary_rows).ok()?.resolve().ok()?;',
             '    let export=crate::parser::parse_composite_native(meta,&ordinary_rows).ok().or_else(||{eprintln!("LEARN_STOP composite-parse");None})?.resolve().ok().or_else(||{eprintln!("LEARN_STOP composite-resolve");None})?;'),
            ('                derivation.promote_all(&export,cert.signatures,limits.judgment_steps,policy).ok()?;',
             '                derivation.promote_all(&export,cert.signatures,limits.judgment_steps,policy).ok().or_else(||{eprintln!("LEARN_STOP family-signature-promotion");None})?;'),
            ('                env=crate::checker::check_quot_declaration(&export,&env,*name,level_params,*ty,*kind,limits,policy,true).ok()?;',
             '                env=crate::checker::check_quot_declaration(&export,&env,*name,level_params,*ty,*kind,limits,policy,true).ok().or_else(||{eprintln!("LEARN_STOP quotient-signature");None})?;'),
            ('                if hint.is_some(){need(checker.is_type(ty,limits.judgment_steps).is_proven())?;}\n                else{need(checker.is_proposition(ty,limits.judgment_steps).is_proven())?;}',
             '                let formation=if hint.is_some(){checker.is_type(ty,limits.judgment_steps)}else{checker.is_proposition(ty,limits.judgment_steps)};\n                if !formation.is_proven(){eprintln!("LEARN_STOP formation {:?}",formation);}\n                need(formation.is_proven())?;'),
            ('                need(checker.check_formed(value,&expected,limits.judgment_steps).is_proven())?;',
             '                let body=checker.check_formed(value,&expected,limits.judgment_steps);\n                if !body.is_proven(){eprintln!("LEARN_STOP body {:?}",body);}\n                need(body.is_proven())?;'),
        ])
    elif mode=="withdrawn":
        # Candidate without the consequential-use rule. No effect on other routes.
        patch(r,[('nullary::used_forbidden_projection(rows).unwrap_or(false)','{let _=rows;false}')])
    elif mode=="presence":
        # Deliberately over-coarse counterfactual. Never promote this binary.
        p=Path(n);s=p.read_text();marker='pub(super) fn used_forbidden_projection(rows:&[Value])->Option<bool>{'
        a,b=s.split(marker);old='}else if keys(row,&["ie","proj"]){t.add_projection(row)?;}'
        assert b.count(old)==1
        b=b.replace(old,'}else if keys(row,&["ie","proj"]){t.add_projection(row)?;if blocked.contains(&num(row.get("proj")?,"typeName")?){return Some(true)}}')
        p.write_text(a+marker+b)
    else:
        raise ValueError(mode)

def sha(raw): return hashlib.sha256(raw).hexdigest()
def save(p,v):p.write_text(json.dumps(v,indent=2,sort_keys=True)+'\n')
def arc(raw):
    z=zipfile.ZipFile(io.BytesIO(raw));assert z.testzip() is None
    return z
def read_inputs(raw):
    z=arc(raw)
    with tarfile.open(fileobj=io.BytesIO(z.read("lean-arena-tests.tar.gz"))) as t:
        return {m.name.split("/",1)[1].removesuffix(".ndjson"):t.extractfile(m).read()
                for m in t.getmembers() if m.isfile() and m.name.endswith(".ndjson")}

def run(o,mode,raw):
    # Each staged executable is run with the actual unmodified launcher
    # and frozen flags. The launcher path is relative to its own directory.
    p=subprocess.run(["python3",str(o/"variants"/mode/"arena.py")],input=raw,capture_output=True,timeout=120)
    return p.returncode,p.stderr.decode(errors="replace")

def stop_cluster(stderr,raw):
    if "LEARN_BOUNDARY record-cap" in stderr:return "whole-export record allowance"
    if "input byte allowance" in stderr:return "launcher byte allowance"
    # Primary composite route, not a guard from earlier unsuccessful
    # admissions or a later name-normalization fallback. Retain full trace.
    trace=stderr.split("LEARN_ROUTE composite",1)
    if len(trace)==1:
        return "no composite observation"
    route=trace[1].split("LEARN_ROUTE composite",1)[0]
    stop=next((l for l in route.splitlines() if l.startswith("LEARN_STOP ")),None)
    if stop is None:return "composite unclassified"
    stop=stop.removeprefix("LEARN_STOP ")
    if stop.startswith("family "):
        m=re.search(r"members=(\d+) params=(\d+) indices=(\d+) recursive=(true|false) nested=(\d+)",stop)
        if not m:return "family unclassified"
        members,p,i,rec,nest=m.groups()
        if int(members)>1:return "mutual family reconstruction"
        if int(nest)>0:return "nested family reconstruction"
        if int(i)>0:return "indexed family reconstruction"
        guards=[x for x in route.splitlines() if x.startswith("LEARN_GUARD ")]
        # Exact final guard is only a clue within this attempted route.
        return "uniform family: "+(guards[-1].split(" ")[-1] if guards else "no guard")
    if stop.startswith(("formation ","body ")):
        return stop
    return stop

def replay(o):
    parent=zipfile.ZipFile(o/"qualification.zip")
    corpus=(o/"corpus.zip").read_bytes()
    data=read_inputs(corpus)
    rows={r["name"]:r for r in json.loads(parent.read("latest-rows.json"))}
    assert len(data)==371 and data.keys()==rows.keys()
    receipts=[];clusters=collections.defaultdict(list);violations=[]
    for name,raw in sorted(data.items()):
        old=rows[name];assert sha(raw)==old["sha256"]
        base,baseerr=run(o,"baseline",raw)
        diag,trace=run(o,"diagnostic",raw)
        if base!=old["exit"] or diag!=base:violations.append([name,old["exit"],base,diag])
        cluster=stop_cluster(trace,raw) if base==2 else "decisive"
        record={"name":name,"sha256":sha(raw),"expected":old["expected"],"exit":base,"diagnostic_exit":diag,
                "cluster":cluster,"trace":[x for x in trace.splitlines() if x.startswith(("LEARN_","NUCLEUS_"))]}
        receipts.append(record)
        if base==2:clusters[cluster].append(record)
    save(o/"diagnostic-rows.json",receipts)
    ranking=[]
    for k,v in sorted(clusters.items(),key=lambda kv:(-len(kv[1]),kv[0])):
        pos=[x for x in v if x["expected"]=="accept"];neg=[x for x in v if x["expected"]=="reject"]
        ranking.append({"cluster":k,"valid":len(pos),"invalid":len(neg),"count":len(v),
                        "example_valid":pos[0]["name"] if pos else None,
                        "example_invalid":neg[0]["name"] if neg else None,
                        "cases":[x["name"] for x in v]})
    save(o/"residual-ranking.json",ranking)
    save(o/"diagnostic-violations.json",violations)
    assert not violations,violations
    print("LEARN_RANKING",json.dumps(ranking),flush=True)

    # Prospective generalization of a previously discovered distinction:
    # freeze the entire family of 12 newly rejected used-projection exports,
    # then generate the one-declaration withdrawal counterpart for each.
    # Split by source group BEFORE invoking the oracle. No test-specific
    # dispatch, no use of Arena expectations as runtime labels.
    groups=[r["name"] for r in json.loads(parent.read("summary.json"))["latest"]["changes"]]
    assert len(groups)==12
    groups=sorted(groups,key=lambda n:sha(("distinction-20261201/"+n).encode()))
    plan=[{"group":g,"partition":"train" if i<4 else "holdout"} for i,g in enumerate(groups)]
    save(o/"frozen-pair-plan.json",plan)
    d=o/"generated-pairs";d.mkdir(exist_ok=True)
    observations=[]
    for spec in plan:
        name=spec["group"];raw=data[name];lines=raw.splitlines(keepends=True)
        # Do not invent a label for the mutation. Retain it only when
        # the actual export ends with a checked definition/theorem;
        # otherwise record ineligible without silently dropping it.
        final=json.loads(lines[-1])
        if not ("def" in final or "thm" in final):
            observations.append({**spec,"status":"ineligible-final-record"})
            continue
        for label,b in (("used",raw),("withdrawn-final-declaration",b"".join(lines[:-1]))):
            file=d/(name.replace("/","-")+"-"+label+".ndjson");file.write_bytes(b)
            q=subprocess.run(["elan","run","leanprover/lean4-pr-releases:pr-release-16595-a8ad4db","leanchecker","--from-export",str(file)],capture_output=True,timeout=120)
            # Known checker sometimes fails for reasons other than a logical
            # rejection. Require explicit reference judgment, otherwise UNKNOWN.
            stdout=q.stdout.decode(errors="replace");stderr=q.stderr.decode(errors="replace")
            oracle=0 if q.returncode==0 and "accepts the solution" in stdout else 1 if q.returncode==1 and "rejects the solution" in stdout else None
            variants={}
            for variant in ("withdrawn","presence","baseline"):
                code,err=run(o,variant,b);variants[variant]={"exit":code,"stderr":err}
            row={**spec,"case":label,"sha256":sha(b),"oracle":oracle,"official_exit":q.returncode,
                 "official_stdout":stdout,"official_stderr":stderr,"variants":variants}
            observations.append(row);print("LEARN_PAIR",json.dumps(row),flush=True)
            save(o/"observations.json",observations)
    def scores(partition):
        result={}
        for variant in ("withdrawn","presence","baseline"):
            cases=[r for r in observations if r["partition"]==partition and r.get("oracle") in (0,1)]
            count=collections.Counter("correct" if r["variants"][variant]["exit"]==r["oracle"] else
              "unknown" if r["variants"][variant]["exit"]==2 else "wrong" for r in cases)
            result[variant]={"correct":count["correct"],"unknown":count["unknown"],"wrong":count["wrong"],"count":len(cases)}
        return result
    train=scores("train");heldout=scores("holdout")
    # Score selects from predeclared hypotheses using training evidence only.
    # A wrong decision is worse than any number of declines.
    selection=min(train,key=lambda k:(train[k]["wrong"],train[k]["unknown"],k))
    result={"training":train,"selected":selection,"heldout":heldout,
            "heldout_selected":heldout[selection],
            "ineligible":[r for r in observations if r.get("status")],
            "oracle_unresolved":sum("case" in r and r["oracle"] is None for r in observations),
            "prospective_pair_count":sum("case" in r for r in observations),
            "diagnostic_matches":len(receipts),
            "top_observed_stop":ranking[0] if ranking else None,
            "status":"WARRANTED_BOUNDED" if heldout[selection]["wrong"]==0 and heldout[selection]["count"]>0 else "UNKNOWN"}
    save(o/"learning-result.json",result)
    print("LEARN_RESULT",json.dumps(result),flush=True)
    # No candidate promoted here. Held-out failure is evidence against it.
    assert train[selection]["count"]>0 and heldout[selection]["count"]>0

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("mode",choices=["diagnostic","withdrawn","presence","replay"]);p.add_argument("--evidence",type=Path,default=Path("evidence-run"));a=p.parse_args()
    if a.mode=="replay":replay(a.evidence)
    else:prepare(a.mode)
