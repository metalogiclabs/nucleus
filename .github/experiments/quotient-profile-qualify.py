"""Replay the frozen checker qualification and compare both binaries on migrated exports."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import time
import zipfile

out = Path(os.environ["RUNNER_TEMP"]) / "results"
assets = Path(os.environ["RUNNER_TEMP"]) / "assets"
launchers = {k: Path(os.environ["RUNNER_TEMP"]) / k / "arena.py" for k in ("parent", "candidate")}
out.mkdir(exist_ok=True)
def sha(raw):
    return hashlib.sha256(raw).hexdigest()
def save(name, obj):
    (out / name).write_text(json.dumps(obj, indent=2) + "\n")
def nested(z, name):
    return zipfile.ZipFile(io.BytesIO(z.read(name)))
def table(z, name):
    return json.loads(z.read(name))
def inputs(z):
    with tarfile.open(fileobj=io.BytesIO(z.read("lean-arena-tests.tar.gz"))) as tar:
        return {m.name.split("/", 1)[1][:-7]: tar.extractfile(m).read()
                for m in tar if m.isfile() and m.name.endswith(".ndjson")}
def observe(arm, raw):
    try:
        p = subprocess.run([sys.executable, str(launchers[arm])], input=raw,
                           capture_output=True, timeout=120)
        return p.returncode
    except subprocess.TimeoutExpired:
        return 124

gold = zipfile.ZipFile(assets / "gold.zip")
paired = zipfile.ZipFile(assets / "paired.zip")
frontier = zipfile.ZipFile(assets / "frontier.zip")
recursion = zipfile.ZipFile(assets / "recursion.zip")
parent = nested(frontier, "parent.zip")
proj = nested(parent, "projection.zip")
quot = nested(parent, "quotient.zip")
census = nested(proj, "census.zip")
z = nested(census, "qualified.zip")
for n in ["base.zip", "base.zip", "base.zip", "base.zip", "composition.zip", "base.zip"]:
    z = nested(z, n)
ordinary = z
old = nested(ordinary, "prior-qualification.zip")
raws = {}
spec = []
def add(cohort, name, raw, expected_sha, expected, before=None):
    h = sha(raw)
    assert h == expected_sha, (cohort, name)
    raws.setdefault(h, raw)
    spec.append(dict(cohort=cohort, name=name, sha256=h, expected=expected, before=before))
for group, archive in [("latest", nested(parent, "current-corpus.zip")),
                       ("preview", nested(census, "corpus.zip")),
                       ("current", nested(ordinary, "test-tarball.zip")),
                       ("prior", nested(old, "tarball.zip"))]:
    items = inputs(archive)
    prior = table(gold, group + "-rows.json")
    assert set(items) == {r["name"] for r in prior}
    for r in prior:
        add(group, r["name"], items[r["name"]], r["sha256"], r["expected"], r["exit"])
for r in table(gold, "protected-pairs.json"):
    raw = paired.read("paired-controls/" + r["name"] + ".ndjson")
    oracle = r.get("official_expected", r.get("official_exit"))
    add("protected", r["name"], raw, r["sha256"], oracle, r["exit"])
for r in table(gold, "receiver-pairs.json"):
    raw = gold.read("paired-controls/" + r["name"].replace("/", "-") + ".ndjson")
    add("receiver", r["name"], raw, r["sha256"], r["expected"], r["exit"])
controls = {r["sha256"]: r for r in table(gold, "controls.json")}
seen = set()
def control(raw):
    h = sha(raw)
    if h in controls and h not in seen:
        r = controls[h]
        add("controls", r["name"], raw, h, r["allowed"], r["exit"])
        seen.add(h)
for z, prefix in [(proj, "controls/"), (quot, "controls/"), (frontier, "new-controls/"), (recursion, "new-controls/")]:
    for r in table(z, "controls.json"):
        name = prefix + r["name"] + ".ndjson"
        if name in z.namelist():
            control(z.read(name))
control(nested(parent, "quotient-falsifier.zip").read("controls/equivalent-max-order.ndjson"))
assert seen == set(controls) and len(controls) == 41
migrated_archive = zipfile.ZipFile(assets / "migrated.zip")
migrated = inputs(migrated_archive)
with tarfile.open(fileobj=io.BytesIO(migrated_archive.read("lean-arena-tests.tar.gz"))) as tar:
    for m in tar:
        if m.isfile() and m.name.endswith(".ndjson"):
            tag, name = m.name[:-7].split("/", 1)
            orig = migrated[name]
            add("migrated", name, orig, sha(orig), {"good":0, "bad":1}[tag])
assert len(migrated) == 371
# Six source controls independently exercise the definition, use and recursor.
source = [json.loads(l) for l in migrated["perf/proj-applied-struct"].splitlines()]
names = {r["str"]["str"]: r["in"] for r in source if r.get("str", {}).get("pre") == 0}
alias, family = names["outParam"], names["HAdd"]
last = next(i for i,r in enumerate(source) if r.get("inductive",{}).get("types",[{}])[0].get("name")==family)
def make_control(tag):
    rows = json.loads(json.dumps(source[:last+1]))
    ex = {r["ie"]: r for r in rows if "ie" in r}
    block = rows[-1]["inductive"]
    sig = block["types"][0]["type"]
    binder = ex[ex[ex[sig]["forallE"]["body"]]["forallE"]["body"]]["forallE"]["type"]
    app = ex[ex[binder]["app"]["fn"]]["const"]
    assert app["name"] == alias
    definition = next(r["def"] for r in rows if r.get("def",{}).get("name")==alias)
    if tag=="renamed":
        next(r["str"] for r in rows if r.get("in")==alias)["str"]="AnUnseenSortIdentity"
    elif tag=="arity": app["us"]=[]
    elif tag=="universe": app["us"]=[0]
    elif tag=="body": ex[definition["value"]]["lam"]["body"]=definition["type"]
    elif tag=="rule": block["recs"][0]["rules"][0]["nfields"]=2
    raw=b"".join(json.dumps(r,separators=(",",":")).encode()+b"\n" for r in rows)
    return raw
for tag in ["original","renamed","arity","universe","body","rule"]:
    raw=make_control(tag)
    add("sort-identity",tag,raw,sha(raw),[0] if tag in ["original","renamed"] else [1,2])
    (out / ("witness-"+tag+".ndjson")).write_bytes(raw)


prior_release = {(r["cohort"],r["name"]): r for r in table(zipfile.ZipFile(assets / "qualified.zip"), "rows.json")}
for r in spec:
    prev=prior_release[r["cohort"],r["name"]]
    assert prev["sha256"]==r["sha256"]
    r["before"]=prev["result"]
maps=table(zipfile.ZipFile(assets/"map.zip"),"cases.json")
quot_cases = [p for p in maps if (p["first_after_last_accept"] or {}).get("name")=="Quot"]
assert len(quot_cases)==12
# Independent official CLI on genuine migrated exports plus local package variants.
oracle=[]
def run_oracle(name,raw,expected):
    path=out/"oracle-input.ndjson";path.write_bytes(raw)
    a=subprocess.run(["leanchecker","--from-export",str(path)],capture_output=True,timeout=120)
    oracle.append(dict(name=name,sha256=sha(raw),prescribed=expected,exit=a.returncode,stderr=a.stderr.decode(errors="replace")[-600:]))
for p in quot_cases:
    run_oracle(p["case"],migrated[p["case"]],p["expected"])
base_rows=[json.loads(l) for l in migrated["tutorial/123_quotMkType"].splitlines()]
for tag in ["original","unknown-source","incomplete","wrong-role","wrong-type","wrong-owner","missing-equality"]:
    rr=json.loads(json.dumps(base_rows)); indices=[i for i,r in enumerate(rr) if "quot" in r]
    if tag=="unknown-source":rr[0]["meta"]["lean"]["githash"]="0"*40
    elif tag=="incomplete":rr=rr[:indices[-1]]
    elif tag=="wrong-role":rr[indices[1]]["quot"]["kind"]="lift"
    elif tag=="wrong-type":rr[indices[-1]]["quot"]["type"]=rr[indices[0]]["quot"]["type"]
    elif tag=="wrong-owner":rr[indices[1]]["quot"]["name"]=rr[indices[0]]["quot"]["name"]
    elif tag=="missing-equality":rr=[r for r in rr if "inductive" not in r]
    raw=b"".join(json.dumps(r,separators=(",",":")).encode()+b"\n" for r in rr)
    add("quotient-profile",tag,raw,sha(raw),[0] if tag=="original" else [1,2])
    run_oracle(tag,raw,None)
    (out/("quotient-"+tag+".ndjson")).write_bytes(raw)
save("official-oracle.json",oracle);(out/"oracle-input.ndjson").unlink()

candidate = {}
baseline = {}
is_migrated = {r["sha256"] for r in spec if r["cohort"]=="migrated"}
# Keep the actual registered descriptor's explicit declines on the current board.
descriptor = {"init","std","perf/grind-ring-5","perf/gf3-matrix-product"}
skip = {r["sha256"] for r in spec if r["cohort"]=="migrated" and r["name"] in descriptor}
def evaluate(item):
    h, raw = item
    return h, observe("candidate",raw), observe("parent",raw) if h in is_migrated and h not in skip else None
with ThreadPoolExecutor(3) as workers:
    for h, c, b in workers.map(evaluate, raws.items()):
        candidate[h] = c
        if b is not None: baseline[h] = b
violations=[]
rows=[]
for r in spec:
    h=r["sha256"]; group=r["cohort"]
    rc = 2 if group=="migrated" and h in skip else candidate[h]
    old = (2 if h in skip else baseline[h]) if group=="migrated" else r["before"]
    expected=r["expected"]
    allowed=expected if isinstance(expected,list) else {"accept":[0,2],"reject":[1,2],"either":[0,1,2],0:[0,2],1:[1,2],None:[0,1,2]}[expected]
    ok=rc in allowed and (old not in (0,1) or old==rc)
    row=dict(r, before=old, result=rc, passed=ok)
    rows.append(row)
    if not ok:violations.append(row)
save("rows.json", rows); save("violations.json",violations)
groups = {g: [r for r in rows if r["cohort"]==g] for g in sorted({r["cohort"] for r in rows})}
summary = {g:dict(cases=len(rr), verdicts=dict(Counter(x["result"] for x in rr)),
                   changes=[x["name"] for x in rr if x["before"] is not None and x["before"]!=x["result"]])
           for g,rr in groups.items()}
save("summary.json",summary)
print(json.dumps(summary),flush=True)
print("Violations",json.dumps(violations),flush=True)
assert not violations
assert len(groups["migrated"])==371 and Counter(x["before"] for x in groups["migrated"])=={0:145,1:72,2:154}
assert any(x["result"] == 0 and x["before"]==2 for x in groups["migrated"])
assert sum(len(groups[g]) for g in ["latest","preview","current","prior"])==1439
