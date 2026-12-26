"""Run alongside artifacts.json. Missing archives are fetched with gh."""
import json,hashlib,zipfile,collections,csv
from pathlib import Path
refs=['9c8845cfa78ea2a81be54e6e8754161a38a7fa1c','ae088a86a40fcd7ad20e9cc2fed8c7c24e8a5da7','b8e94ca57517df641e93082d24345ced72e5d009']
import subprocess

if not __debug__: raise RuntimeError('Run with assertions enabled')
def archive(path,repo,number,expected):
    if not path.exists():
        data=subprocess.check_output(['gh','api',f'repos/{repo}/actions/artifacts/{number}/zip'])
        assert 'sha256:'+hashlib.sha256(data).hexdigest()==expected
        path.write_bytes(data)
    assert 'sha256:'+hashlib.sha256(path.read_bytes()).hexdigest()==expected
    return zipfile.ZipFile(path)

with archive(Path('official.zip'),'leanprover/lean-kernel-arena',17902210042,
    'sha256:ff9421f36bec7248fad905abd2869abcb4aba29398814d144f60ac8d0fa78da2') as z:
    official=[json.loads(z.read(k)) for k in z.namelist() if k.endswith('.stats.json')]
tests={x['name']:x for x in official}
assert len(tests)==len(official)==514
results={}
bins=collections.defaultdict(set)
for name,meta in json.load(open('artifacts.json')).items():
    path=Path(name+'.zip')
    with archive(path,'metalogiclabs/nucleus',meta['id'],meta['digest']) as z:
        assert z.read('sources').decode().splitlines()==refs
        for line in z.read('binaries').decode().splitlines():
            digest,exe=line.split()
            bins[exe].add(digest)
        for line in z.read('results.jsonl').splitlines():
            r=json.loads(line)
            t=tests[r['name']]
            assert (r['sha256'],r['bytes'],r['expected'])==(t['sha256'],t['size'],t['outcome'])
            key=(r['name'],r['checker'])
            assert key not in results
            results[key]=r
print('build identities',[(k,len(v)) for k,v in bins.items()])
def outcome(r):
    code=r['code']
    if code==2: return 'decline'
    if code not in (0,1): return 'timeout' if code==-999 else 'error'
    if r['expected']=='either': return 'unscored'
    return 'correct' if ['accept','reject'][code]==r['expected'] else 'wrong'
labels=['Flash','Nucleus']
missing={(t,c) for t in tests for c in labels}-results.keys()
assert not missing,missing
assert len(results)==1028
with open('ledger.tsv','w',newline='') as f:
    out=csv.writer(f,delimiter='\t',lineterminator='\n')
    out.writerow(['name','sha256','bytes','expected',*labels])
    for t in sorted(tests):
        x=tests[t]
        out.writerow([t,x['sha256'],x['size'],x['outcome'],*(results[t,c]['code'] for c in labels)])
for c in labels:
    print(c,collections.Counter((r['expected'],outcome(r)) for (t,k),r in results.items() if k==c))
for c in labels: print(results['mathlib',c])
