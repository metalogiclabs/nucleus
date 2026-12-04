"""Replay declaration boundaries in the remaining migrated preview exports."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib, io, json, os, subprocess, sys, tarfile, zipfile
from pathlib import Path
d=Path(os.environ['RUNNER_TEMP'])/'frontier';out=d/'evidence';out.mkdir(exist_ok=True)
def save(key,obj):
 (out/key).write_text(json.dumps(obj,indent=2)+'\n')
def sha(b):
 return hashlib.sha256(b).hexdigest()
with zipfile.ZipFile(d/'qualified.zip') as z:
 rows=[r for r in json.loads(z.read('rows.json')) if r['cohort']=='migrated' and r['result']==2]
assert len(rows)==154
with zipfile.ZipFile(d/'migrated.zip') as z:
 archive=tarfile.open(fileobj=io.BytesIO(z.read('lean-arena-tests.tar.gz')))
payloads={};paths=[]; predeclares={'def','thm','opaque','axiom','inductive','quot','quotient'}
for row in rows:
 name=row['name'];family='good' if row['expected']==0 else 'bad'
 raw=archive.extractfile(f'{family}/{name}.ndjson').read()
 assert sha(raw)==row['sha256']
 prefix=bytearray();marks=[];names={0:''};lines=raw.splitlines(keepends=True)
 for i,line in enumerate(lines[:4096],1):
  prefix.extend(line)
  try:r=json.loads(line)
  except ValueError:break
  if not isinstance(r,dict):break
  if 'in' in r and isinstance(r['in'],int):
   e=r.get('str',r.get('num',{}))
   if isinstance(e,dict) and e.get('pre') in names:
    n=str(e.get('str',e.get('i','?')));names[r['in']]='.'.join(filter(None,(names[e['pre']],n)))
  ks=set(r)&predeclares
  if len(ks)!=1:continue
  k=ks.pop();decl=r[k]
  if not isinstance(decl,dict):continue
  member=decl.get('types',[{}])[0] if k=='inductive' and decl.get('types') else decl
  identity=names.get(member.get('name'),'<unresolved>') if isinstance(member,dict) else '<unresolved>'
  h=sha(prefix)
  if h not in payloads:payloads[h]=bytes(prefix)
  marks.append(dict(record=i,kind=k,name=identity,sha256=h))
 paths.append(dict(case=name,expected=row['expected'],input_sha=row['sha256'],records=len(lines),cut=len(lines)>4096,marks=marks))
def check(item):
 h,raw=item
 try:
  v=subprocess.run([sys.executable,'arena.py'],input=raw,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL,timeout=120).returncode
 except subprocess.TimeoutExpired:v=124
 return h,v
with ThreadPoolExecutor(3) as pool:
 results=dict(pool.map(check,payloads.items()))
assert set(results)==set(payloads)
stats={}; errors={str(k):v for k,v in Counter(results.values()).items() if k not in (0,1,2)}
for p in paths:
 for m in p['marks']:m['exit']=results[m['sha256']]
 marks=p['marks']
 last=max((i for i,m in enumerate(marks) if m['exit']==0),default=-1)
 p['first_nonaccept']=next((m for m in marks if m['exit']!=0),None)
 p['first_after_last_accept']=marks[last+1] if last+1<len(marks) else None
 p['recovered']=any(m['exit']!=0 for m in marks[:last])
for family in [0,1]:
 pp=[p for p in paths if p['expected']==family]
 counts=Counter((p['first_after_last_accept']['kind'],p['first_after_last_accept']['name'],p['first_after_last_accept']['exit']) for p in pp if p['first_after_last_accept'])
 stats[str(family)]={'cases':len(pp),'cut':sum(p['cut'] for p in pp),'recovered':sum(p['recovered'] for p in pp),'no_subsequent_boundary':sum(p['first_after_last_accept'] is None for p in pp),'boundaries':[dict(kind=k,name=n,exit=e,cases=c) for (k,n,e),c in counts.most_common()]}
save('cases.json',paths);save('summary.json',dict(cohorts=stats,observations=sum(len(p['marks']) for p in paths),distinct=len(results),errors=errors))
print(json.dumps({k:s['boundaries'][:8] for k,s in stats.items()}),flush=True);print('errors',errors);assert not errors
