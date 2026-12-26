"""Independently serialize the projection family and check both native interfaces."""
import json,subprocess,collections
from pathlib import Path

def export(n,w,version):
    rows=[dict(meta=dict(format=dict(version=version),exporter=dict(name='MathGraph',version=version),
                         lean=dict(version='4.38.0-rc1',githash='4b0b4e960f459d46bcc702df65fcda065cba602f')))]
    for i,k in enumerate(['probe','P','h','u','v'],1):
        rows.append({'in':i,'str':{'pre':0,'str':k}})
    nodes={}
    def node(**v):
        key=json.dumps(v)
        if key not in nodes:
            nodes[key]=len(nodes)
            rows.append(dict(ie=nodes[key],**v))
        return nodes[key]
    prop=node(sort=0)
    index=2 if n==3 and w&128 else (w>>(n+1))&1
    ty=node(bvar=n+((w>>n)&1))
    val=node(bvar=index)
    for j in range(n+2):
        dom=node(bvar=n-1-j+((w>>j)&1)) if j<n else prop
        ty=node(forallE=dict(binderInfo='default',name=3 if j<n else 2,type=dom,body=ty))
        val=node(lam=dict(binderInfo='implicit' if w>>(n+3)&1 else 'default',name=4 if w>>(n+2)&1 else 5,type=dom,body=val))
    rows.append(dict(thm=dict(name=1,all=[1],levelParams=[],type=ty,value=val)))
    return b''.join(json.dumps(r,separators=(',',':')).encode()+b'\n' for r in rows)

counts=collections.Counter()
with open('native.jsonl','w') as out:
    for line in Path('observations').read_text().splitlines():
        n,w,expected=map(int,line.split())
        for version in ['3.2.0','3.1.0']:
            raw=export(n,w,version)
            for checker,cmd in [('Nucleus',['python3','../nucleus/arena.py']),('Flash',['../flash/target/release/sokonanoda','--stdin','--nat-extension','--string-extension','--axiom-allow-all','-j','2'])]:
                p=subprocess.run(cmd,input=raw,capture_output=True,timeout=10)
                rc=p.returncode
                status='correct' if rc==1-expected else 'wrong' if rc in (0,1) else 'decline' if rc==2 else 'error'
                counts[version,checker,status]+=1
                print(json.dumps([n,w,version,checker,expected,rc,status,p.stderr.decode(errors='replace')[:200]]),file=out)
print(counts)
assert not any(status in ['wrong','error'] for _,_,status in counts)
assert sum(counts.values())==1280
assert counts['3.1.0','Flash','correct']==320
assert counts['3.2.0','Nucleus','correct']>=160
