"""Discover minimum fixed and per-input masks without access to term syntax."""
from collections import Counter
from pathlib import Path
import json

def discover(rows):
    assert set(rows)==set(range(len(rows)))
    assert set(rows.values())=={0,1}
    masks=sorted(range(len(rows)),key=int.bit_count)
    edges={x:{x^y for y in rows if rows[x]!=rows[y]} for x in rows}
    def minimum(es):
        return next(m for m in masks if all(m&e for e in es))
    fixed=minimum(set.union(*edges.values()))
    local={x:minimum(es) for x,es in edges.items()}
    # Independent check by partitioning instead of pairwise differences.
    def consistent(m,x):
        return all(rows[y]==rows[x] for y in rows if y&m==x&m)
    for x,m in local.items():
        assert consistent(m,x)
        assert not any(consistent(t,x) for t in masks if t.bit_count()<m.bit_count())
    witnesses={i:next((x,x^(1<<i)) for x in rows if 1<<i in edges[x])
               for i in range(len(rows).bit_length()-1) if fixed>>i&1}
    assert all(consistent(fixed,x) for x in rows)
    # Synthesize a decision tree whose *executed* path is optimal for every x.
    # A certificate chosen after inspecting the whole word need not do this.
    def search(xs,seen):
        if len({rows[x] for x in xs})==1:
            return rows[xs[0]]
        candidates=[i for i in witnesses if not seen>>i&1]
        for i in candidates:
            nxt=seen|1<<i
            if not all(any((m&nxt)==nxt and m.bit_count()==local[x].bit_count()
                           and all(m&e for e in edges[x]) for m in masks) for x in xs):
                continue
            kids=[search([x for x in xs if x>>i&1==b],nxt) for b in range(2)]
            if None not in kids: return [i,*kids]
        return None
    tree=search(list(rows),0)
    assert tree is not None
    for x in rows:
        node=tree
        seen=0
        while isinstance(node,list):
            i,z,o=node
            assert not seen>>i&1
            seen|=1<<i
            node=o if x>>i&1 else z
        assert node==rows[x] and seen.bit_count()==local[x].bit_count()
        local[x]=seen
    return dict(fixed=fixed,forced=witnesses,local=local,adaptive=tree)

data={2:{},3:{}}
for line in Path('observations').read_text().splitlines():
    n,x,b=map(int,line.split())
    assert x not in data[n]
    data[n][x]=b
answers={}
for n,rows in data.items():
    assert len(rows)==(64 if n==2 else 256)
    a=answers[n]=discover(rows)
    print(n,len(rows),sum(rows.values()),a['fixed'],a['forced'],Counter(map(int.bit_count,a['local'].values())))
    # Independent semantic oracle for the construction in Probe.lean
    for x,b in rows.items():
        j=2 if n==3 and x&128 else (x>>(n+1))&1
        assert b==int((x>>j)&1==(x>>n)&1)
Path('minimum.json').write_text(json.dumps(answers,indent=2)+'\n')

# Compile the observations into a Boolean decision tree. A universal check
# over the finite word verifies agreement with the recorded truth table.
out=['import Std','open Std.Tactic.BVDecide','set_option maxRecDepth 10000','set_option synthInstance.maxSize 5000','set_option maxHeartbeats 12000000']
for n,rows in data.items():
    w=len(rows).bit_length()-1
    a=answers[n]
    def tree(mapping,ix):
        vals=set(mapping.values())
        if len(vals)==1: return str(next(iter(vals)))
        k=min(ix,key=lambda i:sum(len(set(v for x,v in mapping.items() if x>>i&1==b)) for b in (0,1)))
        f,t=[tree({x:v for x,v in mapping.items() if x>>k&1==b},ix-{k}) for b in (0,1)]
        return t if f==t else f'(if x[{k}] then {t} else {f})'
    def val(x): return f'{x}#{w}'
    def cost(x): return ' + '.join(f'(if {x}.getLsbD {i} then 1#4 else 0#4)' for i in range(w))
    # For each insufficient mask choose an indistinguishable alternative.
    # A greedy cover only shrinks the proof. Lean checks every selected pair.
    needs={(x,m) for x in rows for m in rows if m.bit_count()<a['local'][x].bit_count()}
    choices=[]
    while needs:
        x,m=min(needs)
        d=min((x^y for y in rows if rows[x]!=rows[y] and not (x^y)&m),key=lambda i:(i.bit_count(),i))
        choices.append(d)
        needs={(x,m) for x,m in needs if d&m or rows[x]==rows[x^d]}
    print('lower bound perturbations',choices)
    def emit(t,m=0,predict=False):
        if isinstance(t,int): return str(bool(t)).lower() if predict else val(m)
        i,z,o=t
        return f'(if x[{i}] then {emit(o,m|1<<i,predict)} else {emit(z,m|1<<i,predict)})'
    out.extend([f'namespace Case{n}',f'abbrev W := BitVec {w}',
        'def verdict (x : W) : Bool := '+tree({x:str(bool(v)).lower() for x,v in rows.items()},set(range(w))),
        'def plan (x : W) : W := '+emit(a['adaptive']),
        'def predict (x : W) : Bool := '+emit(a['adaptive'],predict=True),
        'theorem predicts : ('+' ∧\n  '.join(f'predict {val(x)} = {str(bool(rows[x])).lower()}' for x in sorted(rows))+') := by decide',
        '#print axioms predicts',
        'def cost (x : W) : BitVec 4 := '+cost('x'),
        'def fixed : W := '+val(a['fixed']),
        'def EnoughAt (x m : W) := ∀ y : W, x &&& m = y &&& m → verdict x = verdict y',
        'theorem table : ('+' ∧\n  '.join(f'verdict {val(x)} = {str(bool(rows[x])).lower()}' for x in sorted(rows))+') := by decide',
        'theorem sufficient (x : W) : EnoughAt x (plan x) ∧ EnoughAt x fixed := by',
        '  constructor <;> intro y h <;> simp only [plan, fixed, verdict] at * <;> bv_decide',
        'theorem minimum (x m : W) (h : EnoughAt x m) : cost (plan x) ≤ cost m := by'])
    out.extend(f'  have p{i} := h (x ^^^ {val(d)})' for i,d in enumerate(choices))
    out.extend(['  clear h','  simp only [plan, cost, verdict] at *','  bv_decide',
        'theorem leastFixed (m : W) (h : ∀ x, EnoughAt x m) : fixed &&& m = fixed := by'])
    out.extend(f'  have p{i} := h {val(x)} {val(y)}' for i,(x,y) in a['forced'].items())
    out.extend(['  clear h','  simp only [fixed, verdict] at *','  bv_decide',
        '#print axioms table','#print axioms minimum','#print axioms leastFixed','#print axioms sufficient',f'end Case{n}'])
Path('Discovered.lean').write_text('\n'.join(out)+'\n')
