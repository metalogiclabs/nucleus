#!/usr/bin/env python3
"""Test sufficient receiver evidence without changing mathematical verdict labels."""
import sys
from pathlib import Path
variant=sys.argv[1]
assert variant in ("scope","cap","identity","combined")
def patch(path,old,new):
    p=Path(path);s=p.read_text();assert s.count(old)==1,(path,old,s.count(old));p.write_text(s.replace(old,new))

if variant in ("cap","combined"):
    # Only the exact renovated native profile uses the increased allowance;
    # legacy and other profiles retain their published 4096-record boundary.
    patch("src/renovation/nullary.rs","pub(super) const MAX_RECORDS: usize = 4096;",
          """const MAX_RECORDS: usize = 4096;
pub(super) fn max_records()->usize{
    if crate::renovation::receiver_profile(){16_384}else{MAX_RECORDS}
}""")
    for path in ["src/renovation/nullary.rs","src/renovation/nullary/composite.rs","src/renovation.rs"]:
        p=Path(path);s=p.read_text()
        s=s.replace("rows.len()<=MAX_RECORDS","rows.len()<=max_records()").replace("rows.len()>MAX_RECORDS","rows.len()>max_records()").replace("rows.len() < nullary::MAX_RECORDS","rows.len() < nullary::max_records()")
        p.write_text(s)

if variant in ("identity","combined"):
    # A source definition of identity over Sort may be eliminated only
    # at an exact, well-typed literal Sort argument. Full source typing is
    # still required at the preceding ordinary declaration stage.
    p=Path("src/renovation/nullary/parametric.rs");s=p.read_text()
    def one(a,b):
        global s
        assert s.count(a)==1,(a,s.count(a));s=s.replace(a,b)
    one("fn checked_family_with_prior(t:&Tables,b:&Value,prior:&PriorTypes)->Option<Family>{",
        r'''fn receiver_identity_sort(t:&T,identities:&HashSet<usize>,fuel:&mut Budget,depth:usize)->Option<T>{
    fuel.spend(depth)?;
    Some(match t.as_ref(){
        Term::V(_)|Term::S(_)|Term::C(..)=>t.clone(),
        Term::P(a,b)=>pi(receiver_identity_sort(a,identities,fuel,depth+1)?,receiver_identity_sort(b,identities,fuel,depth+1)?),
        Term::L(a,b)=>lam(receiver_identity_sort(a,identities,fuel,depth+1)?,receiver_identity_sort(b,identities,fuel,depth+1)?),
        Term::Proj(n,k,x)=>Rc::new(Term::Proj(*n,*k,receiver_identity_sort(x,identities,fuel,depth+1)?)),
        Term::A(f,x)=>{
            let f=receiver_identity_sort(f,identities,fuel,depth+1)?;
            let x=receiver_identity_sort(x,identities,fuel,depth+1)?;
            if let (Term::C(n,us),Term::S(u))=(f.as_ref(),x.as_ref()){
                if identities.contains(n)&&us.as_slice()==[succ(u.clone())]{
                    // The sole supplied universe is exactly the type of
                    // the actual Sort argument; no unknown typing or
                    // universe occurrence is erased by this rewrite.
                    return Some(x)
                }
            }
            app(f,x)
        }
    })
}
fn family_expr(t:&Tables,id:usize,fuel:&mut Budget,depth:usize,identities:&HashSet<usize>)->Option<T>{
    let source=from_expr(t,id,fuel,depth)?;
    if identities.is_empty(){Some(source)}else{receiver_identity_sort(&source,identities,fuel,depth)}
}
fn checked_family_with_prior(t:&Tables,b:&Value,prior:&PriorTypes,identities:&HashSet<usize>)->Option<Family>{''')
    one("checked_family_with_prior(t,b,&HashMap::new())","checked_family_with_prior(t,b,&HashMap::new(),&HashSet::new())")
    a=s.index("fn checked_family_with_prior(");b=s.index("// Only successful full reconstruction",a)
    sub=s[a:b]
    for obj,key in [("ind","type"),("c","type"),("rec","type"),("rule","rhs")]:
        old=f'from_expr(t,num({obj},"{key}")?,&mut fuel,0)'
        assert sub.count(old)==1,(old,sub.count(old))
        sub=sub.replace(old,f'family_expr(t,num({obj},"{key}")?,&mut fuel,0,identities)')
    s=s[:a]+sub+s[b:]
    one("pub(super) struct PriorFamilies(PriorTypes);","pub(super) struct PriorFamilies(PriorTypes,HashSet<usize>);")
    one("pub(super) fn remember_ordinary(&mut self,t:&Tables,item:&Value)->Option<()> {","pub(super) fn remember_ordinary(&mut self,t:&Tables,item:&Value,is_def:bool)->Option<()> {")
    one("        self.0.insert(n,(ps,ty));",
        r'''        if is_def&&crate::renovation::receiver_profile(){
            if let [u]=ps.as_slice(){
                let domain=sort(param(*u));
                if ty==pi(domain.clone(),domain.clone())&&
                    from_expr(t,num(item,"value")?,&mut Budget(100_000),0)==Some(lam(domain,var(0))){
                    // The exact earlier definition and signature, never
                    // its name, authorize this one normalization shape.
                    self.1.insert(n);
                }
            }
        }
        self.0.insert(n,(ps,ty));''')
    one("let f=checked_family_with_prior(t,b,&self.0)?;","let f=checked_family_with_prior(t,b,&self.0,&self.1)?;")
    p.write_text(s)
    patch("src/renovation/nullary/composite.rs","prior.remember_ordinary(&tables,item)","prior.remember_ordinary(&tables,item,is_def)")

if variant in ("scope","combined"):
    # This exact DAG fold is a necessary-condition refutation only. It is
    # consulted AFTER an UNKNOWN from the kernel, never after an error or
    # decisive verdict, and never changes the original export bytes.
    scope=r'''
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

'''
    patch("arena.py","def main():",scope+"def main():")
    patch("arena.py","    return proc.returncode if proc.returncode >= 0 else 128 - proc.returncode",
          """    if proc.returncode==2:
        reason=scope_refutation(raw)
        if reason is not None:
            print(f"NUCLEUS_EXPORT_REFUTATION: {reason}",file=sys.stderr)
            return 1
    return proc.returncode if proc.returncode >= 0 else 128 - proc.returncode""")
