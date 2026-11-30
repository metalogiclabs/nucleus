#!/usr/bin/env python3
"""Prove only structural contradictions, not failure of reconstruction."""
from pathlib import Path
def patch(path,a,b):
    p=Path(path);s=p.read_text();assert s.count(a)==1,(path,a,s.count(a));p.write_text(s.replace(a,b))
patch("src/renovation.rs",
    "    // Whole-export admission remains unchanged, including strict table checks.",
    """    // A checked source contradiction is distinct from unsupported admission.
    if native_meta.is_some(){
        if let Some(reason)=whole_export.as_ref().and_then(|rows|nullary::source_refutation(rows)){
            return Ok(Outcome::Reject(reason));
        }
    }
    // Whole-export admission remains unchanged, including strict table checks.""")
patch("src/renovation/nullary.rs",
    "pub(super) fn composite_outcome(rows:&[Value],meta:Value)->Option<super::Outcome>{",
    """pub(super) fn source_refutation(rows:&[Value])->Option<&'static str>{
    parametric::source_refutation(rows)
}
pub(super) fn composite_outcome(rows:&[Value],meta:Value)->Option<super::Outcome>{""")
p=Path("src/renovation/nullary/parametric.rs")
s=p.read_text()
s+=r'''
// Bounded, source-local necessary conditions. Unknown syntax, unresolved
// names, ambiguous ownership, or budget exhaustion confer no authority.
// Unlike a failed family reconstruction, each returned obstruction is
// witnessed in the actual source signature or its independently read scope.
pub(super) fn source_refutation(rows:&[Value])->Option<&'static str>{
    fn closed(t:&T,depth:usize)->bool{
        match t.as_ref(){
            Term::V(i)=>*i<depth,
            Term::S(_)|Term::C(..)=>true,
            Term::A(a,b)=>closed(a,depth)&&closed(b,depth),
            Term::P(a,b)|Term::L(a,b)=>closed(a,depth)&&closed(b,depth+1),
            Term::Proj(_,_,x)=>closed(x,depth)
        }
    }
    fn arity_ok(t:&T,arities:&HashMap<usize,usize>)->bool{
        match t.as_ref(){
            Term::C(n,us)=>arities.get(n).is_none_or(|k|*k==us.len()),
            Term::V(_)|Term::S(_)=>true,
            Term::A(a,b)|Term::P(a,b)|Term::L(a,b)=>arity_ok(a,arities)&&arity_ok(b,arities),
            Term::Proj(_,_,x)=>arity_ok(x,arities)
        }
    }
    fn signature(t:&Tables,d:&Value,key:&str,arities:&HashMap<usize,usize>,fuel:&mut Budget)->Option<&'static str>{
        let ps=numbers(d,"levelParams")?;
        if !ps.iter().all(|&n|t.valid_name(n))||ps.iter().collect::<HashSet<_>>().len()!=ps.len(){return None}
        let e=from_expr(t,num(d,key)?,fuel,0)?;
        if !closed(&e,0){return Some("source-loose-bound-variable")}
        if !term_scope(&e,&ps){return Some("source-undeclared-universe")}
        if !arity_ok(&e,arities){return Some("source-constant-universe-arity")}
        None
    }
    fn register(d:&Value,t:&Tables,a:&mut HashMap<usize,usize>)->Option<()>{
        let n=num(d,"name")?;
        need(t.valid_name(n)&&!a.contains_key(&n))?;
        a.insert(n,numbers(d,"levelParams")?.len());Some(())
    }
    let mut t=Tables::new();
    let mut a=HashMap::new();
    let mut fuel=Budget(100_000);
    for row in rows{
        if keys(row,&["inductive"]){
            let b=row.get("inductive")?;
            if !keys(b,&["types","ctors","recs"]){return None}
            let ts=arr(b,"types")?;let cs=arr(b,"ctors")?;let rs=arr(b,"recs")?;
            if ts.is_empty(){return None}
            // Nested auxiliary recursors have different source ownership;
            // do not apply the non-nested metadata rule to them.
            let simple=ts.iter().all(|d|num(d,"numNested")==Some(0)&&boolean(d,"isUnsafe")==Some(false))
                &&cs.iter().chain(rs).all(|d|boolean(d,"isUnsafe")==Some(false));
            if simple{
                let mut owner=HashMap::new();
                let mut member=HashMap::new();
                for d in ts{
                    let n=num(d,"name")?;need(t.valid_name(n)&&member.insert(n,d).is_none())?;
                    for (j,c) in numbers(d,"ctors")?.into_iter().enumerate(){
                        need(t.valid_name(c)&&owner.insert(c,(n,j)).is_none())?;
                    }
                }
                let mut actual=HashMap::new();
                for c in cs{
                    let n=num(c,"name")?;need(t.valid_name(n)&&actual.insert(n,c).is_none())?;
                    let Some(&(i,j))=owner.get(&n) else{return Some("source-orphan-constructor")};
                    if num(c,"induct")?!=i||num(c,"cidx")?!=j{
                        return Some("source-constructor-owner-or-index");
                    }
                    let ind=member[&i];
                    if num(c,"numParams")?!=num(ind,"numParams")?{
                        return Some("source-constructor-parameter-count");
                    }
                }
                // Omitted constructors of a safe type are invalid. Omitted
                // recursors are not: the oracle can reconstruct them.
                if owner.keys().any(|n|!actual.contains_key(n)){
                    return Some("source-missing-constructor");
                }
                for rec in rs{
                    for rule in arr(rec,"rules")?{
                        let n=num(rule,"ctor")?;
                        let Some(c)=actual.get(&n) else{return Some("source-recursor-rule-owner")};
                        if num(rule,"nfields")?!=num(c,"numFields")?{
                            return Some("source-recursor-rule-field-count");
                        }
                    }
                }
                // Only direct constructor result heads are used here.
                // A reducible tail may hide further binders; it supplies
                // no exact field-count obstruction.
                for c in cs{
                    let Some(ctype)=from_expr(&t,num(c,"type")?,&mut fuel,0) else{continue};
                    let mut cursor=ctype.clone();let mut domains=Vec::new();
                    while let Term::P(d,b)=cursor.as_ref(){
                        domains.push(d.clone());cursor=b.clone();
                    }
                    let mut head=cursor.clone();
                    while let Term::A(f,_)=head.as_ref(){head=f.clone();}
                    if let Term::C(n,_)=head.as_ref(){
                        let i=num(c,"induct")?;
                        if *n==i{
                            let params=num(c,"numParams")?;
                            if params.checked_add(num(c,"numFields")?)?!=domains.len(){
                                return Some("source-constructor-telescope-count");
                            }
                            // For a predicative, closed, unindexed family
                            // a literal Sort field has type Sort(succ u).
                            // Exact comparison failure here is a witness,
                            // not a heuristic based on the family name.
                            let ind=member[&i];
                            if params==0&&num(ind,"numIndices")?==0&&boolean(ind,"isImpredicative")==Some(false){
                                if let Some(ty)=from_expr(&t,num(ind,"type")?,&mut fuel,0){
                                    if let Term::S(v)=ty.as_ref(){
                                        let ps=numbers(ind,"levelParams")?;
                                        if term_scope(&ty,&ps)&&term_scope(&ctype,&ps){
                                            for d in &domains{
                                                if let Term::S(u)=d.as_ref(){
                                                    if leq(&succ(u.clone()),v,&mut fuel,0)==Some(false){
                                                        return Some("source-constructor-field-universe");
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            // All safe source member signatures own their own universe
            // and term binders. This check does not assume admission.
            for d in ts.iter().chain(cs).chain(rs){
                if boolean(d,"isUnsafe")==Some(false){register(d,&t,&mut a)?;}
            }
            for d in ts.iter().chain(cs){
                if boolean(d,"isUnsafe")==Some(false){
                    if let Some(reason)=signature(&t,d,"type",&a,&mut fuel){return Some(reason)}
                }
            }
        }else if keys(row,&["def"])||keys(row,&["thm"])||keys(row,&["axiom"]){
            let (d,safe,has_value)=if let Some(d)=row.get("def"){(d,d.get("safety")?.as_str()?=="safe",true)}
            else if let Some(d)=row.get("thm"){(d,true,true)}
            else{let d=row.get("axiom")?;(d,boolean(d,"isUnsafe")==Some(false),false)};
            if safe{
                register(d,&t,&mut a)?;
                if let Some(reason)=signature(&t,d,"type",&a,&mut fuel){return Some(reason)}
                if has_value{if let Some(reason)=signature(&t,d,"value",&a,&mut fuel){return Some(reason)}}
            }
        }else if keys(row,&["quot"]){
            register(row.get("quot")?,&t,&mut a)?;
        }else if keys(row,&["ie","proj"]){t.add_projection(row)?;}
        else if keys(row,&["ie","letE"]){t.add_ordinary_let(row)?;}
        else if keys(row,&["ie","natVal"]){t.add_nat_literal(row)?;}
        else{t.add(row)?;}
    }
    None
}
'''
p.write_text(s)
