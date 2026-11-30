#!/usr/bin/env python3
"""Keep the proven name identity and universe counterexample distinct."""
from pathlib import Path
import sys
variant=sys.argv[1]
assert variant in ("repair","complete")
if variant=="repair":
    raise SystemExit(0)
# Only transport an exact universe refutation through the existing
# definite-obstruction boundary. Do not convert other Unknowns to rejects.
p=Path("src/typecheck.rs");s=p.read_text()
a='fn definite_conversion_obstruction(obstruction: &str) -> bool {\n    matches!(\n        obstruction,\n        "distinct-canonical-universes"'
assert s.count(a)==1
p.write_text(s.replace(a,a+'\n            | "universe-partition-counterexample"'))
# Preserve semantic Name identity inside the native checker, not by
# rewriting the external input stream. An alias normal form is used for
# ACCEPT only, after all original parsing and refutation checks have run.
p=Path("src/renovation.rs");s=p.read_text()
a='    } else if let Some(outcome)=whole_export.as_ref().and_then(|rows| native_meta.and_then(|meta|nullary::ordinary_outcome(rows,meta.clone()).or_else(||nullary::composite_outcome(rows,meta)))) {\n        Ok(outcome)\n    } else {\n        Ok(Outcome::Unknown)\n    }\n}'
b='''    } else if let Some(outcome)=whole_export.as_ref().and_then(|rows| native_meta.as_ref().and_then(|meta|nullary::ordinary_outcome(rows,meta.clone()).or_else(||nullary::composite_outcome(rows,meta.clone())))) {
        Ok(outcome)
    } else if let Some(outcome)=whole_export.as_ref().and_then(|rows|native_meta.and_then(|meta|semantic_names::admit(rows,meta))) {
        Ok(outcome)
    } else {
        Ok(Outcome::Unknown)
    }
}

mod semantic_names;'''
assert s.count(a)==1
p.write_text(s.replace(a,b))
p=Path("src/renovation/semantic_names.rs")
p.write_text(r'''//! Semantic Name quotient for the bounded native 3.2 reconstruction route.
//! Only identical constructor/prefix/name-part trees are identified.
//! No expression, universe, declaration or proof is omitted. Only a
//! redundant encoding of an already decoded Name can be omitted.
//! The normalized stream must independently pass full native admission.
//! Unsupported records or unresolved references yield no authority.
use super::{Value,Outcome};
use std::collections::{HashMap,HashSet};

#[derive(Clone,Debug,Eq,Hash,PartialEq)]
enum Part { Str(String), Num(u64) }
type Names=HashMap<u64,u64>;
fn remap(v:&mut Value, names:&Names)->Option<()>{
    let id=v.as_u64()?;
    *v=Value::from(*names.get(&id)?);Some(())
}
fn field(v:&mut Value,k:&str,names:&Names)->Option<()>{
    remap(v.get_mut(k)?,names)
}
fn list(v:&mut Value,k:&str,names:&Names)->Option<()>{
    for x in v.get_mut(k)?.as_array_mut()?{remap(x,names)?;}
    Some(())
}
fn fields(v:&mut Value,one:&[&str],many:&[&str],names:&Names)->Option<()>{
    for k in one{field(v,k,names)?;}
    for k in many{list(v,k,names)?;}
    Some(())
}
fn exact(v:&Value,keys:&[&str])->bool{
    v.as_object().is_some_and(|m|m.len()==keys.len()&&keys.iter().all(|k|m.contains_key(*k)))
}
fn fresh(v:&Value,declared:&mut HashSet<u64>)->Option<()>{
    let n=v.get("name")?.as_u64()?;
    (n!=0&&declared.insert(n)).then_some(())
}
fn normalize(rows:&[Value])->Option<Vec<Value>>{
    let mut names=Names::from([(0,0)]);
    let mut canonical=HashMap::<(u64,Part),u64>::new();
    let mut declared=HashSet::new();
    let mut out=Vec::with_capacity(rows.len());
    let mut alias=false;
    for original in rows{
        let mut row=original.clone();
        if let Some(id)=row.get("in").and_then(Value::as_u64){
            if id!=names.len() as u64{return None}
            let (k,part)=if exact(&row,&["in","str"]){
                let p=row.get("str")?;
                if !exact(p,&["pre","str"]){return None}
                ("str",Part::Str(p.get("str")?.as_str()?.to_owned()))
            }else if exact(&row,&["in","num"]){
                let p=row.get("num")?;
                if !exact(p,&["pre","i"]){return None}
                ("num",Part::Num(p.get("i")?.as_u64()?))
            }else{return None};
            let parent=*names.get(&row.get(k)?.get("pre")?.as_u64()?)?;
            let key=(parent,part);
            if let Some(&n)=canonical.get(&key){
                names.insert(id,n);alias=true;continue
            }
            let n=canonical.len() as u64+1;
            canonical.insert(key,n);names.insert(id,n);
            *row.get_mut("in")?=Value::from(n);
            *row.get_mut(k)?.get_mut("pre")?=Value::from(parent);
        }else if row.get("il").is_some(){
            if exact(&row,&["il","param"]){field(&mut row,"param",&names)?;}
            else if !["succ","max","imax"].iter().any(|k|exact(&row,&["il",k])){return None}
        }else if row.get("ie").is_some(){
            if exact(&row,&["ie","const"]){field(row.get_mut("const")?,"name",&names)?;}
            else if exact(&row,&["ie","proj"]){field(row.get_mut("proj")?,"typeName",&names)?;}
            else if let Some(k)=["lam","forallE","letE"].into_iter().find(|k|exact(&row,&["ie",k])){
                field(row.get_mut(k)?,"name",&names)?;
            }else if !["sort","bvar","app","natVal","strVal"].iter().any(|k|exact(&row,&["ie",k])){return None}
        }else if exact(&row,&["inductive"]){
            let b=row.get_mut("inductive")?;
            if !exact(b,&["types","ctors","recs"]){return None}
            for t in b.get_mut("types")?.as_array_mut()?{
                fields(t,&["name"],&["levelParams","all","ctors"],&names)?;
                fresh(t,&mut declared)?;
            }
            for t in b.get_mut("ctors")?.as_array_mut()?{
                fields(t,&["name","induct"],&["levelParams"],&names)?;
                fresh(t,&mut declared)?;
            }
            for t in b.get_mut("recs")?.as_array_mut()?{
                fields(t,&["name"],&["levelParams","all"],&names)?;
                for r in t.get_mut("rules")?.as_array_mut()?{field(r,"ctor",&names)?;}
                fresh(t,&mut declared)?;
            }
        }else if let Some(k)=["def","thm","axiom","quot"].into_iter().find(|k|exact(&row,&[k])){
            let d=row.get_mut(k)?;
            fields(d,&["name"],&["levelParams"],&names)?;
            if d.get("all").is_some(){list(d,"all",&names)?;}
            fresh(d,&mut declared)?;
        }else{return None}
        out.push(row);
    }
    alias.then_some(out)
}
pub(super) fn admit(rows:&[Value],meta:Value)->Option<Outcome>{
    // The underlying reconstruction route already imposes the record cap.
    let canonical=normalize(rows)?;
    let mut bytes=Vec::new();
    for r in canonical{
        serde_json::to_writer(&mut bytes,&r).ok()?;
        bytes.push(b'\n');
    }
    // No alias survives normalization, so the fallback cannot loop.
    match super::check_inner(std::io::Cursor::new(bytes),true,Some(meta)){
        Ok(Outcome::AcceptReconstructed)=>Some(Outcome::AcceptReconstructed),
        Ok(Outcome::AcceptOrdinary)=>Some(Outcome::AcceptOrdinary),
        _=>None,
    }
}
#[cfg(test)]
mod tests{
    use super::*;
    use serde_json::json;
    #[test]
    fn equal_trees_coalesce_but_tag_and_prefix_are_preserved(){
        let r=vec![
            json!({"in":1,"str":{"pre":0,"str":"p"}}),
            json!({"in":2,"str":{"pre":0,"str":"p"}}),
            json!({"in":3,"str":{"pre":1,"str":"0"}}),
            json!({"in":4,"str":{"pre":2,"str":"0"}}),
            json!({"in":5,"num":{"pre":2,"i":0}}),
            json!({"il":1,"param":4}),
            json!({"ie":0,"const":{"name":5,"us":[1]}}),
        ];
        let n=normalize(&r).unwrap();
        assert_eq!(n.len(),5);
        assert_eq!(n[1],json!({"in":2,"str":{"pre":1,"str":"0"}}));
        assert_eq!(n[2],json!({"in":3,"num":{"pre":1,"i":0}}));
        assert_eq!(n[3],json!({"il":1,"param":2}));
        assert_eq!(n[4],json!({"ie":0,"const":{"name":3,"us":[1]}}));
        assert!(normalize(&n).is_none());
    }
    #[test]
    fn no_alias_can_hide_a_duplicate_declaration(){
        let rows=vec![
            json!({"in":1,"str":{"pre":0,"str":"p"}}),
            json!({"in":2,"str":{"pre":0,"str":"p"}}),
            json!({"ie":0,"sort":0}),
            json!({"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}),
            json!({"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}),
        ];
        assert!(normalize(&rows).is_none());
    }
}
''')
