#!/usr/bin/env python3
"""Refute a projection only when its source occurrence reaches a checked declaration."""
from pathlib import Path
p=Path("src/renovation.rs")
s=p.read_text()
marker="    // Whole-export admission remains unchanged, including strict table checks."
assert s.count(marker)==1
s=s.replace(marker,'''    // The exact reference profile declares projection permission as part
    // of the inductive interface. An unused table node conveys no warrant.
    if native_meta.as_ref().and_then(|v|v.pointer("/meta/lean/githash")).and_then(Value::as_str)
        ==Some("a8ad4dbebef375bdba9a6233afdb8ad52dbb16cd") {
        if whole_export.as_ref().is_some_and(|rows|nullary::used_forbidden_projection(rows).unwrap_or(false)) {
            return Ok(Outcome::Reject("source-used-forbidden-projection"));
        }
    }
'''+marker)
p.write_text(s)
p=Path("src/renovation/nullary.rs")
s=p.read_text()
s+=r'''
// Necessary source condition, never an admission rule. At the pinned
// renovated interface infer_proj first requires the declared inductive
// name and then has_projections(). An explicit false flag rules out a
// used projection even when the scrutinee's type is otherwise unsupported.
// All visited nodes have exact table dependencies. Table presence alone
// is not a use; root traversal begins only at a checked declaration.
pub(super) fn used_forbidden_projection(rows:&[Value])->Option<bool>{
    use std::collections::HashMap;
    fn used(t:&Tables,root:usize,blocked:&HashSet<usize>,
            lets:&HashMap<usize,[usize;3]>,fuel:&mut usize)->Option<bool>{
        let mut stack=vec![root];let mut visited=HashSet::new();
        while let Some(i)=stack.pop(){
            if !visited.insert(i){continue}
            *fuel=fuel.checked_sub(1)?;
            match t.exprs.get(i)?{
                Expr::Proj(n,_,s)=>{
                    if blocked.contains(n){return Some(true)}
                    stack.push(*s);
                },
                Expr::App(a,b)|Expr::Pi(a,b)|Expr::Lam(a,b)=>{
                    stack.push(*a);stack.push(*b);
                },
                Expr::OrdinaryLet=>stack.extend(lets.get(&i)?.iter().copied()),
                Expr::BVar(_)|Expr::Sort(_)|Expr::Const(..)|Expr::OrdinaryNatLiteral=>{},
            }
        }
        Some(false)
    }
    fn register(t:&Tables,d:&Value,names:&mut HashSet<usize>)->Option<usize>{
        let n=num(d,"name")?;
        need(t.valid_name(n)&&names.insert(n))?;
        Some(n)
    }
    let mut t=Tables::new();
    let mut names=HashSet::new();let mut blocked=HashSet::new();
    let mut lets=HashMap::new();let mut fuel=100_000;
    for row in rows{
        if keys(row,&["inductive"]){
            let b=row.get("inductive")?;
            need(keys(b,&["types","ctors","recs"]))?;
            for ty in arr(b,"types")?{
                let name=register(&t,ty,&mut names)?;
                if boolean(ty,"isUnsafe")==Some(false)&&boolean(ty,"hasProjections")==Some(false){
                    blocked.insert(name);
                }
            }
            for d in arr(b,"ctors")?.iter().chain(arr(b,"recs")?){
                register(&t,d,&mut names)?;
            }
        }else if keys(row,&["def"])||keys(row,&["thm"])||keys(row,&["axiom"]){
            let (d,safe,has_value)=if let Some(d)=row.get("def"){
                (d,d.get("safety")?.as_str()?=="safe",true)
            }else if let Some(d)=row.get("thm"){(d,true,true)}
            else{let d=row.get("axiom")?;(d,boolean(d,"isUnsafe")?==false,false)};
            let n=register(&t,d,&mut names)?;
            if safe{
                if used(&t,num(d,"type")?,&blocked,&lets,&mut fuel)?{return Some(true)}
                if has_value&&used(&t,num(d,"value")?,&blocked,&lets,&mut fuel)?{return Some(true)}
            }
            let _=n;
        }else if keys(row,&["quot"]){
            register(&t,row.get("quot")?,&mut names)?;
        }else if keys(row,&["ie","proj"]){t.add_projection(row)?;}
        else if keys(row,&["ie","letE"]){
            t.add_ordinary_let(row)?;
            let p=row.get("letE")?;
            lets.insert(num(row,"ie")?,[num(p,"type")?,num(p,"value")?,num(p,"body")?]);
        }else if keys(row,&["ie","natVal"]){t.add_nat_literal(row)?;}
        else{t.add(row)?;}
    }
    Some(false)
}
'''
p.write_text(s)
