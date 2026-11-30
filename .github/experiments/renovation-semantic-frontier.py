#!/usr/bin/env python3
"""Build the next source-owned, bounded semantic capabilities, independently."""
import pathlib,sys
variant=sys.argv[1]
assert variant in ("level","literal","eta","combined")
def patch(path, pairs):
    p=pathlib.Path(path);s=p.read_text()
    for a,b in pairs:
        assert s.count(a)==1,(path,a,s.count(a))
        s=s.replace(a,b)
    p.write_text(s)
if variant in ("level","combined"):
    level=r'''
// Each universe parameter is either zero or x+1, x>=0. Within
// that partition the zero test of every subterm is constant, and
// imax reduces to zero or max. Normal forms are max(c, x_i+k_i).
// The finite branch enumeration is exact, not numeric sampling.
// Resource exhaustion gives no equality or inequality authority.
fn partition_compare(a:&LevelTerm,b:&LevelTerm,inequality:bool,budget:&mut Budget)->Option<bool>{
    fn parameters(t:&LevelTerm,p:&mut std::collections::BTreeSet<String>,fuel:&mut Budget,depth:usize)->Option<()>{
        fuel.tick().ok()?;
        if depth>128{return None}
        match t{
            LevelTerm::Zero=>{},
            LevelTerm::Param(n)=>{p.insert(n.clone());if p.len()>8{return None}},
            LevelTerm::Succ(x)=>parameters(x,p,fuel,depth+1)?,
            LevelTerm::Max(x,y)|LevelTerm::IMax(x,y)=>{
                parameters(x,p,fuel,depth+1)?;
                parameters(y,p,fuel,depth+1)?;
            },
        }
        Some(())
    }
    fn merge(mut a:CanonicalLevel,b:CanonicalLevel)->CanonicalLevel{
        a.constant=a.constant.max(b.constant);
        for (n,k) in b.parameters{
            let x=a.parameters.entry(n).or_default();*x=(*x).max(k);
        }
        a
    }
    fn form(t:&LevelTerm,names:&[String],mask:usize,fuel:&mut Budget,depth:usize)->Option<CanonicalLevel>{
        fuel.tick().ok()?;
        if depth>128{return None}
        let zero=||CanonicalLevel{constant:0,parameters:BTreeMap::new()};
        Some(match t{
            LevelTerm::Zero=>zero(),
            LevelTerm::Param(n)=>{
                let i=names.binary_search(n).ok()?;
                if mask&(1usize<<i)==0{zero()}
                else{CanonicalLevel{constant:0,parameters:BTreeMap::from([(n.clone(),1)])}}
            },
            LevelTerm::Succ(x)=>{
                let mut c=form(x,names,mask,fuel,depth+1)?;
                c.constant=c.constant.checked_add(1)?;
                for v in c.parameters.values_mut(){*v=v.checked_add(1)?}
                c
            },
            LevelTerm::Max(x,y)=>merge(form(x,names,mask,fuel,depth+1)?,form(y,names,mask,fuel,depth+1)?),
            LevelTerm::IMax(x,y)=>{
                let r=form(y,names,mask,fuel,depth+1)?;
                if r.constant==0&&r.parameters.is_empty(){zero()}
                else{merge(form(x,names,mask,fuel,depth+1)?,r)}
            }
        })
    }
    // Necessity of each slope bound: take its variable arbitrarily
    // large with all others zero. Necessity of the constant bound:
    // take all variables zero. These conditions also suffice.
    fn le(a:&CanonicalLevel,b:&CanonicalLevel)->bool{
        let minimum=b.parameters.values().copied().fold(b.constant,usize::max);
        a.constant<=minimum && a.parameters.iter().all(|(n,k)|b.parameters.get(n).is_some_and(|v|v>=k))
    }
    let mut p=std::collections::BTreeSet::new();
    parameters(a,&mut p,budget,0)?;parameters(b,&mut p,budget,0)?;
    let names=p.into_iter().collect::<Vec<_>>();
    for mask in 0..(1usize<<names.len()){
        let x=form(a,&names,mask,budget,0)?;let y=form(b,&names,mask,budget,0)?;
        if !le(&x,&y)||(!inequality&&!le(&y,&x)){return Some(false)}
    }
    Some(true)
}
pub(crate) fn partition_leq(a:&LevelTerm,b:&LevelTerm,remaining:&mut usize)->Option<bool>{
    let allowance=(*remaining).min(16_384);
    let mut budget=Budget::new(allowance);
    let result=partition_compare(a,b,true,&mut budget);
    *remaining-=allowance-budget.remaining;
    result
}
thread_local!{static RENOVATED_LEVELS:std::cell::Cell<bool>=const{std::cell::Cell::new(false)};}
pub(crate) fn with_renovated_levels<T>(f:impl FnOnce()->T)->T{
    struct Restore(bool);
    impl Drop for Restore{fn drop(&mut self){RENOVATED_LEVELS.with(|c|c.set(self.0));}}
    let _restore=Restore(RENOVATED_LEVELS.with(|c|c.replace(true)));
    f()
}
fn partition_equality(a:&LevelTerm,b:&LevelTerm,budget:&mut Budget)->Option<Judgment<()>>{
    if !RENOVATED_LEVELS.with(|c|c.get()){return None}
    match partition_compare(a,b,false,budget)?{
        true=>Some(Judgment::proven((),"complete-bounded-zero-positive-universe-partition")),
        false=>Some(Judgment::refuted("universe-partition-counterexample")),
    }
}
#[cfg(test)]
mod partition_tests{
    use super::*;
    fn eval(t:&LevelTerm,p:u64,q:u64)->u64{
        match t{
            LevelTerm::Zero=>0,
            LevelTerm::Param(n)=>if n=="p"{p}else{q},
            LevelTerm::Succ(x)=>eval(x,p,q)+1,
            LevelTerm::Max(a,b)=>eval(a,p,q).max(eval(b,p,q)),
            LevelTerm::IMax(a,b)=>{let v=eval(b,p,q);if v==0{0}else{eval(a,p,q).max(v)}}
        }
    }
    #[test]
    fn exact_partition_matches_independent_numeric_oracle_and_budget_refuses(){
        let p=LevelTerm::param("p");let q=LevelTerm::param("q");
        let seed=[LevelTerm::Zero,p.clone(),q.clone(),succ(p.clone()),succ(q.clone())];
        let mut xs=seed.to_vec();
        for a in &seed{for b in &seed{
            xs.push(LevelTerm::Max(Box::new(a.clone()),Box::new(b.clone())));
            xs.push(LevelTerm::IMax(Box::new(a.clone()),Box::new(b.clone())));
        }}
        let extra=xs.clone();
        for a in &extra{
            xs.push(LevelTerm::IMax(Box::new(p.clone()),Box::new(a.clone())));
            xs.push(LevelTerm::Succ(Box::new(a.clone())));
        }
        let vals=xs.iter().map(|a|(0..=6).flat_map(|p|(0..=6).map(move|q|eval(a,p,q))).collect::<Vec<_>>()).collect::<Vec<_>>();
        for (i,a) in xs.iter().enumerate(){for(j,b)in xs.iter().enumerate(){
            let le=vals[i].iter().zip(&vals[j]).all(|(x,y)|x<=y);
            let eq=vals[i]==vals[j];
            assert_eq!(partition_compare(a,b,true,&mut Budget::new(10000)),Some(le),"{a:?} <= {b:?}");
            assert_eq!(partition_compare(a,b,false,&mut Budget::new(10000)),Some(eq),"{a:?} == {b:?}");
        }}
        assert_eq!(partition_compare(&p,&q,true,&mut Budget::new(0)),None);
    }
}
'''
    patch("src/level.rs",[
        ('pub fn level_equal(left: LevelTerm, right: LevelTerm, budget: usize) -> Judgment<()> {',level+'\npub fn level_equal(left: LevelTerm, right: LevelTerm, budget: usize) -> Judgment<()> {'),
        ('    let Some(left_canonical) = canonical(&left, &mut budget) else {\n        if opaque_max_equal', '    let Some(left_canonical) = canonical(&left, &mut budget) else {\n        if let Some(result)=partition_equality(&left,&right,&mut budget){return result;}\n        if opaque_max_equal'),
        ('    let Some(right_canonical) = canonical(&right, &mut budget) else {\n        if opaque_max_equal','    let Some(right_canonical) = canonical(&right, &mut budget) else {\n        if let Some(result)=partition_equality(&left,&right,&mut budget){return result;}\n        if opaque_max_equal'),
    ])
    patch("src/lib.rs",[('            renovation::check_native(tail,&header)','            level::with_renovated_levels(||renovation::check_native(tail,&header))')])
    p=pathlib.Path("src/renovation/nullary/parametric.rs");s=p.read_text()
    start=s.index("fn leq(a:&U,b:&U,fuel:&mut Budget,depth:usize)");end=s.index("\ntype T=",start)
    original=s[start:end];assert original.count("fn leq(")==1
    wrapper=r'''
fn leq(a:&U,b:&U,fuel:&mut Budget,depth:usize)->Option<bool>{
    use crate::level::LevelTerm as L;
    fn lower(u:&U,f:&mut Budget,depth:usize)->Option<L>{
        f.spend(depth)?;
        Some(match u.as_ref(){
            Universe::Zero=>L::Zero,
            Universe::Param(n)=>L::param(format!("u#{n}")),
            Universe::Succ(x)=>L::Succ(Box::new(lower(x,f,depth+1)?)),
            Universe::Max(a,b)=>L::Max(Box::new(lower(a,f,depth+1)?),Box::new(lower(b,f,depth+1)?)),
            Universe::IMax(a,b)=>L::IMax(Box::new(lower(a,f,depth+1)?),Box::new(lower(b,f,depth+1)?)),
        })
    }
    if leq_sufficient(a,b,fuel,depth)?{return Some(true)}
    let x=lower(a,fuel,depth)?;let y=lower(b,fuel,depth)?;
    crate::level::partition_leq(&x,&y,&mut fuel.0)
}
'''
    p.write_text(s[:start]+original.replace("leq(","leq_sufficient(")+wrapper+s[end:])
if variant in ("literal","combined"):
    # Exact literal typing does not license an arbitrarily deep
    # constructor expansion of a closed numeral. Keep this refusal
    # scoped to native renovation checking; legacy semantics unchanged.
    patch("src/renovation.rs",[
        ('pub(crate) fn check_native<R:BufRead>(reader:R,header:&str)->Checked<Outcome>{', '''thread_local!{
    static BOUNDED_NATIVE_LITERAL_EXPANSION:std::cell::Cell<bool>=const{std::cell::Cell::new(false)};
}
pub(crate) fn native_literal_expansion_allowed(number:&crate::nat::BigNat)->bool{
    !BOUNDED_NATIVE_LITERAL_EXPANSION.with(|c|c.get()) ||
        number.compare(&crate::nat::BigNat::parse_decimal("256").expect("fixed bound"))
            !=std::cmp::Ordering::Greater
}
pub(crate) fn check_native<R:BufRead>(reader:R,header:&str)->Checked<Outcome>{
    struct Restore(bool);
    impl Drop for Restore{fn drop(&mut self){BOUNDED_NATIVE_LITERAL_EXPANSION.with(|c|c.set(self.0));}}
    let _restore=Restore(BOUNDED_NATIVE_LITERAL_EXPANSION.with(|c|c.replace(true)));''')
    ])
    patch("src/machine.rs",[
        ('    fn native_nat_predecessor(&self, number: &crate::nat::BigNat, budget: usize) -> Option<Closure> {',
         '    fn native_nat_predecessor(&self, number: &crate::nat::BigNat, budget: usize) -> Option<Closure> {\n        if !crate::renovation::native_literal_expansion_allowed(number){return None;}')
    ])
    patch("src/renovation/nullary.rs",[
        ('    OrdinaryLet,\n','    OrdinaryLet,\n    OrdinaryNatLiteral,\n'),
        ('    fn add_projection(&mut self,row:&Value)->Option<()> {', '''    fn add_nat_literal(&mut self,row:&Value)->Option<()> {
        need(keys(row,&["ie","natVal"]))?;
        need(num(row,"ie")?==self.exprs.len())?;
        let text=row.get("natVal")?.as_str()?;
        crate::nat::BigNat::parse_decimal(text)?;
        self.exprs.push(Expr::OrdinaryNatLiteral);
        Some(())
    }
    fn add_projection(&mut self,row:&Value)->Option<()> {''')])
    patch("src/renovation/nullary/parametric.rs",[
        ('        Expr::OrdinaryLet=>return None,','        Expr::OrdinaryLet|Expr::OrdinaryNatLiteral=>return None,'),
        ('impl PriorFamilies {','''// Native literal authority is strictly narrower than unary recursion.
pub(super) fn native_nat(t:&Tables,b:&Value)->Option<[crate::id::NameId;4]>{
    let [ind]=arr(b,"types")? else{return None};
    let i=num(ind,"name")?;
    if !t.name(i,0,"Nat"){return None}
    let [zero,succ]=arr(b,"ctors")? else{return None};
    let [rec]=arr(b,"recs")? else{return None};
    let z=num(zero,"name")?;let s=num(succ,"name")?;let r=num(rec,"name")?;
    need(t.name(z,i,"zero")&&t.name(s,i,"succ")&&t.name(r,i,"rec"))?;
    checked_unary_recursion(t,b)?;
    Some([i,z,s,r].map(|n|crate::id::NameId(n as u64)))
}
impl PriorFamilies {''')])
    patch("src/renovation/nullary/composite.rs",[
        ('enum Stage { Family(parametric::CertifiedFamily),','enum Stage { Family(parametric::CertifiedFamily,Option<[NameId;4]>),'),
        ('    let mut eq_certified=false;','    let mut eq_certified=false;\n    let mut nat_certified=false;'),
        ('            stages.push(Stage::Family(cert));','            let nat=parametric::native_nat(&tables,block);\n            if nat.is_some(){need(!nat_certified)?;nat_certified=true;}\n            stages.push(Stage::Family(cert,nat));'),
        ('            else if keys(row,&["ie","proj"]){tables.add_projection(row)?;}','            else if keys(row,&["ie","proj"]){tables.add_projection(row)?;}\n            else if keys(row,&["ie","natVal"]){need(nat_certified)?;tables.add_nat_literal(row)?;}'),
        ('            Stage::Family(cert)=>{','            Stage::Family(cert,native_nat)=>{'),
        ('                    env=env.install_recursor_reduction(name,reduction).ok()?;\n                }','''                    env=env.install_recursor_reduction(name,reduction).ok()?;
                }
                if let Some([type_name,zero,succ,recursor])=native_nat{
                    use crate::syntax::Expr;
                    use crate::id::ExprId;
                    let type_expr=export.exprs.iter_raw().find_map(|(raw,e)|{
                        matches!(e,Expr::Const{name,levels} if *name==type_name&&levels.is_empty()).then_some(ExprId(raw))
                    })?;
                    let virtual_bvar_zero=export.exprs.iter_raw().find_map(|(raw,e)|{
                        matches!(e,Expr::BVar(0)).then_some(ExprId(raw))
                    });
                    env=env.install_nat_primitives(crate::environment::NatPrimitives{
                        type_name,type_expr,zero,succ,recursor,
                        add:None,mul:None,pow:None,land:None,shift_right:None,div:None,modulo:None,
                        sub:None,pred:None,virtual_bvar_zero,ble:None,beq:None
                    }).ok()?;
                }''')])
if variant in ("eta","combined"):
    # Unit-like certificate is derived from the admitted telescope, not a
    # general claim that a type with an asserted eta flag is a singleton.
    p=pathlib.Path("src/renovation/nullary/parametric.rs");s=p.read_text()
    old="field_types,eta_expandable:false,"
    assert s.count(old)==1
    s=s.replace(old,"field_types,eta_expandable:features.eta,")
    p.write_text(s)
    p=pathlib.Path("src/renovation/nullary/composite.rs");s=p.read_text()
    if variant=="combined":
        old="Family(parametric::CertifiedFamily,Option<[NameId;4]>)";new="Family(parametric::CertifiedFamily,Option<[NameId;4]>,Option<NameId>)"
        push="stages.push(Stage::Family(cert,nat));";push_new="stages.push(Stage::Family(cert,nat,unit));"
        stage="Stage::Family(cert,native_nat)=>{";stage_new="Stage::Family(cert,native_nat,unit)=>{"
    else:
        old="Family(parametric::CertifiedFamily)";new="Family(parametric::CertifiedFamily,Option<NameId>)"
        push="stages.push(Stage::Family(cert));";push_new="stages.push(Stage::Family(cert,unit));"
        stage="Stage::Family(cert)=>{";stage_new="Stage::Family(cert,unit)=>{"
    assert s.count(old)==s.count(push)==s.count(stage)==1
    unit=r'''let unit=if let ([ty],[ctor])=(arr(block,"types")?,arr(block,"ctors")?){
                if boolean(ty,"hasEta")?&&boolean(ty,"hasProjections")?&&!boolean(ty,"isRec")?
                    &&num(ty,"numParams")?==0&&num(ty,"numIndices")?==0&&num(ctor,"numFields")?==0 {
                    Some(NameId(num(ty,"name")? as u64))
                }else{None}
            }else{None};
            '''
    s=s.replace(old,new).replace(push,unit+push_new).replace(stage,stage_new)
    old="                env=derivation.finish();"
    assert s.count(old)==1
    s=s.replace(old,old+"\n                if let Some(name)=unit{env=env.install_unit_like_type(name).ok()?;}")
    p.write_text(s)
