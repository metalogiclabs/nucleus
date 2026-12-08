"""Research overlay only. Freeze the registered checker before applying.
Retain only successful small Nat values at a certified projection tail.
Use the existing full authority/closure/levels/mode key and CLOCK cache.
No expected result, expression name, test identity or verdict selects a rule.
"""
from pathlib import Path
import random

p=Path("src/machine.rs")
s=p.read_text()
def patch(a,b):
    global s
    assert s.count(a)==1,(a,s.count(a))
    s=s.replace(a,b)
patch("    exposure_cache: Option<ExposureCache>,",
      "    projection_tail_cache_enabled: bool,\n    exposure_cache: Option<ExposureCache>,")
patch("            exposure_cache: None,",
      "            projection_tail_cache_enabled: true,\n            exposure_cache: None,")
patch("""        let result=self.expose_uncached_internal_with_pending_impl(
            closure,transparency,budget,record_witnesses,preserve_stuck_projection,pending);""",
"""        let mut projection_tails = Vec::new();
        let result=self.expose_uncached_internal_with_pending_impl(
            closure,transparency,budget,record_witnesses,preserve_stuck_projection,pending,
            &mut projection_tails);
        // The exact tail was reached by certified field selection with empty
        // pending spine and a reset cycle guard. Only a completed literal is
        // retained; unknown, neutral, stuck and witness-producing paths are not.
        if let Some(cache)=self.exposure_cache.as_ref()
            && let Some(established)=result.proven_value()
            && matches!(&established.value,Value::NatLit(n) if n.limb_count()<=64)
        {
            let mut local_work=budget;
            let mut entries=cache.borrow_mut();
            for key in projection_tails {
                // Optional publication: charge shared fuel where present.
                if let Some(fuel)=self.exposure_fuel.get(){
                    if fuel==0 {break} self.exposure_fuel.set(Some(fuel-1));
                }else if local_work>0{local_work-=1;}else{break}
                entries.retain_exposure(key,&established.value,||{
                    if let Some(fuel)=self.exposure_fuel.get(){
                        if fuel==0{return false} self.exposure_fuel.set(Some(fuel-1));true
                    }else if local_work>0{local_work-=1;true}else{false}
                });
            }
        }""")
patch("""        mut pending: Vec<Closure>,
    ) -> Judgment<Exposure> {
        let mut visited = VisitSet::new();""",
"""        mut pending: Vec<Closure>,
        projection_tails: &mut Vec<Rc<CachedExposureKey>>,
    ) -> Judgment<Exposure> {
        let mut visited = VisitSet::new();""")
patch("""                            visited.clear();
                            closure = field;
                            continue;
                        }
                        NeutralHead::Const { .. } => {""",
"""                            visited.clear();
                            closure = field;
                            if self.projection_tail_cache_enabled && !record_witnesses
                                && pending.is_empty() && budget>0
                                && self.exposure_fuel.get()!=Some(0)
                                && let Some(cache)=self.exposure_cache.as_ref()
                            {
                                let key=Rc::new(CachedExposureKey::new((
                                    self.authority,closure.clone(),transparency,
                                    preserve_stuck_projection,Vec::new(),
                                )));
                                let hit=cache.borrow_mut().values.get_mut(&key).and_then(|entry|{
                                    if matches!(&entry.value,Value::NatLit(n) if n.limb_count()<=64){
                                        entry.referenced=true;Some(entry.value.clone())
                                    }else{None}
                                });
                                if let Some(value)=hit{
                                    // Charge the next reduction step, as at
                                    // the existing completed-exposure boundary.
                                    if let Some(fuel)=self.exposure_fuel.get(){
                                        self.exposure_fuel.set(Some(fuel-1));
                                    }
                                    return exposed(value,transitions);
                                }
                                // Bound additional retained keys per exposure.
                                if projection_tails.len()<64 {projection_tails.push(key);}
                            }
                            continue;
                        }
                        NeutralHead::Const { .. } => {""")
s += r'''

#[cfg(all(test,feature="diagnostics"))]
mod projection_tail_qualification_20261209 {
    use super::*;
    use crate::nat::BigNat;
    fn numeral(n:&str)->Value { Value::NatLit(BigNat::parse_decimal(n).unwrap()) }
    fn specs()->HashMap<NameId,ProjectionSpec>{
        HashMap::from([(NameId(1),ProjectionSpec{
            constructor:NameId(2),num_params:0,
            field_types:vec![ProjectionFieldType::Derived(ExprId(1))],
            eta_expandable:false,
        })])
    }
    fn run_scale(n:u64, enabled:bool)->(usize,u128){
        let mut exprs=IdTable::default();
        let levels=IdTable::default();
        exprs.insert(ExprId(1),Expr::NatLit(BigNat::parse_decimal("7").unwrap())).unwrap();
        exprs.insert(ExprId(2),Expr::Const{name:NameId(2),levels:vec![]}).unwrap();
        let mut previous=ExprId(1);
        let mut roots=Vec::new();
        for i in 0..n{
            let app=ExprId(3+2*i);let proj=ExprId(4+2*i);
            exprs.insert(app,Expr::App{fun:ExprId(2),arg:previous}).unwrap();
            exprs.insert(proj,Expr::Proj{type_name:NameId(1),index:0,structure:app}).unwrap();
            roots.push(proj);previous=proj;
        }
        let mut machine=Machine::new(AuthorityId(1),&exprs,&levels,HashMap::new())
            .with_projection_specs(specs()).with_exposure_cache(new_exposure_cache());
        machine.projection_tail_cache_enabled=enabled;
        machine.c152_head_active.set(1);
        let start=std::time::Instant::now();
        for id in roots{
            let j=machine.expose(Closure::new(id,EnvFrame::empty()),Transparency::Full,100_000);
            assert_eq!(j.proven_value(),Some(&numeral("7")),"{id:?}: {j:?}");
        }
        let work=machine.c152_head_kinds.borrow().iter().sum::<usize>();
        (work,start.elapsed().as_nanos())
    }
    #[test]
    fn projection_tail_scale(){
        for n in [128,256,512,1024,1600] {
            let (base,base_ns)=run_scale(n,false);
            let (new,new_ns)=run_scale(n,true);
            println!("PROJECTION_SCALE n={n} baseline_heads={base} candidate_heads={new} baseline_ns={base_ns} candidate_ns={new_ns}");
            assert!(new<base,"no causal head-work reduction");
            if n>=512 { assert!(new*4<base,"insufficient head-work reduction"); }
        }
    }
    #[test]
    fn projection_tail_context_controls(){
        let mut exprs=IdTable::default();
        let levels=IdTable::default();
        for (id,expr) in [
            (1,Expr::NatLit(BigNat::parse_decimal("7").unwrap())),
            (2,Expr::Const{name:NameId(2),levels:vec![]}),
            (3,Expr::NatLit(BigNat::parse_decimal("9").unwrap())),
            (4,Expr::BVar(0)),
            (5,Expr::App{fun:ExprId(2),arg:ExprId(4)}),
            (6,Expr::Proj{type_name:NameId(1),index:0,structure:ExprId(5)}),
            (7,Expr::Proj{type_name:NameId(1),index:1,structure:ExprId(5)}),
            (8,Expr::App{fun:ExprId(6),arg:ExprId(1)}),
        ] {exprs.insert(ExprId(id),expr).unwrap();}
        let machine=Machine::new(AuthorityId(1),&exprs,&levels,HashMap::new())
            .with_projection_specs(specs()).with_exposure_cache(new_exposure_cache());
        let frame=|id|EnvFrame::empty().extend(Closure::new(ExprId(id),EnvFrame::empty()));
        for (id,n) in [(1,"7"),(3,"9"),(1,"7"),(3,"9")]{
            let e=frame(id);
            let c=Closure::new(ExprId(6),e.clone());
            assert_eq!(machine.expose(c.clone(),Transparency::Full,128).proven_value(),Some(&numeral(n)));
            assert!(machine.expose(c.clone(),Transparency::Full,0).is_unknown());
            let w=machine.expose_with_witnesses(c,Transparency::Full,128);
            assert_eq!(w.proven_value().map(|e|&e.value),Some(&numeral(n)));
            assert!(machine.expose(Closure::new(ExprId(7),e.clone()),Transparency::Full,128).is_unknown());
            assert!(machine.expose(Closure::new(ExprId(8),e),Transparency::Full,128).is_unknown());
        }
    }
}
'''
p.write_text(s)

# Independent integer oracle for Nucleus's BigNat representation. This is
# separate from the projection ablation and does not import Lean runtime code.
rng=random.Random(16240)
pairs=[(0,0),(1,0),(10**9-1,1),(10**9,10**9-1),(2**64-1,2**32+1)]
for bits in [32,64,128,256,512,1024,2048,4096]:
    pairs.extend((rng.getrandbits(bits),rng.getrandbits(max(1,bits//2))) for _ in range(3))
p=Path("src/nat.rs")
s=p.read_text()+r'''

#[cfg(test)]
mod upstream_arithmetic_20261209 {
    use super::*;
    #[test]
    fn arithmetic_oracle(){
        let cases = [
'''
for a,b in pairs:
    q,r=divmod(a,b) if b else (0,a)
    s+=f'            ("{a}","{b}","{a+b}","{max(0,a-b)}","{a*b}","{q}","{r}"),\n'
s+=r'''
        ];
        for (a,b,add,sub,mul,q,r) in cases{
            let p=|s:&str|BigNat::parse_decimal(s).unwrap();
            let a=p(a);let b=p(b);
            assert_eq!(a.add(&b),p(add));
            assert_eq!(a.sub_trunc(&b),p(sub));
            assert_eq!(a.mul_bounded(&b,&mut 100_000_000),Some(p(mul)));
            assert_eq!(a.div_mod_bounded(&b,&mut 100_000_000),Some((p(q),p(r))));
            assert!(a.mul_bounded(&b,&mut 0).is_none());
            assert!(a.div_mod_bounded(&b,&mut 0).is_none());
        }
        println!("ARITHMETIC_ORACLE cases={} operations={} budget_controls={}",cases.len(),cases.len()*4,cases.len()*2);
    }
}
'''
p.write_text(s)
