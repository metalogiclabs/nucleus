#!/usr/bin/env python3
"""Predeclared bounded receiver-side semantic and resource ablations."""
import sys
from pathlib import Path
variant=sys.argv[1]
assert variant in ("cap","projection","major","both")
def patch(path,old,new):
    p=Path(path);s=p.read_text();assert s.count(old)==1,(path,old,s.count(old));p.write_text(s.replace(old,new))

if variant=="cap":
    # This is a resource-only diagnostic candidate, not a new production limit.
    patch("src/renovation/nullary.rs","pub(super) const MAX_RECORDS: usize = 4096;",
          "pub(super) const MAX_RECORDS: usize = 65_536;")
else:
    # The exact export profile determines the semantics. Do not broaden the
    # legacy route or assume that the later renovation is already deployed.
    patch("src/renovation.rs",
          "    static BOUNDED_NATIVE_LITERAL_EXPANSION:std::cell::Cell<bool>=const{std::cell::Cell::new(false)};",
          """    static BOUNDED_NATIVE_LITERAL_EXPANSION:std::cell::Cell<bool>=const{std::cell::Cell::new(false)};
    static RECEIVER_PROFILE:std::cell::Cell<bool>=const{std::cell::Cell::new(false)};""")
    patch("src/renovation.rs","pub(crate) fn native_literal_expansion_allowed",
          """pub(crate) fn receiver_profile()->bool{
    RECEIVER_PROFILE.with(|p|p.get())
}
pub(crate) fn native_literal_expansion_allowed""")
    patch("src/renovation.rs","    check_inner(reader,true,Some(meta))",
          """    struct RestoreProfile(bool);
    impl Drop for RestoreProfile{fn drop(&mut self){RECEIVER_PROFILE.with(|p|p.set(self.0));}}
    let exact=meta.pointer("/meta/lean/githash").and_then(Value::as_str)
        ==Some("a8ad4dbebef375bdba9a6233afdb8ad52dbb16cd");
    let _profile=RestoreProfile(RECEIVER_PROFILE.with(|p|p.replace(exact)));
    check_inner(reader,true,Some(meta))""")

if variant in ("projection","both"):
    # Pinned upstream init_projs_eta requires one constructor, no indices,
    # non-impredicative family. All those source conditions are already
    # checked. Retain the extra eta constraint for this bounded extension,
    # so the preexisting non-eta mismatch paths are not widened.
    patch("src/renovation/nullary/parametric.rs",
          "let projection=if f.projections && !eval_zero(&as_sort(&tail)?,false){",
          """let projection=if f.projections && (!eval_zero(&as_sort(&tail)?,false) ||
            (crate::renovation::receiver_profile() && features.eta)){""")

if variant in ("major","both"):
    method=r'''
    /// A local may be neutral without its recursor being irreducible:
    /// a checked eta-enabled source family licenses projection rebuilding.
    /// Never synthesize fields from the expected equality result.
    pub(crate) fn receiver_major_eta(&self,source:&Neutral,context:&[TypeValue],budget:usize)->Option<Value>{
        if !crate::renovation::receiver_profile()||budget<512||context.len()>24{return None}
        let NeutralHead::Const{name,levels}=&source.head else{return None};
        let reduction=self.environment.recursor_reduction(*name)?;
        let [rule]=reduction.rules.as_slice() else{return None};
        if reduction.k||reduction.num_indices!=0||reduction.level_params.len()!=levels.len(){return None}
        let required=reduction.num_params.checked_add(3)?;
        if source.spine.len()!=required{return None}
        // Reject reentrant premise requests, rather than assuming their conclusion.
        thread_local!{static ACTIVE:std::cell::Cell<bool>=const{std::cell::Cell::new(false)};}
        if ACTIVE.with(|a|a.replace(true)){return None}
        struct Scope;
        impl Drop for Scope{fn drop(&mut self){ACTIVE.with(|a|a.set(false));}}
        let _scope=Scope;
        let major=source.spine.last()?;
        let allowance=(budget/4).min(4096);
        let Value::Neutral(target)=self.machine().expose(major.clone(),Transparency::Reducible,allowance).proven_value()?.clone() else{return None};
        if !matches!(target.head,NeutralHead::Free(_))||!target.spine.is_empty(){return None}
        // Infer the actual captured major type and use that family's
        // independent source-derived projection certificate.
        let mut fuel=allowance;
        let actual=self.infer_exact_closure_in_context(major,context,&mut fuel,0)?;
        let Value::Neutral(ty)=self.normalize_type_value(&actual,allowance)? else{return None};
        let NeutralHead::Const{name:family,levels:family_levels}=&ty.head else{return None};
        let specs=self.environment.projection_specs();
        let spec=specs.get(family)?;
        if !spec.eta_expandable||spec.constructor!=rule.constructor||
            spec.num_params!=reduction.num_params||spec.num_params!=rule.num_params||
            spec.field_types.len()!=rule.num_fields||ty.spine.len()!=spec.num_params||
            rule.constructor_level_params.len()!=family_levels.len()||rule.num_fields>8{return None}
        // Verify the entire source recursor application against its real
        // dependent telescope before installing a synthetic eta major.
        let mut prefix=Neutral{head:source.head.clone(),spine:Vec::new()};
        let mut fuel=allowance;
        for arg in &source.spine{
            let ftype=self.neutral_result_type(&prefix,context,fuel)?;
            let (domain,_)=self.pi_view(Judgment::proven(ftype,"receiver-eta-prefix"),fuel)?;
            let actual=self.infer_exact_closure_in_context(arg,context,&mut fuel,0)?;
            if !crate::convert::convert_with_policy_in_context(
                self,&actual,&domain,fuel.min(allowance),self.delta_policy,context.len(),context
            ).is_proven(){return None}
            prefix.spine.push(arg.clone());
        }
        for (p,actual) in rule.constructor_level_params.iter().zip(family_levels){
            let i=reduction.level_params.iter().position(|v|v==p)?;
            if !crate::level::level_equal(levels.get(i)?.clone(),actual.clone(),allowance).is_proven(){return None}
        }
        for (a,b) in source.spine.iter().take(spec.num_params).zip(&ty.spine){
            if !crate::convert::convert_with_policy_in_context(
                self,&TypeValue::Term(a.clone()),&TypeValue::Term(b.clone()),allowance,self.delta_policy,context.len(),context
            ).is_proven(){return None}
        }
        let carrier=self.expressions.iter_raw().find_map(|(id,e)|matches!(e,Expr::BVar(0)).then_some(ExprId(id)))?;
        let mut fields=ty.spine.clone();
        for index in 0..rule.num_fields{
            let projection=Neutral{head:NeutralHead::Projection{type_name:*family,index,structure:Box::new(target.clone())},spine:Vec::new()};
            fields.push(Closure::new(carrier,EnvFrame::empty().extend_neutral(projection)));
        }
        let ctor=Neutral{head:NeutralHead::Const{name:rule.constructor,levels:family_levels.clone()},spine:fields};
        let mut expanded=source.clone();
        *expanded.spine.last_mut()?=Closure::new(carrier,EnvFrame::empty().extend_neutral(ctor));
        let machine=self.machine();
        let result=machine.qualified_one_step_recursor_result(&expanded,allowance);
        let value=result.proven_value()?.clone();
        if matches!(&value,Value::Neutral(n) if n==source||n==&expanded){return None}
        #[cfg(feature="diagnostics")]
        eprintln!("RECEIVER_ETA_MAJOR recursor={} family={}",name.0,family.0);
        Some(value)
    }
'''
    patch("src/typecheck.rs","    pub(crate) fn certified_stuck_nonproof_recursor_on_local(",
          method+"\n    pub(crate) fn certified_stuck_nonproof_recursor_on_local(")
    patch("src/convert.rs",
          "                if one_neutral_head_is_free(left, right)\n                    && (checker.certified_stuck_nonproof_recursor_on_local(",
          """                // The source major may be eta-expandable even when neutral.
                if depth==context.len() && crate::renovation::receiver_profile() && current_budget>=512{
                    let reduced=checker.receiver_major_eta(left,context,current_budget)
                        .map(|v|(true,v))
                        .or_else(||checker.receiver_major_eta(right,context,current_budget).map(|v|(false,v)));
                    if let Some((is_left,value))=reduced{
                        if is_left{current_left=value;}else{current_right=value;}
                        current_budget=current_budget.saturating_sub(256);
                        continue;
                    }
                }
                if one_neutral_head_is_free(left, right)
                    && (checker.certified_stuck_nonproof_recursor_on_local(""")
    # Distinguish failure to find a legal eta reduction from a proven
    # stuck non-eta recursor. This is a refusal, not acceptance.
    patch("src/typecheck.rs",
          """        if reduction.k || reduction.level_params.len() != levels.len() {
            return false;
        }
        let required = reduction""",
          """        if reduction.k || reduction.level_params.len() != levels.len() {
            return false;
        }
        if crate::renovation::receiver_profile() && reduction.rules.iter().any(|r|
            self.eta_projection_spec_for_constructor(r.constructor).is_some()){
            return false;
        }
        let required = reduction""")
