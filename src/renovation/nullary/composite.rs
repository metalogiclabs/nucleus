//! Compose independently reconstructed nonrecursive families and checked
//! ordinary declarations. Omitted conversion rules
//! cannot justify rejection. No raw inductive enters the legacy
//! parser; only reconstructed constructor-specific iota is enabled.
//! Type axioms contribute only a monomorphic sort signature.
use super::*;
use crate::convert::DeltaPolicy;
use crate::environment::{ConstantDecl,Environment};
use crate::id::NameId;
use crate::inductive::ClosedNonrecursiveDerivation;
use crate::level::LevelTerm;
use crate::syntax::{Declaration,QuotKind};
use crate::typecheck::{TypeChecker,TypeValue};
use crate::value::EnvFrame;

enum Stage { TypeAxiom(usize), Family(parametric::CertifiedFamily,Option<[NameId;4]>,Option<NameId>), Ordinary(usize,bool,Option<NameId>), Quotient(usize) }

pub(super) fn check(rows:&[Value],meta:Value)->Option<super::super::Outcome>{
    need(rows.len()<=MAX_RECORDS)?;
    let mut tables=Tables::new();
    let mut prior=parametric::PriorFamilies::default();
    let mut stages=Vec::new();
    let mut names=HashSet::new();
    let mut ordinary_rows=Vec::new();
    let mut count=0usize;
    let mut families=0usize;
    let mut quotient_count=0usize;
    let mut eq_certified=false;
    let mut equality_name=None;
    let mut nat_certified=false;
    // Both source profiles use the same quotient declarations and kernel rules.
    let quotient_profile = matches!(
        meta.pointer("/meta/lean/githash").and_then(Value::as_str),
        Some("a8ad4dbebef375bdba9a6233afdb8ad52dbb16cd" | "3158840ce555275ad679a47fd224d887b45d3d88")
    );
    for row in rows{
        if keys(row,&["inductive"]){
            need(quotient_count==0 || quotient_count==4)?;
            let block=row.get("inductive")?;
            let cert=prior.certify(&tables,block)?;
            if let [ty]=arr(block,"types")? {
                if tables.name(num(ty,"name")?,0,"Eq") {
                    // Quot.lift's equality dependency must be the
                    // independently reconstructed identity family.
                    eq_certified=parametric::checked_identity(&tables,block).is_some();
                    if eq_certified { equality_name=Some(NameId(num(ty,"name")? as u64)); }
                }
            }
            need(cert.signatures.iter().all(|s|names.insert(s.name)))?;
            let nat=parametric::native_nat(&tables,block);
            if nat.is_some(){need(!nat_certified)?;nat_certified=true;}
            let unit=if let ([ty],[ctor])=(arr(block,"types")?,arr(block,"ctors")?){
                if boolean(ty,"hasEta")?&&boolean(ty,"hasProjections")?&&!boolean(ty,"isRec")?
                    &&num(ty,"numParams")?==0&&num(ty,"numIndices")?==0&&num(ctor,"numFields")?==0 {
                    Some(NameId(num(ty,"name")? as u64))
                }else{None}
            }else{None};
            stages.push(Stage::Family(cert,nat,unit));
            families+=1;
            continue;
        }
        if keys(row, &["axiom"]) {
            need(quotient_count == 0 || quotient_count == 4)?;
            let ax = row.get("axiom")?;
            need(keys(ax, &["name", "levelParams", "type", "isUnsafe"]))?;
            let name = num(ax, "name")?;
            need(tables.valid_name(name) && names.insert(NameId(name as u64)))?;
            need(!boolean(ax, "isUnsafe")? && arr(ax, "levelParams")?.is_empty())?;
            need(num(ax, "type")? < tables.exprs.len())?;
            stages.push(Stage::TypeAxiom(count));
            ordinary_rows.push(row.clone());
            count += 1;
            continue;
        }
        if keys(row,&["quot"]){
            need(quotient_profile && eq_certified && quotient_count<4)?;
            let q=row.get("quot")?;
            need(keys(q,&["kind","name","levelParams","type"]))?;
            let roles=["type","ctor","lift","ind"];
            need(q.get("kind")?.as_str()?==roles[quotient_count])?;
            let n=num(q,"name")?;
            need(tables.valid_name(n)&&names.insert(NameId(u64::try_from(n).ok()?)))?;
            let ps=numbers(q,"levelParams")?;
            let mut unique=HashSet::new();
            need(ps.iter().all(|&p|tables.valid_name(p)&&unique.insert(p)))?;
            need(num(q,"type")?<tables.exprs.len())?;
            stages.push(Stage::Quotient(count));
            count+=1;
            quotient_count+=1;
            ordinary_rows.push(row.clone());
            continue;
        }
        let (item,is_def)=if keys(row,&["def"]){(row.get("def")?,true)}
        else if keys(row,&["thm"]){(row.get("thm")?,false)}
        else {
            if keys(row,&["ie","letE"]){tables.add_ordinary_let(row)?;}
            else if keys(row,&["ie","proj"]){tables.add_projection(row)?;}
            else if keys(row,&["ie","natVal"]){need(nat_certified)?;tables.add_nat_literal(row)?;}
            else{tables.add(row)?;}
            ordinary_rows.push(row.clone());
            continue;
        };
        need(quotient_count==0 || quotient_count==4)?;
        if is_def {
            need(keys(item,&["all","hints","levelParams","name","safety","type","value"]))?;
            need(item.get("safety")?.as_str()?=="safe")?;
            let h=item.get("hints")?;
            need(matches!(h.as_str(),Some("opaque"|"abbrev"))||(keys(h,&["regular"])&&num(h,"regular").is_some()))?;
        }else{need(keys(item,&["all","levelParams","name","type","value"]))?;}
        let name=num(item,"name")?;
        need(tables.valid_name(name)&&numbers(item,"all")?==[name])?;
        need(names.insert(NameId(u64::try_from(name).ok()?)))?;
        let ps=numbers(item,"levelParams")?;
        let mut unique=HashSet::new();
        need(ps.iter().all(|&n|tables.valid_name(n)&&unique.insert(n)))?;
        need(num(item,"type")?<tables.exprs.len()&&num(item,"value")?<tables.exprs.len())?;
        // This is a source signature, not admitted authority. The
        // sequential stage must check the entire preceding declaration
        // before installing any later family certificate using it.
        let _=prior.remember_ordinary(&tables,item);
        if is_def && parametric::is_sort_identity(&tables, item) == Some(true) {
            tables.sort_identities.insert(name);
        }
        stages.push(Stage::Ordinary(count,tables.used_sort_identity.get(),equality_name));
        count+=1;
        ordinary_rows.push(row.clone());
    }
    need(families>0&&(quotient_count==0||quotient_count==4))?;
    // No version relabeling. Only ordinary and table rows enter
    // the shared native parser. Family authority is reconstructed.
    let export=crate::parser::parse_composite_native(meta,&ordinary_rows).ok()?.resolve().ok()?;
    need(export.declarations.len()==count)?;
    let limits=crate::checker::Limits::default();
    let policy=DeltaPolicy::GuardedSemanticFallback;
    let mut env=Environment::empty();
    let mut rigid_types = HashSet::new();
    for stage in stages {
        match stage{
            Stage::TypeAxiom(i) => {
                let Declaration::Axiom { name, level_params, ty } = export.declarations.get(i)? else { return None };
                need(level_params.is_empty() && is_type_zero(&export, *ty))?;
                env = env.extend(*name, ConstantDecl::axiom(vec![], *ty)).ok()?;
                rigid_types.insert(*name);
            }
            Stage::Family(cert,native_nat,unit)=>{
                for sig in &cert.signatures {
                    if sig.kind == crate::inductive::OpaqueInductiveKind::Type &&
                        sig.level_params.is_empty() && is_type_zero(&export, sig.ty) {
                        rigid_types.insert(sig.name);
                    }
                }
                let mut derivation=ClosedNonrecursiveDerivation::begin(&env);
                derivation.promote_all(&export,cert.signatures,limits.judgment_steps,policy).ok()?;
                env=derivation.finish();
                if let Some(name)=unit{env=env.install_unit_like_type(name).ok()?;}
                if let Some((name,spec))=cert.projection{
                    env=env.install_projection_spec(name,spec).ok()?;
                }
                if let Some((name,reduction))=cert.reduction{
                    env=env.install_recursor_reduction(name,reduction).ok()?;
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
                }
            },
            Stage::Quotient(i)=>{
                let Declaration::Quot{name,level_params,ty,kind}=export.declarations.get(i)? else{return None};
                env=crate::checker::check_quot_declaration(&export,&env,*name,level_params,*ty,*kind,limits,policy,true).ok()?;
                if *kind==QuotKind::Ind { need(env.quot_primitives().is_some())?; }
            },
            Stage::Ordinary(i,used_sort_identity,equality_name)=>{
                let (name,ps,ty,value,hint)=match export.declarations.get(i)?{
                    Declaration::Definition{name,level_params,ty,value,preferred_for_reduction}=>
                        (*name,level_params.clone(),*ty,*value,Some(*preferred_for_reduction)),
                    Declaration::Theorem{name,level_params,ty,value,..}=>
                        (*name,level_params.clone(),*ty,*value,None),
                    _=>return None,
                };
                // A newly reconstructed family can expose much more conversion
                // work in its consumers. Exhaustion remains a decline.
                const SORT_IDENTITY_JUDGMENT_STEPS: usize = 768;
                let budget = if used_sort_identity {
                    limits.judgment_steps.min(SORT_IDENTITY_JUDGMENT_STEPS)
                } else {
                    limits.judgment_steps
                };
                let checker=TypeChecker::with_level_substitution(
                    &export.exprs,&export.levels,&env,
                    ps.iter().map(|p|(*p,LevelTerm::param(format!("u#{}",p.0)))).collect()
                ).with_delta_policy(policy);
                if hint.is_some(){need(checker.is_type(ty,budget).is_proven())?;}
                else{need(checker.is_proposition(ty,budget).is_proven())?;}
                let expected=TypeValue::Term(checker.closure(ty,EnvFrame::empty()));
                if !checker.check_formed(value,&expected,budget).is_proven() {
                    if !rigid_types.is_empty() && distinct_type_indices(
                        &checker, &export, value, ty, equality_name, &rigid_types, budget
                    ) == Some(true) {
                        return Some(super::super::Outcome::Reject("distinct-rigid-type-index"));
                    }
                    if hint.is_none() {
                        if let (Some(eq), Some(nat)) = (equality_name, env.nat_primitives()) {
                            if incompatible_nat_equality(&checker, value, ty, eq, nat, budget) == Some(true) {
                                return Some(super::super::Outcome::Reject("distinct-nat-equality-index"));
                            }
                        }
                    }
                    return None;
                }
                let d=if let Some(h)=hint{ConstantDecl::definition(ps,ty,value,h)}
                else{ConstantDecl::theorem(ps,ty)};
                env=env.extend(name,d).ok()?;
            }
        }
    }
    Some(super::super::Outcome::AcceptReconstructed)
}

// A failed conversion alone supplies no negative evidence. Compare corresponding
// indices only after independently inferring the proof type and recognizing
// both types as applications of the reconstructed equality family to Nat.
fn incompatible_nat_equality(
    checker: &TypeChecker<'_>, proof: crate::id::ExprId, target: crate::id::ExprId,
    eq: NameId, nat: &crate::environment::NatPrimitives, budget: usize,
) -> Option<bool> {
    use crate::machine::Transparency;
    use crate::value::{Closure, NeutralHead, Value};

    let inferred = checker.infer(proof, budget);
    let TypeValue::Term(actual) = inferred.proven_value()? else { return None };
    let machine = checker.machine();
    let expose = |term: Closure| {
        machine.expose(term, Transparency::Full, budget.min(512)).proven_value().cloned()
    };
    let indices = |term| {
        let Value::Neutral(head) = expose(term)? else { return None };
        let NeutralHead::Const { name, .. } = head.head else { return None };
        let [carrier, lhs, rhs] = head.spine.as_slice() else { return None };
        let Value::Neutral(ty) = expose(carrier.clone())? else { return None };
        if name != eq || !ty.spine.is_empty() ||
            !matches!(ty.head, NeutralHead::Const { name, ref levels } if name == nat.type_name && levels.is_empty()) {
            return None;
        }
        Some([lhs.clone(), rhs.clone()])
    };
    let zero = |term| match expose(term)? {
        Value::NatLit(n) => Some(n.is_zero()),
        Value::Neutral(v) => match v.head {
            NeutralHead::Const { name, levels } if levels.is_empty() => {
                if name == nat.zero && v.spine.is_empty() { Some(true) }
                else if name == nat.succ && v.spine.len() == 1 { Some(false) }
                else { None }
            }
            _ => None,
        },
        _ => None,
    };
    let actual = indices(actual.clone())?;
    let expected = indices(checker.closure(target, EnvFrame::empty()))?;
    Some(actual.into_iter().zip(expected).any(|(left,right)| {
        matches!((zero(left),zero(right)), (Some(a),Some(b)) if a != b)
    }))
}

fn is_type_zero(export: &crate::parser::ResolvedExport, ty: crate::id::ExprId) -> bool {
    use crate::syntax::{Expr, Level};
    matches!(export.exprs.get(ty), Some(Expr::Sort(l))
        if matches!(export.levels.get(*l), Some(Level::Succ(z)) if z.0 == 0))
}

// Distinct monomorphic type constants cannot delta-reduce. The registry contains
// only validated type axioms and inductive families, never transparent aliases.
fn distinct_type_indices(
    checker: &TypeChecker<'_>, export: &crate::parser::ResolvedExport,
    value: crate::id::ExprId, ty: crate::id::ExprId, eq: Option<NameId>,
    rigid: &HashSet<NameId>, budget: usize,
) -> Option<bool> {
    use crate::machine::Transparency;
    use crate::syntax::Expr;
    use crate::value::{Closure, FreeId, NeutralHead, Value};

    let machine = checker.machine();
    let expose = |term: Closure| machine.expose(term, Transparency::Full, budget.min(512))
        .proven_value().cloned();
    let rigid_name = |term| {
        let Value::Neutral(n) = expose(term)? else { return None };
        let NeutralHead::Const { name, levels } = n.head else { return None };
        (n.spine.is_empty() && levels.is_empty() && rigid.contains(&name)).then_some(name)
    };
    let apart = |a,b| matches!((rigid_name(a),rigid_name(b)), (Some(x),Some(y)) if x != y);
    let target = expose(checker.closure(ty, EnvFrame::empty()))?;
    // An identity lambda must return its argument at the required codomain.
    if let Value::Pi { domain, body } = target {
        let Expr::Lam { body: result, .. } = export.exprs.get(value)? else { return None };
        if export.exprs.get(*result) != Some(&Expr::BVar(0)) { return None }
        return Some(apart(domain, body.under_free(FreeId(0))));
    }
    let eq = eq?;
    let indices = |v| {
        let Value::Neutral(n) = v else { return None };
        let NeutralHead::Const { name, .. } = n.head else { return None };
        let [carrier, a, b] = n.spine.as_slice() else { return None };
        if name != eq || expose(carrier.clone())? != Value::Sort(crate::level::succ(LevelTerm::Zero)) {
            return None
        }
        Some([a.clone(), b.clone()])
    };
    let expected = indices(target)?;
    let actual = checker.infer(value, budget);
    let TypeValue::Term(term) = actual.proven_value()? else { return None };
    let actual = indices(expose(term.clone())?)?;
    Some(actual.into_iter().zip(expected).any(|(a,b)| apart(a,b)))
}
