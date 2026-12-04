//! Source-derived bounded admission: nonrecursive families, indexed identity,
//! and the closed direct unary recursive family reconstructed below.
//! Validate parameter/field dependent typing in the Sort/Pi/Var/App fragment;
//! no arbitrary constants or axioms in binder types. Derive every constructor
//! result, motive/minor/major telescope, and applicable iota rule from source.
//! Structural comparison is sufficient here, not a completeness claim.
//! Resource caps are refusal boundaries, never shortcuts to acceptance.
use super::*;
use std::rc::Rc;
use std::collections::HashMap;

const MAX_DEPTH:usize=64;
const MAX_ARITY:usize=16;
struct Budget(usize);
impl Budget {
    fn spend(&mut self,depth:usize)->Option<()> {
        need(depth<=MAX_DEPTH && self.0>0)?;
        self.0-=1;Some(())
    }
}

type U=Rc<Universe>;
#[derive(Clone,Debug,Eq,PartialEq)]
enum Universe { Zero, Param(usize), Succ(U), Max(U,U), IMax(U,U) }
fn zero()->U {Rc::new(Universe::Zero)}
fn param(n:usize)->U {Rc::new(Universe::Param(n))}
fn succ(u:U)->U {Rc::new(Universe::Succ(u))}
fn eval_zero(u:&U,positive:bool)->bool {
    match u.as_ref() {
        Universe::Zero=>true,
        Universe::Param(_)=>!positive,
        Universe::Succ(_)=>false,
        Universe::Max(a,b)=>eval_zero(a,positive)&&eval_zero(b,positive),
        Universe::IMax(_,b)=>eval_zero(b,positive),
    }
}
fn scoped(u:&U,ps:&[usize])->bool {
    match u.as_ref(){
        Universe::Zero=>true,
        Universe::Param(n)=>ps.contains(n),
        Universe::Succ(a)=>scoped(a,ps),
        Universe::Max(a,b)|Universe::IMax(a,b)=>scoped(a,ps)&&scoped(b,ps),
    }
}
// Sound sufficient universe inequality. A zero result at every all-positive
// parameter assignment is zero everywhere (zero/nonzero is monotone).
// Never infer a comparison from a finite sample of numeric level magnitudes.
fn leq_sufficient(a:&U,b:&U,fuel:&mut Budget,depth:usize)->Option<bool>{
    fuel.spend(depth)?;
    if a==b || eval_zero(a,true){return Some(true)}
    if let Universe::Succ(y)=b.as_ref(){
        if a==y || leq_sufficient(a,y,fuel,depth+1)? {return Some(true)}
        if let Universe::Succ(x)=a.as_ref(){
            return leq_sufficient(x,y,fuel,depth+1)
        }
    }
    if let Universe::Max(x,y)=a.as_ref(){
        return Some(leq_sufficient(x,b,fuel,depth+1)?&&leq_sufficient(y,b,fuel,depth+1)?)
    }
    if let Universe::Max(x,y)=b.as_ref(){
        return Some(leq_sufficient(a,x,fuel,depth+1)?||leq_sufficient(a,y,fuel,depth+1)?)
    }
    Some(false)
}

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

type T=Rc<Term>;
#[derive(Clone,Debug,Eq,PartialEq)]
enum Term { V(usize), S(U), C(usize,Vec<U>), A(T,T), P(T,T), L(T,T), Proj(usize,usize,T) }
fn var(n:usize)->T{Rc::new(Term::V(n))}
fn sort(u:U)->T{Rc::new(Term::S(u))}
fn constant(n:usize,us:&[U])->T{Rc::new(Term::C(n,us.to_vec()))}
fn app(f:T,a:T)->T{Rc::new(Term::A(f,a))}
fn pi(d:T,b:T)->T{Rc::new(Term::P(d,b))}
fn lam(d:T,b:T)->T{Rc::new(Term::L(d,b))}
fn apps(f:T,args:impl IntoIterator<Item=T>)->T{args.into_iter().fold(f,app)}
fn wrap(ds:&[T],body:T,is_lam:bool)->T{
    ds.iter().rev().fold(body,|b,d|if is_lam{lam(d.clone(),b)}else{pi(d.clone(),b)})
}
fn term_scope(t:&T,ps:&[usize])->bool{
    match t.as_ref(){
        Term::V(_)=>true,
        Term::S(u)=>scoped(u,ps),
        Term::C(_,us)=>us.iter().all(|u|scoped(u,ps)),
        Term::A(a,b)|Term::P(a,b)|Term::L(a,b)=>term_scope(a,ps)&&term_scope(b,ps),
        Term::Proj(_,_,s)=>term_scope(s,ps),
    }
}
fn from_level(t:&Tables,id:usize,fuel:&mut Budget,depth:usize)->Option<U>{
    fuel.spend(depth)?;
    let u=match *t.levels.get(id)?{
        Level::Zero=>Universe::Zero,
        Level::Param(n)=>Universe::Param(n),
        Level::Succ(n)=>Universe::Succ(from_level(t,n,fuel,depth+1)?),
        Level::Max(a,b)=>Universe::Max(from_level(t,a,fuel,depth+1)?,from_level(t,b,fuel,depth+1)?),
        Level::IMax(a,b)=>Universe::IMax(from_level(t,a,fuel,depth+1)?,from_level(t,b,fuel,depth+1)?),
    };
    Some(Rc::new(u))
}
// Register only a transparent definition with the exact type and body of
// the identity on Sort u. The ordinary stage still checks this definition
// before any later family certificate can be installed.
pub(super) fn is_sort_identity(t: &Tables, declaration: &Value) -> Option<bool> {
    let parameters = numbers(declaration, "levelParams")?;
    let [parameter] = parameters.as_slice() else { return Some(false) };
    let Expr::Pi(domain, result) = t.exprs.get(num(declaration, "type")?)? else { return Some(false) };
    let Expr::Lam(binder, body) = t.exprs.get(num(declaration, "value")?)? else { return Some(false) };
    let Expr::Sort(level) = t.exprs.get(*domain)? else { return Some(false) };
    Some(domain == result && domain == binder
        && matches!(t.levels.get(*level), Some(Level::Param(p)) if p == parameter)
        && matches!(t.exprs.get(*body), Some(Expr::BVar(0))))
}

fn identity_sort_argument(t: &Tables, function: usize, argument: usize) -> Option<usize> {
    let Expr::Const(name, levels) = t.exprs.get(function)? else { return None };
    let [universe] = levels.as_slice() else { return None };
    let Expr::Sort(level) = t.exprs.get(argument)? else { return None };
    // Sort v has type Sort (succ v). Check the actual instantiation before
    // contracting the application. Every retained universe stays in scope.
    (t.sort_identities.contains(name)
        && matches!(t.levels.get(*universe), Some(Level::Succ(v)) if v == level)).then_some(*level)
}

fn from_expr(t:&Tables,id:usize,fuel:&mut Budget,depth:usize)->Option<T>{
    fuel.spend(depth)?;
    let e=match t.exprs.get(id)?{
        Expr::BVar(n)=>Term::V(*n),
        Expr::Sort(n)=>Term::S(from_level(t,*n,fuel,depth+1)?),
        Expr::Const(n,us)=>Term::C(*n,us.iter().map(|&u|from_level(t,u,fuel,depth+1)).collect::<Option<Vec<_>>>()?),
        Expr::App(a,b)=>match identity_sort_argument(t,*a,*b){
            Some(level)=>{ t.used_sort_identity.set(true); Term::S(from_level(t,level,fuel,depth+1)?) },
            None=>Term::A(from_expr(t,*a,fuel,depth+1)?,from_expr(t,*b,fuel,depth+1)?),
        },
        Expr::Pi(a,b)=>Term::P(from_expr(t,*a,fuel,depth+1)?,from_expr(t,*b,fuel,depth+1)?),
        Expr::Lam(a,b)=>Term::L(from_expr(t,*a,fuel,depth+1)?,from_expr(t,*b,fuel,depth+1)?),
        Expr::Proj(n,i,s)=>Term::Proj(*n,*i,from_expr(t,*s,fuel,depth+1)?),
        Expr::OrdinaryLet|Expr::OrdinaryNatLiteral=>return None,
    };
    Some(Rc::new(e))
}
// Raise free de Bruijn indices only, leaving bound indices below cutoff.
fn lift(t:&T,n:usize,cutoff:usize,fuel:&mut Budget,depth:usize)->Option<T>{
    fuel.spend(depth)?;
    Some(match t.as_ref(){
        Term::V(i)=>var(if *i>=cutoff {i.checked_add(n)?}else{*i}),
        Term::S(_)|Term::C(..)=>t.clone(),
        Term::A(a,b)=>app(lift(a,n,cutoff,fuel,depth+1)?,lift(b,n,cutoff,fuel,depth+1)?),
        Term::P(a,b)=>pi(lift(a,n,cutoff,fuel,depth+1)?,lift(b,n,cutoff+1,fuel,depth+1)?),
        Term::L(a,b)=>lam(lift(a,n,cutoff,fuel,depth+1)?,lift(b,n,cutoff+1,fuel,depth+1)?),
        Term::Proj(i,j,s)=>Rc::new(Term::Proj(*i,*j,lift(s,n,cutoff,fuel,depth+1)?)),
    })
}
// Capture-avoiding substitution removing the opened binder.
fn subst(t:&T,a:&T,binder:usize,fuel:&mut Budget,depth:usize)->Option<T>{
    fuel.spend(depth)?;
    Some(match t.as_ref(){
        Term::V(i) if *i==binder=>lift(a,binder,0,fuel,depth+1)?,
        Term::V(i)=>var(if *i>binder{i-1}else{*i}),
        Term::S(_)|Term::C(..)=>t.clone(),
        Term::A(x,y)=>app(subst(x,a,binder,fuel,depth+1)?,subst(y,a,binder,fuel,depth+1)?),
        Term::P(x,y)=>pi(subst(x,a,binder,fuel,depth+1)?,subst(y,a,binder+1,fuel,depth+1)?),
        Term::L(x,y)=>lam(subst(x,a,binder,fuel,depth+1)?,subst(y,a,binder+1,fuel,depth+1)?),
        Term::Proj(i,j,s)=>Rc::new(Term::Proj(*i,*j,subst(s,a,binder,fuel,depth+1)?)),
    })
}
fn as_sort(t:&T)->Option<U>{if let Term::S(u)=t.as_ref(){Some(u.clone())}else{None}}
// All constructor-field and parameter-domain terms must have a type derived
// from this closed context. Arbitrary constants, lambdas, reduction and
// recursive hypotheses are not assumed available in this fragment.
#[cfg(test)]
fn infer(t:&T,ctx:&mut Vec<T>,fuel:&mut Budget,depth:usize)->Option<T>{
    infer_with_prior(t,ctx,fuel,depth,&HashMap::new())
}

type PriorTypes=HashMap<usize,(Vec<usize>,T)>;
fn instantiate_prior(t:&T,subst:&HashMap<usize,U>,fuel:&mut Budget,depth:usize)->Option<T>{
    fn level(u:&U,subst:&HashMap<usize,U>,fuel:&mut Budget,depth:usize)->Option<U>{
        fuel.spend(depth)?;
        Some(match u.as_ref(){
            Universe::Zero=>zero(),
            Universe::Param(n)=>subst.get(n)?.clone(),
            Universe::Succ(x)=>succ(level(x,subst,fuel,depth+1)?),
            Universe::Max(x,y)=>Rc::new(Universe::Max(level(x,subst,fuel,depth+1)?,level(y,subst,fuel,depth+1)?)),
            Universe::IMax(x,y)=>Rc::new(Universe::IMax(level(x,subst,fuel,depth+1)?,level(y,subst,fuel,depth+1)?)),
        })
    }
    fuel.spend(depth)?;
    Some(match t.as_ref(){
        Term::V(_)=>t.clone(),
        Term::S(u)=>sort(level(u,subst,fuel,depth+1)?),
        Term::C(n,us)=>constant(*n,&us.iter().map(|u|level(u,subst,fuel,depth+1)).collect::<Option<Vec<_>>>()?),
        Term::A(a,b)=>app(instantiate_prior(a,subst,fuel,depth+1)?,instantiate_prior(b,subst,fuel,depth+1)?),
        Term::P(a,b)=>pi(instantiate_prior(a,subst,fuel,depth+1)?,instantiate_prior(b,subst,fuel,depth+1)?),
        Term::L(a,b)=>lam(instantiate_prior(a,subst,fuel,depth+1)?,instantiate_prior(b,subst,fuel,depth+1)?),
        Term::Proj(n,k,x)=>Rc::new(Term::Proj(*n,*k,instantiate_prior(x,subst,fuel,depth+1)?)),
    })
}
// Only earlier fully reconstructed family types supply constant typing authority.
fn infer_with_prior(t:&T,ctx:&mut Vec<T>,fuel:&mut Budget,depth:usize,prior:&PriorTypes)->Option<T>{
    fuel.spend(depth)?;
    match t.as_ref(){
        Term::V(i)=>{
            let k=ctx.len().checked_sub(i.checked_add(1)?)?;
            lift(ctx.get(k)?,i+1,0,fuel,depth+1)
        },
        Term::S(u)=>Some(sort(succ(u.clone()))),
        Term::C(n,us)=>{
            let (params,ty)=prior.get(n)?;
            need(params.len()==us.len())?;
            let subst=params.iter().copied().zip(us.iter().cloned()).collect::<HashMap<_,_>>();
            instantiate_prior(ty,&subst,fuel,depth+1)
        },
        Term::P(d,b)=>{
            let x=as_sort(&infer_with_prior(d,ctx,fuel,depth+1,prior)?)?;
            ctx.push(d.clone());
            let y=as_sort(&infer_with_prior(b,ctx,fuel,depth+1,prior)?);
            ctx.pop();
            Some(sort(Rc::new(Universe::IMax(x,y?))))
        },
        Term::A(f,a)=>{
            let ft=infer_with_prior(f,ctx,fuel,depth+1,prior)?;
            let Term::P(domain,body)=ft.as_ref()else{return None};
            need(infer_with_prior(a,ctx,fuel,depth+1,prior)?==*domain)?;
            subst(body,a,0,fuel,depth+1)
        },
        _=>None,
    }
}
fn peel(mut t:T,n:usize)->Option<(Vec<T>,T)>{
    need(n<=MAX_ARITY)?;
    let mut domains=Vec::with_capacity(n);
    for _ in 0..n{
        let Term::P(d,b)=t.as_ref()else{return None};
        domains.push(d.clone());t=b.clone();
    }
    Some((domains,t))
}
fn family(i:usize,us:&[U],params:usize,depth:usize)->Option<T>{
    need(depth>=params)?;
    Some(apps(constant(i,us),(0..params).map(|j|var(depth-1-j))))
}
fn fresh_motive(t:&Tables,ps:&[usize],name:usize)->bool{
    for j in 0..=ps.len(){
        let s=if j==0{"u".to_owned()}else{format!("u_{j}")};
        if !ps.iter().any(|&n|t.name(n,0,&s)){
            return t.name(name,0,&s)
        }
    }
    false
}

// A family certificate is constructed only after checking the complete
// source block, including constructor telescopes and every recursor rule.
struct Family {
    name:usize, declared:HashSet<usize>, universes:Vec<usize>,
    ty:T, params:usize, fields:Vec<Vec<T>>, projections:bool,
}
pub(super) fn block(t:&Tables,b:&Value)->Option<()>{checked_family(t,b).map(|_|())}
fn checked_family(t:&Tables,b:&Value)->Option<Family>{
    checked_family_with_prior(t,b,&HashMap::new())
}
fn checked_family_with_prior(t:&Tables,b:&Value,prior:&PriorTypes)->Option<Family>{
    let mut fuel=Budget(100_000);
    need(keys(b,&["types","ctors","recs"]))?;
    let types=arr(b,"types")?;let constructors=arr(b,"ctors")?;let recs=arr(b,"recs")?;
    need(types.len()==1&&recs.len()==1&&constructors.len()<=MAX_ARITY)?;
    let ind=&types[0];let rec=&recs[0];
    need(keys(ind,&["all","ctors","hasEta","hasLargeElim","hasProjections","isImpredicative",
        "isK","isRec","isUnsafe","levelParams","name","numIndices","numNested","numParams","type"]))?;
    need(keys(rec,&["all","isUnsafe","k","levelParams","name","numIndices","numMinors",
        "numMotives","numParams","rules","type"]))?;
    let i=num(ind,"name")?;let r=num(rec,"name")?;let p=num(ind,"numParams")?;
    let ctors=numbers(ind,"ctors")?;let n=ctors.len();
    let ps=numbers(ind,"levelParams")?;
    need(p<=MAX_ARITY&&ps.len()<=MAX_ARITY&&n==constructors.len())?;
    need(t.valid_name(i)&&t.valid_name(r)&&t.name(r,i,"rec"))?;
    let mut declared=HashSet::from([i,r]);
    need(declared.len()==2&&ctors.iter().all(|&x|t.valid_name(x)&&declared.insert(x)))?;
    let mut seen=HashSet::new();
    need(ps.iter().all(|&x|t.valid_name(x)&&seen.insert(x)))?;
    need(numbers(ind,"all")?==[i]&&num(ind,"numIndices")?==0&&num(ind,"numNested")?==0&&
        !boolean(ind,"isUnsafe")?&&!prior.contains_key(&i))?;
    let recursive=boolean(ind,"isRec")?;
    let us=ps.iter().map(|&u|param(u)).collect::<Vec<_>>();
    let ind_type=from_expr(t,num(ind,"type")?,&mut fuel,0)?;
    need(term_scope(&ind_type,&ps))?;
    let (params,tail)=peel(ind_type.clone(),p)?;
    let level=as_sort(&tail)?;
    let mut ctx=Vec::new();
    for d in &params{
        as_sort(&infer_with_prior(d,&mut ctx,&mut fuel,0,prior)?)?;
        ctx.push(d.clone());
    }
    let f=Features::read(ind).ok()?;
    need(!f.imp||eval_zero(&level,true))?;
    need(!f.projections||(n==1&&!f.imp))?;
    need(!f.eta||(f.projections&&!recursive))?;
    need(!recursive||!f.k)?;
    need(!f.k||(n==1&&eval_zero(&level,true)&&num(&constructors[0],"numFields")?==0))?;
    need(!f.large||(!f.imp&&(!eval_zero(&level,false)||n==0||(n==1&&(f.eta||f.k)))))?;
    let mut fields=Vec::<Vec<T>>::new();
    let mut recursive_fields=Vec::<Vec<Option<Vec<T>>>>::new();
    for (j,c) in constructors.iter().enumerate(){
        need(keys(c,&["cidx","induct","isUnsafe","levelParams","name","numFields","numParams","type"]))?;
        need(num(c,"name")?==ctors[j]&&num(c,"induct")?==i&&num(c,"cidx")?==j&&
            num(c,"numParams")?==p&&!boolean(c,"isUnsafe")?&&numbers(c,"levelParams")?==ps)?;
        let ctype=from_expr(t,num(c,"type")?,&mut fuel,0)?;
        need(term_scope(&ctype,&ps))?;
        let (cparams,body)=peel(ctype,p)?;need(cparams==params)?;
        let (fs,end)=peel(body,num(c,"numFields")?)?;
        need(end==family(i,&us,p,p+fs.len())?)?;
        let mut cx=params.clone();
        let mut recs=Vec::new();
        for (k,d) in fs.iter().enumerate(){
            // Peel only strictly positive function domains whose own types
            // are checked without the new family in scope. The recursive
            // codomain must be the identical uniform family at the actual
            // original parameters and universe instantiation.
            let mut binders=Vec::new();let mut tail=d.clone();
            while let Term::P(domain,body)=tail.as_ref(){
                need(binders.len()<MAX_ARITY)?;
                binders.push(domain.clone());tail=body.clone();
            }
            let rec=tail==family(i,&us,p,p+k+binders.len())?;
            let u=if rec {
                need(recursive)?;
                let mut inner=cx.clone();let mut levels=Vec::new();
                for domain in &binders{
                    levels.push(as_sort(&infer_with_prior(domain,&mut inner,&mut fuel,0,prior)?)?);
                    inner.push(domain.clone());
                }
                levels.into_iter().rev().fold(level.clone(),|b,a|Rc::new(Universe::IMax(a,b)))
            } else {
                as_sort(&infer_with_prior(d,&mut cx,&mut fuel,0,prior)?)?
            };
            need(f.imp||leq(&u,&level,&mut fuel,0)?)?;
            cx.push(d.clone());
            recs.push(if rec{Some(binders)}else{None});
        }
        recursive_fields.push(recs);
        fields.push(fs);
    }
    need(recursive==recursive_fields.iter().flatten().any(Option::is_some))?;
    need(numbers(rec,"all")?==[i]&&!boolean(rec,"isUnsafe")?&&boolean(rec,"k")?==f.k&&
        num(rec,"numIndices")?==0&&num(rec,"numParams")?==p&&num(rec,"numMinors")?==n&&num(rec,"numMotives")?==1)?;
    let rps=numbers(rec,"levelParams")?;
    let motive=if f.large{
        need(rps.len()==ps.len()+1&&rps[1..]==ps&&t.valid_name(rps[0])&&fresh_motive(t,&ps,rps[0]))?;
        param(rps[0])
    }else{need(rps==ps)?;zero()};
    let mut common=params.clone();
    common.push(pi(family(i,&us,p,p)?,sort(motive)));
    for (j,fs) in fields.iter().enumerate(){
        let q=fs.len();
        let mut ds=fs.iter().enumerate().map(|(k,d)|lift(d,1+j,k,&mut fuel,0)).collect::<Option<Vec<_>>>()?;
        let mut h=0;
        for (k,rec) in recursive_fields[j].iter().enumerate(){
            let Some(original)=rec else{continue};
            let l=original.len();let mut domains=Vec::new();
            for (a,d) in original.iter().enumerate(){
                let d=lift(d,1+j,k+a,&mut fuel,0)?;
                domains.push(lift(&d,q-k+h,a,&mut fuel,0)?);
            }
            let field=apps(var(q-1-k+h+l),(0..l).map(|a|var(l-1-a)));
            ds.push(wrap(&domains,app(var(j+q+h+l),field),false));
            h+=1;
        }
        let depth=p+1+j+q+h;
        let args=(0..p).map(|k|var(depth-1-k)).chain((0..q).map(|k|var(h+q-1-k)));
        let c=apps(constant(ctors[j],&us),args);
        common.push(wrap(&ds,app(var(j+q+h),c),false));
    }
    let mut rec_binders=common.clone();
    rec_binders.push(family(i,&us,p,p+1+n)?);
    let expected=wrap(&rec_binders,app(var(n+1),var(0)),false);
    let actual=from_expr(t,num(rec,"type")?,&mut fuel,0)?;
    need(actual==expected)?;
    let rules=arr(rec,"rules")?;
    need(rules.len()==if f.large{n}else{0})?;
    for (j,rule) in rules.iter().enumerate(){
        let fs=&fields[j];let q=fs.len();
        need(keys(rule,&["ctor","nfields","rhs"])&&num(rule,"ctor")?==ctors[j]&&num(rule,"nfields")?==q)?;
        let mut binders=common.clone();
        for (k,d) in fs.iter().enumerate(){binders.push(lift(d,1+n,k,&mut fuel,0)?)}
        let mut args=(0..q).map(|k|var(q-1-k)).collect::<Vec<_>>();
        let rec_levels=rps.iter().map(|&u|param(u)).collect::<Vec<_>>();
        for (k,rec_field) in recursive_fields[j].iter().enumerate(){
            let Some(original)=rec_field else{continue};
            let l=original.len();let mut domains=Vec::new();
            for (a,d) in original.iter().enumerate(){
                let d=lift(d,1+n,k+a,&mut fuel,0)?;
                domains.push(lift(&d,q-k,a,&mut fuel,0)?);
            }
            let field=apps(var(q-1-k+l),(0..l).map(|a|var(l-1-a)));
            let call=apps(constant(r,&rec_levels),(0..p+1+n).map(|a|var(p+1+n+q+l-1-a)).chain(std::iter::once(field)));
            args.push(wrap(&domains,call,true));
        }
        let rhs=wrap(&binders,apps(var(n-1-j+q),args),true);
        need(from_expr(t,num(rule,"rhs")?,&mut fuel,0)?==rhs)?;
    }
    Some(Family{name:i,declared,universes:ps,ty:ind_type,params:p,fields,projections:f.projections})
}

// Only successful full reconstruction produces opaque signatures and
// constructor-indexed computation authority. K, small elimination
// and empty-rule recursors never receive an execution certificate.
pub(super) struct CertifiedFamily {
    pub(super) signatures:Vec<crate::inductive::DerivedSignature>,
    pub(super) reduction:Option<(crate::id::NameId,crate::machine::RecursorReduction)>,
    pub(super) projection:Option<(crate::id::NameId,crate::machine::ProjectionSpec)>,
}
#[derive(Default)]
pub(super) struct PriorFamilies(PriorTypes);
// Exact indexed identity family: (A : Sort u) (a : A) (b : A)
// -> Prop; sole constructor returns identity at (a,a). Derive
// every binder and recursor rule from that source shape, not a
// declaration name or a stored K bit. Conservative names/flags
// constrain the first fragment; they never suffice for admission.
pub(super) fn checked_identity(t:&Tables,b:&Value)->Option<CertifiedFamily>{
    use crate::id::{ExprId,NameId};
    use crate::inductive::{DerivedSignature,OpaqueInductiveKind};
    let mut fuel=Budget(100_000);
    need(keys(b,&["types","ctors","recs"]))?;
    let [ind]=arr(b,"types")? else{return None};
    let [ctor]=arr(b,"ctors")? else{return None};
    let [rec]=arr(b,"recs")? else{return None};
    need(keys(ind,&["all","ctors","hasEta","hasLargeElim","hasProjections","isImpredicative",
        "isK","isRec","isUnsafe","levelParams","name","numIndices","numNested","numParams","type"]))?;
    need(keys(ctor,&["cidx","induct","isUnsafe","levelParams","name","numFields","numParams","type"]))?;
    need(keys(rec,&["all","isUnsafe","k","levelParams","name","numIndices","numMinors",
        "numMotives","numParams","rules","type"]))?;
    let i=num(ind,"name")?;let c=num(ctor,"name")?;let r=num(rec,"name")?;
    need(t.valid_name(i)&&t.valid_name(c)&&t.valid_name(r)&&
        HashSet::from([i,c,r]).len()==3&&t.name(c,i,"refl")&&t.name(r,i,"rec"))?;
    let ps=numbers(ind,"levelParams")?;
    let [u]=ps.as_slice() else{return None};
    need(t.valid_name(*u)&&numbers(ind,"all")?==[i]&&numbers(ind,"ctors")?==[c])?;
    need(num(ind,"numParams")?==2&&num(ind,"numIndices")?==1&&num(ind,"numNested")?==0&&
        !boolean(ind,"isRec")?&&!boolean(ind,"isUnsafe")?)?;
    let f=Features::read(ind).ok()?;
    need(!f.imp&&f.large&&f.k&&!f.eta&&!f.projections)?;
    need(num(ctor,"cidx")?==0&&num(ctor,"induct")?==i&&
        num(ctor,"numParams")?==2&&num(ctor,"numFields")?==0&&
        !boolean(ctor,"isUnsafe")?&&numbers(ctor,"levelParams")?==ps)?;
    need(numbers(rec,"all")?==[i]&&!boolean(rec,"isUnsafe")?&&boolean(rec,"k")?&&
        num(rec,"numParams")?==2&&num(rec,"numIndices")?==1&&
        num(rec,"numMotives")?==1&&num(rec,"numMinors")?==1)?;
    let rps=numbers(rec,"levelParams")?;
    let [v,ru]=rps.as_slice() else{return None};
    need(*ru==*u&&*v!=*u&&t.valid_name(*v)&&fresh_motive(t,&ps,*v))?;
    let levels=[param(*u)];
    let eq=|a:usize,x:usize,y:usize|apps(constant(i,&levels),[var(a),var(x),var(y)]);
    let refl=|a:usize,x:usize|apps(constant(c,&levels),[var(a),var(x)]);
    let alpha=sort(param(*u));
    let ty=wrap(&[alpha.clone(),var(0),var(1)],sort(zero()),false);
    let ctor_ty=wrap(&[alpha.clone(),var(0)],eq(1,0,0),false);
    let motive=pi(var(1),pi(eq(2,1,0),sort(param(*v))));
    let minor=apps(var(0),[var(1),refl(2,1)]);
    let common=[alpha,var(0),motive,minor];
    let rec_ty=wrap(&common,pi(var(3),pi(eq(4,3,0),apps(var(3),[var(1),var(0)]))),false);
    let rhs=wrap(&common,var(0),true);
    need(from_expr(t,num(ind,"type")?,&mut fuel,0)?==ty)?;
    need(from_expr(t,num(ctor,"type")?,&mut fuel,0)?==ctor_ty)?;
    need(from_expr(t,num(rec,"type")?,&mut fuel,0)?==rec_ty)?;
    let [rule]=arr(rec,"rules")? else{return None};
    need(keys(rule,&["ctor","nfields","rhs"])&&num(rule,"ctor")?==c&&num(rule,"nfields")?==0)?;
    need(from_expr(t,num(rule,"rhs")?,&mut fuel,0)?==rhs)?;
    let signature=|row:&Value,kind|->Option<DerivedSignature>{
        Some(DerivedSignature{kind,name:NameId(u64::try_from(num(row,"name")?).ok()?),
            level_params:numbers(row,"levelParams")?.into_iter().map(|n|u64::try_from(n).ok().map(NameId)).collect::<Option<Vec<_>>>()?,
            ty:ExprId(u64::try_from(num(row,"type")?).ok()?)})
    };
    // All indexed identity claims were reconstructed above, including
    // the constructor result, exact index telescope, flags and rule RHS.
    // Reuse the independently implemented typed K boundary, which
    // compares the replacement constructor type with the major domain.
    // No rule is inferred from a declaration name or K bit alone.
    let name=|n:usize|u64::try_from(n).ok().map(NameId);
    let reduction=crate::machine::RecursorReduction{
        k:true,num_params:2,num_indices:1,
        level_params:rps.iter().copied().map(name).collect::<Option<Vec<_>>>()?,
        rules:vec![crate::machine::RecursorRule{
            constructor:name(c)?,
            constructor_level_params:ps.iter().copied().map(name).collect::<Option<Vec<_>>>()?,
            num_params:2,num_fields:0,
            rhs:ExprId(u64::try_from(num(rule,"rhs")?).ok()?),
        }],
    };
    Some(CertifiedFamily{signatures:vec![
        signature(ind,OpaqueInductiveKind::Type)?,
        signature(ctor,OpaqueInductiveKind::Constructor)?,
        signature(rec,OpaqueInductiveKind::Recursor)?],
        reduction:Some((name(r)?,reduction)),projection:None})
}

// Closed direct unary recursion: I : Type, zero : I, succ : I -> I.
// Reconstruct the dependent induction telescope and the recursive call in
// the step RHS. An exported recursive flag or a plausible step type alone
// never authorizes an induction hypothesis or executable reduction.
fn checked_unary_recursion(t:&Tables,b:&Value)->Option<(CertifiedFamily,usize,T)>{
    use crate::id::{ExprId,NameId};
    use crate::inductive::{DerivedSignature,OpaqueInductiveKind};
    use crate::machine::{RecursorReduction,RecursorRule};
    let mut fuel=Budget(100_000);
    need(keys(b,&["types","ctors","recs"]))?;
    let [ind]=arr(b,"types")? else{return None};
    let [base,step]=arr(b,"ctors")? else{return None};
    let [rec]=arr(b,"recs")? else{return None};
    need(keys(ind,&["all","ctors","hasEta","hasLargeElim","hasProjections","isImpredicative",
        "isK","isRec","isUnsafe","levelParams","name","numIndices","numNested","numParams","type"]))?;
    need(keys(rec,&["all","isUnsafe","k","levelParams","name","numIndices","numMinors",
        "numMotives","numParams","rules","type"]))?;
    let i=num(ind,"name")?;let z=num(base,"name")?;let s=num(step,"name")?;let r=num(rec,"name")?;
    need(HashSet::from([i,z,s,r]).len()==4&&[i,z,s,r].iter().all(|&n|t.valid_name(n))&&t.name(r,i,"rec"))?;
    need(numbers(ind,"all")?==[i]&&numbers(ind,"ctors")?==[z,s]&&numbers(ind,"levelParams")?.is_empty())?;
    need(num(ind,"numParams")?==0&&num(ind,"numIndices")?==0&&num(ind,"numNested")?==0&&
        boolean(ind,"isRec")?&&!boolean(ind,"isUnsafe")?)?;
    let f=Features::read(ind).ok()?;
    need(f.large&&!f.imp&&!f.k&&!f.projections&&!f.eta)?;
    for (j,c) in [base,step].into_iter().enumerate(){
        need(keys(c,&["cidx","induct","isUnsafe","levelParams","name","numFields","numParams","type"]))?;
        need(num(c,"induct")?==i&&num(c,"cidx")?==j&&num(c,"numParams")?==0&&
            num(c,"numFields")?==j&&!boolean(c,"isUnsafe")?&&numbers(c,"levelParams")?.is_empty())?;
    }
    need(numbers(rec,"all")?==[i]&&!boolean(rec,"isUnsafe")?&&!boolean(rec,"k")?&&
        num(rec,"numParams")?==0&&num(rec,"numIndices")?==0&&num(rec,"numMotives")?==1&&num(rec,"numMinors")?==2)?;
    let ps=numbers(rec,"levelParams")?;
    let [u]=ps.as_slice() else{return None};
    need(t.valid_name(*u)&&fresh_motive(t,&[],*u))?;
    let ind_ty=sort(succ(zero()));
    let node=constant(i,&[]);let base_node=constant(z,&[]);let step_node=constant(s,&[]);
    need(from_expr(t,num(ind,"type")?,&mut fuel,0)?==ind_ty)?;
    need(from_expr(t,num(base,"type")?,&mut fuel,0)?==node)?;
    need(from_expr(t,num(step,"type")?,&mut fuel,0)?==pi(node.clone(),node.clone()))?;
    let motive=pi(node.clone(),sort(param(*u)));
    let minor_base=app(var(0),base_node);
    let minor_step=pi(node.clone(),pi(app(var(2),var(0)),app(var(3),app(step_node,var(1)))));
    let common=[motive,minor_base,minor_step];
    let rec_ty=wrap(&common,pi(node.clone(),app(var(3),var(0))),false);
    need(from_expr(t,num(rec,"type")?,&mut fuel,0)?==rec_ty)?;
    let base_rhs=wrap(&common,var(1),true);
    let recursive_call=apps(constant(r,&[param(*u)]),[var(3),var(2),var(1),var(0)]);
    let mut step_binders=common.to_vec();step_binders.push(node);
    let step_rhs=wrap(&step_binders,apps(var(1),[var(0),recursive_call]),true);
    let rules=arr(rec,"rules")?;need(rules.len()==2)?;
    for (j,(rule,rhs)) in rules.iter().zip([base_rhs,step_rhs]).enumerate(){
        need(keys(rule,&["ctor","nfields","rhs"])&&num(rule,"ctor")?==[z,s][j]&&num(rule,"nfields")?==j)?;
        need(from_expr(t,num(rule,"rhs")?,&mut fuel,0)?==rhs)?;
    }
    let name=|n:usize|u64::try_from(n).ok().map(NameId);
    let signature=|row:&Value,kind|->Option<DerivedSignature>{
        Some(DerivedSignature{kind,name:name(num(row,"name")?)?,
            level_params:numbers(row,"levelParams")?.into_iter().map(name).collect::<Option<Vec<_>>>()?,
            ty:ExprId(u64::try_from(num(row,"type")?).ok()?)})
    };
    let mut checked_rules=Vec::new();
    for (j,rule) in rules.iter().enumerate(){
        checked_rules.push(RecursorRule{constructor:name([z,s][j])?,constructor_level_params:Vec::new(),
            num_params:0,num_fields:j,rhs:ExprId(u64::try_from(num(rule,"rhs")?).ok()?)})
    }
    Some((CertifiedFamily{signatures:vec![signature(ind,OpaqueInductiveKind::Type)?,
        signature(base,OpaqueInductiveKind::Constructor)?,signature(step,OpaqueInductiveKind::Constructor)?,
        signature(rec,OpaqueInductiveKind::Recursor)?],projection:None,reduction:Some((name(r)?,RecursorReduction{
            k:false,num_params:0,num_indices:0,level_params:ps.into_iter().map(name).collect::<Option<Vec<_>>>()?,
            rules:checked_rules,
        }))},i,ind_ty))
}

// Native literal authority is strictly narrower than unary recursion.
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
impl PriorFamilies {
    pub(super) fn remember_ordinary(&mut self,t:&Tables,item:&Value)->Option<()> {
        let n=num(item,"name")?;
        let ps=numbers(item,"levelParams")?;
        let ty=from_expr(t,num(item,"type")?,&mut Budget(100_000),0)?;
        need(term_scope(&ty,&ps)&&!self.0.contains_key(&n))?;
        self.0.insert(n,(ps,ty));
        Some(())
    }
    pub(super) fn certify(&mut self,t:&Tables,b:&Value)->Option<CertifiedFamily> {
        use crate::inductive::{DerivedSignature,OpaqueInductiveKind};
        use crate::id::{ExprId,NameId};
        if let Some(identity)=checked_identity(t,b){
            let [ind]=arr(b,"types")? else{return None};
            let ps=numbers(ind,"levelParams")?;
            let ty=from_expr(t,num(ind,"type")?,&mut Budget(100_000),0)?;
            need(term_scope(&ty,&ps)&&self.0.insert(num(ind,"name")?,(ps,ty)).is_none())?;
            return Some(identity);
        }
        if let Some((recursive,name,ty))=checked_unary_recursion(t,b){
            need(self.0.insert(name,(Vec::new(),ty)).is_none())?;
            return Some(recursive);
        }
        let f=checked_family_with_prior(t,b,&self.0)?;
        let signature=|row:&Value,kind|->Option<DerivedSignature>{
            Some(DerivedSignature{kind,name:NameId(u64::try_from(num(row,"name")?).ok()?),
                level_params:numbers(row,"levelParams")?.into_iter().map(|n|u64::try_from(n).ok().map(NameId)).collect::<Option<Vec<_>>>()?,
                ty:ExprId(u64::try_from(num(row,"type")?).ok()?)})
        };
        let mut out=Vec::new();
        for (tag,kind) in [("types",OpaqueInductiveKind::Type),("ctors",OpaqueInductiveKind::Constructor),("recs",OpaqueInductiveKind::Recursor)]{
            for row in arr(b,tag)? {out.push(signature(row,kind)?);}
        }
        need(self.0.insert(f.name,(f.universes.clone(),f.ty.clone())).is_none())?;
        let ind=arr(b,"types")?.first()?;
        let rec=arr(b,"recs")?.first()?;
        let features=Features::read(ind).ok()?;
        let rules=arr(rec,"rules")?;
        let reduction=if features.large && !features.k && !rules.is_empty(){
            use crate::machine::{RecursorReduction,RecursorRule};
            let name=|i:usize|u64::try_from(i).ok().map(NameId);
            let params=|row:&Value|numbers(row,"levelParams")?.into_iter().map(name).collect::<Option<Vec<_>>>();
            let constructors=arr(b,"ctors")?;
            // Full reconstruction already checked identical ordering,
            // levels, parameters, field count, and derived RHS.
            need(constructors.len()==rules.len())?;
            let mut checked=Vec::new();
            for (ctor,rule) in constructors.iter().zip(rules){
                need(num(ctor,"name")?==num(rule,"ctor")?)?;
                checked.push(RecursorRule{
                    constructor:name(num(ctor,"name")?)?,
                    constructor_level_params:params(ctor)?,
                    num_params:num(ctor,"numParams")?,
                    num_fields:num(ctor,"numFields")?,
                    rhs:ExprId(u64::try_from(num(rule,"rhs")?).ok()?),
                });
            }
            Some((name(num(rec,"name")?)?,RecursorReduction{
                k:false,num_params:num(rec,"numParams")?,num_indices:0,
                level_params:params(rec)?,rules:checked,
            }))
        }else{None};
        // The reconstructed family (not its exported flags alone) owns
        // the constructor telescope. Keep eta disabled in this ablation.
        // Restrict the first bridge to families whose sort is never Prop.
        let (_,tail)=peel(f.ty.clone(),f.params)?;
        let projection=if f.projections && (!eval_zero(&as_sort(&tail)?,false) ||
            (crate::renovation::receiver_profile() && features.eta)){
            use crate::machine::{ProjectionSpec,ProjectionFieldType};
            let [ctor]=arr(b,"ctors")? else{return None};
            let [fields]=f.fields.as_slice() else{return None};
            let mut body=num(ctor,"type")?;
            for _ in 0..f.params { body=t.binder(body,true)?.1; }
            let mut field_types=Vec::new();
            for _ in fields {
                let (domain,rest)=t.binder(body,true)?;
                field_types.push(ProjectionFieldType::Derived(ExprId(u64::try_from(domain).ok()?)));
                body=rest;
            }
            let name=|i:usize|u64::try_from(i).ok().map(NameId);
            Some((name(f.name)?,ProjectionSpec{
                constructor:name(num(ctor,"name")?)?,num_params:f.params,
                field_types,eta_expandable:features.eta,
            }))
        }else{None};
        Some(CertifiedFamily{signatures:out,reduction,projection})
    }
}

mod projection;
pub(in crate::renovation) use projection::projection_export;

#[cfg(test)]
mod tests{
    use super::*;
    #[test]
    fn substitution_and_lifting_are_capture_avoiding(){
        let mut fuel=Budget(1000);
        let t=pi(var(0),app(var(1),var(0)));
        assert_eq!(lift(&t,2,0,&mut fuel,0),Some(pi(var(2),app(var(3),var(0)))));
        assert_eq!(subst(&t,&var(0),0,&mut fuel,0),Some(pi(var(0),app(var(1),var(0)))));
    }
    #[test]
    fn dependent_field_and_universe_constraints(){
        let mut fuel=Budget(1000);
        let u=param(1);
        // α : Sort u, p : α -> Prop, w : α
        let mut cx=vec![sort(u.clone()),pi(var(0),sort(zero())),var(1)];
        let field=app(var(1),var(0));
        assert_eq!(infer(&field,&mut cx,&mut fuel,0),Some(sort(zero())));
        assert_eq!(leq(&u,&zero(),&mut fuel,0),Some(false));
        assert_eq!(leq(&zero(),&u,&mut fuel,0),Some(true));
        assert_eq!(leq(&u,&u,&mut fuel,0),Some(true));
        assert_eq!(infer(&var(9),&mut cx,&mut fuel,0),None);
    }
}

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
