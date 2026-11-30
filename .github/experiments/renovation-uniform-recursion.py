#!/usr/bin/env python3
"""Source-derived single-family uniform direct and function-field recursion."""
from pathlib import Path
p=Path("src/renovation/nullary/parametric.rs")
s=p.read_text()
def once(a,b):
    global s
    assert s.count(a)==1,(a,s.count(a))
    s=s.replace(a,b)
# Transport the actual certified universe telescope of earlier families.
helper=r'''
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
'''
once('// Only earlier fully reconstructed closed family types may supply\n// constant typing authority.\n',helper+'// Only earlier fully reconstructed family types supply constant typing authority.\n')
s=s.replace('prior:&HashMap<usize,T>','prior:&PriorTypes')
once('        Term::C(n,us) if us.is_empty()=>prior.get(n).cloned(),','''        Term::C(n,us)=>{
            let (params,ty)=prior.get(n)?;
            need(params.len()==us.len())?;
            let subst=params.iter().copied().zip(us.iter().cloned()).collect::<HashMap<_,_>>();
            instantiate_prior(ty,&subst,fuel,depth+1)
        },''')
once('pub(super) struct PriorFamilies(HashMap<usize,T>);','pub(super) struct PriorFamilies(PriorTypes);')
once('        if let Some(identity)=checked_identity(t,b){return Some(identity);}','''        if let Some(identity)=checked_identity(t,b){
            let [ind]=arr(b,"types")? else{return None};
            let ps=numbers(ind,"levelParams")?;
            let ty=from_expr(t,num(ind,"type")?,&mut Budget(100_000),0)?;
            need(term_scope(&ty,&ps)&&self.0.insert(num(ind,"name")?,(ps,ty)).is_none())?;
            return Some(identity);
        }''')
once('need(self.0.insert(name,ty).is_none())?;','need(self.0.insert(name,(Vec::new(),ty)).is_none())?;')
once('        if f.params==0 && f.universes.is_empty() {\n            need(self.0.insert(f.name,f.ty.clone()).is_none())?;\n        }','        need(self.0.insert(f.name,(f.universes.clone(),f.ty.clone())).is_none())?;')
# A sufficient universe inequality; imax(a,b) is bounded by max(a,b).
once('    if let Universe::Max(x,y)=a.as_ref(){','    if let Universe::Max(x,y)|Universe::IMax(x,y)=a.as_ref(){')
once('    need(numbers(ind,"all")?==[i]&&num(ind,"numIndices")?==0&&num(ind,"numNested")?==0&&\n        !boolean(ind,"isRec")?&&!boolean(ind,"isUnsafe")?)?;', '''    need(numbers(ind,"all")?==[i]&&num(ind,"numIndices")?==0&&num(ind,"numNested")?==0&&
        !boolean(ind,"isUnsafe")?&&!prior.contains_key(&i))?;
    let recursive=boolean(ind,"isRec")?;''')
once('    need(!f.eta||f.projections)?;','    need(!f.eta||(f.projections&&!recursive))?;\n    need(!recursive||!f.k)?;')
once('    let mut fields=Vec::<Vec<T>>::new();','    let mut fields=Vec::<Vec<T>>::new();\n    let mut recursive_fields=Vec::<Vec<Option<Vec<T>>>>::new();')
once('''        let mut cx=params.clone();
        for d in &fs{
            let u=as_sort(&infer_with_prior(d,&mut cx,&mut fuel,0,prior)?)?;
            need(f.imp||leq(&u,&level,&mut fuel,0)?)?;
            cx.push(d.clone());
        }
        fields.push(fs);''','''        let mut cx=params.clone();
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
        fields.push(fs);''')
once('    need(numbers(rec,"all")?==[i]&&!boolean(rec,"isUnsafe")?&&boolean(rec,"k")?==f.k&&','    need(recursive==recursive_fields.iter().flatten().any(Option::is_some))?;\n    need(numbers(rec,"all")?==[i]&&!boolean(rec,"isUnsafe")?&&boolean(rec,"k")?==f.k&&')
once('''    for (j,fs) in fields.iter().enumerate(){
        let q=fs.len();let depth=p+1+j+q;
        let args=(0..p).map(|k|var(depth-1-k)).chain((0..q).map(|k|var(q-1-k)));
        let c=apps(constant(ctors[j],&us),args);
        let ds=fs.iter().enumerate().map(|(k,d)|lift(d,1+j,k,&mut fuel,0)).collect::<Option<Vec<_>>>()?;
        common.push(wrap(&ds,app(var(j+q),c),false));
    }''','''    for (j,fs) in fields.iter().enumerate(){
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
    }''')
once('''        let rhs=wrap(&binders,apps(var(n-1-j+q),(0..q).map(|k|var(q-1-k))),true);''','''        let mut args=(0..q).map(|k|var(q-1-k)).collect::<Vec<_>>();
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
        let rhs=wrap(&binders,apps(var(n-1-j+q),args),true);''')
p.write_text(s)
