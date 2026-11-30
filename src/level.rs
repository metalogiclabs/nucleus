use std::collections::{BTreeMap, HashMap, HashSet};
use std::error::Error;
use std::fmt;

use crate::id::{IdTable, LevelId, NameId};
use crate::judgment::Judgment;
use crate::syntax::Level;

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum LevelTerm {
    Zero,
    Succ(Box<LevelTerm>),
    Max(Box<LevelTerm>, Box<LevelTerm>),
    IMax(Box<LevelTerm>, Box<LevelTerm>),
    Param(String),
}

impl LevelTerm {
    pub fn param(name: impl Into<String>) -> Self {
        Self::Param(name.into())
    }
}

pub fn succ(level: LevelTerm) -> LevelTerm {
    LevelTerm::Succ(Box::new(level))
}

pub fn max(left: LevelTerm, right: LevelTerm) -> LevelTerm {
    match (left, right) {
        (LevelTerm::Zero, right) => right,
        (left, LevelTerm::Zero) => left,
        (left, right) if left == right => left,
        (left, right) => LevelTerm::Max(Box::new(left), Box::new(right)),
    }
}

fn level_is_zero_or_one(level: &LevelTerm) -> bool {
    matches!(level, LevelTerm::Zero)
        || matches!(
            level,
            LevelTerm::Succ(inner) if matches!(inner.as_ref(), LevelTerm::Zero)
        )
}

fn level_is_definitely_nonzero(level: &LevelTerm) -> bool {
    match level {
        LevelTerm::Succ(_) => true,
        LevelTerm::Max(left, right) => {
            level_is_definitely_nonzero(left) || level_is_definitely_nonzero(right)
        }
        LevelTerm::Zero | LevelTerm::IMax(_, _) | LevelTerm::Param(_) => false,
    }
}

pub fn level_imax(left: LevelTerm, right: LevelTerm) -> LevelTerm {
    if level_is_zero_or_one(&left) {
        return right;
    }
    if left == right {
        return left;
    }
    match right {
        LevelTerm::Zero => LevelTerm::Zero,
        right if level_is_definitely_nonzero(&right) => max(left, right),
        right => LevelTerm::IMax(Box::new(left), Box::new(right)),
    }
}

pub fn imax(left: LevelTerm, right: LevelTerm) -> LevelTerm {
    level_imax(left, right)
}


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

pub fn level_equal(left: LevelTerm, right: LevelTerm, budget: usize) -> Judgment<()> {
    let mut budget = Budget::new(budget);
    let Ok(left) = simplify(left, &mut budget) else {
        return Judgment::unknown("universe-equality-budget");
    };
    let Ok(right) = simplify(right, &mut budget) else {
        return Judgment::unknown("universe-equality-budget");
    };

    if left == right {
        return Judgment::proven((), "universe-reflexivity");
    }

    let Some(left_canonical) = canonical(&left, &mut budget) else {
        if let Some(result)=partition_equality(&left,&right,&mut budget){return result;}
        if opaque_max_equal(&left, &right, &mut budget) == Some(true) {
            return Judgment::proven((), "max-successor-algebra-with-opaque-imax-atoms");
        }
        if std::env::var_os("NUCLEUS_TRACE_IMAX").is_some() {
            eprintln!("NUCLEUS_IMAX side=left left={left:?} right={right:?}");
        }
        return Judgment::unknown("unresolved-imax-case");
    };
    let Some(right_canonical) = canonical(&right, &mut budget) else {
        if let Some(result)=partition_equality(&left,&right,&mut budget){return result;}
        if opaque_max_equal(&left, &right, &mut budget) == Some(true) {
            return Judgment::proven((), "max-successor-algebra-with-opaque-imax-atoms");
        }
        if std::env::var_os("NUCLEUS_TRACE_IMAX").is_some() {
            eprintln!("NUCLEUS_IMAX side=right left={left:?} right={right:?}");
        }
        return Judgment::unknown("unresolved-imax-case");
    };
    let left = left_canonical;
    let right = right_canonical;
    if budget.exhausted {
        return Judgment::unknown("universe-equality-budget");
    }

    if left == right {
        Judgment::proven((), "canonical-max-successor-algebra")
    } else {
        Judgment::refuted("distinct-canonical-universes")
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LevelError {
    MissingLevel(LevelId),
    MissingSubstitution(NameId),
    Cycle(LevelId),
    BudgetExhausted,
}

impl fmt::Display for LevelError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingLevel(id) => write!(formatter, "missing level id {}", id.0),
            Self::MissingSubstitution(id) => {
                write!(formatter, "missing substitution for name id {}", id.0)
            }
            Self::Cycle(id) => write!(formatter, "cyclic level graph at id {}", id.0),
            Self::BudgetExhausted => write!(formatter, "level instantiation budget exhausted"),
        }
    }
}

impl Error for LevelError {}

pub trait LevelSubstitutionLookup {
    fn lookup_level(&self, name: NameId) -> Option<LevelTerm>;
}

impl LevelSubstitutionLookup for HashMap<NameId, LevelTerm> {
    #[inline]
    fn lookup_level(&self, name: NameId) -> Option<LevelTerm> {
        self.get(&name).cloned()
    }
}

const INLINE_LEVEL_VISIT_CAPACITY: usize = 8;

struct LevelVisitSet {
    inline: [Option<LevelId>; INLINE_LEVEL_VISIT_CAPACITY],
    len: usize,
    overflow: Option<HashSet<LevelId>>,
}

impl LevelVisitSet {
    #[inline]
    fn new() -> Self {
        Self {
            inline: [None; INLINE_LEVEL_VISIT_CAPACITY],
            len: 0,
            overflow: None,
        }
    }

    #[inline]
    fn insert(&mut self, id: LevelId) -> bool {
        if let Some(overflow) = self.overflow.as_mut() {
            return overflow.insert(id);
        }
        if self.inline[..self.len].contains(&Some(id)) {
            return false;
        }
        if self.len < INLINE_LEVEL_VISIT_CAPACITY {
            self.inline[self.len] = Some(id);
            self.len += 1;
            return true;
        }
        let mut overflow = HashSet::with_capacity(INLINE_LEVEL_VISIT_CAPACITY * 2);
        for slot in &self.inline[..self.len] {
            overflow.insert(slot.expect("initialized inline level visit slot"));
        }
        let inserted = overflow.insert(id);
        self.overflow = Some(overflow);
        inserted
    }

    #[inline]
    fn remove(&mut self, id: &LevelId) {
        if let Some(overflow) = self.overflow.as_mut() {
            overflow.remove(id);
            return;
        }
        if let Some(index) = self.inline[..self.len]
            .iter()
            .position(|slot| *slot == Some(*id))
        {
            self.len -= 1;
            self.inline[index] = self.inline[self.len];
            self.inline[self.len] = None;
        }
    }
}

pub fn instantiate_level<S: LevelSubstitutionLookup + ?Sized>(
    levels: &IdTable<LevelId, Level>,
    root: LevelId,
    substitution: &S,
    budget: usize,
) -> Result<LevelTerm, LevelError> {
    let mut remaining = budget;
    let mut visiting = LevelVisitSet::new();
    instantiate(levels, root, substitution, &mut remaining, &mut visiting)
}

fn instantiate<S: LevelSubstitutionLookup + ?Sized>(
    levels: &IdTable<LevelId, Level>,
    id: LevelId,
    substitution: &S,
    remaining: &mut usize,
    visiting: &mut LevelVisitSet,
) -> Result<LevelTerm, LevelError> {
    if *remaining == 0 {
        return Err(LevelError::BudgetExhausted);
    }
    *remaining -= 1;
    if !visiting.insert(id) {
        return Err(LevelError::Cycle(id));
    }
    let level = levels.get(id).ok_or(LevelError::MissingLevel(id))?;
    let result = match level {
        Level::Zero => Ok(LevelTerm::Zero),
        Level::Succ(inner) => {
            instantiate(levels, *inner, substitution, remaining, visiting).map(succ)
        }
        Level::Max(left, right) => {
            let left = instantiate(levels, *left, substitution, remaining, visiting)?;
            let right = instantiate(levels, *right, substitution, remaining, visiting)?;
            Ok(max(left, right))
        }
        Level::IMax(left, right) => {
            let left = instantiate(levels, *left, substitution, remaining, visiting)?;
            let right = instantiate(levels, *right, substitution, remaining, visiting)?;
            Ok(level_imax(left, right))
        }
        Level::Param(name) => substitution
            .lookup_level(*name)
            .ok_or(LevelError::MissingSubstitution(*name)),
    };
    visiting.remove(&id);
    result
}

fn simplify(level: LevelTerm, budget: &mut Budget) -> Result<LevelTerm, ()> {
    budget.tick()?;
    match level {
        LevelTerm::Zero | LevelTerm::Param(_) => Ok(level),
        LevelTerm::Succ(inner) => Ok(succ(simplify(*inner, budget)?)),
        LevelTerm::Max(left, right) => {
            let left = simplify(*left, budget)?;
            let right = simplify(*right, budget)?;
            Ok(max(left, right))
        }
        LevelTerm::IMax(left, right) => {
            let left = simplify(*left, budget)?;
            let right = simplify(*right, budget)?;
            Ok(level_imax(left, right))
        }
    }
}

#[derive(Debug, Eq, PartialEq)]
struct CanonicalLevel {
    constant: usize,
    parameters: BTreeMap<String, usize>,
}

fn canonical(level: &LevelTerm, budget: &mut Budget) -> Option<CanonicalLevel> {
    let mut result = CanonicalLevel {
        constant: 0,
        parameters: BTreeMap::new(),
    };
    if !collect(level, 0, &mut result, budget) {
        return None;
    }
    if result
        .parameters
        .values()
        .any(|offset| *offset >= result.constant)
    {
        result.constant = 0;
    }
    Some(result)
}

fn collect(
    level: &LevelTerm,
    offset: usize,
    result: &mut CanonicalLevel,
    budget: &mut Budget,
) -> bool {
    if budget.tick().is_err() {
        return false;
    }
    match level {
        LevelTerm::Zero => result.constant = result.constant.max(offset),
        LevelTerm::Succ(inner) => {
            let Some(offset) = offset.checked_add(1) else {
                budget.exhausted = true;
                return false;
            };
            return collect(inner, offset, result, budget);
        }
        LevelTerm::Max(left, right) => {
            return collect(left, offset, result, budget) && collect(right, offset, result, budget);
        }
        LevelTerm::IMax(_, _) => return false,
        LevelTerm::Param(name) => {
            let entry = result.parameters.entry(name.clone()).or_default();
            *entry = (*entry).max(offset);
        }
    }
    true
}

struct Budget {
    remaining: usize,
    exhausted: bool,
}

/// An unresolved imax is a nonnegative natural-valued atom. Max and
/// successor laws remain valid around identical atoms, without deciding
/// their zero cases. Unequal atom maps prove nothing: distinct atoms can
/// denote the same universe, so this fallback never refutes equality.
fn opaque_max_equal(left: &LevelTerm, right: &LevelTerm, budget: &mut Budget) -> Option<bool> {
    fn collect_atoms(
        term: &LevelTerm, offset: usize, constant: &mut usize,
        atoms: &mut HashMap<LevelTerm, usize>, budget: &mut Budget,
    ) -> Option<()> {
        budget.tick().ok()?;
        match term {
            LevelTerm::Zero => *constant = (*constant).max(offset),
            LevelTerm::Succ(inner) => collect_atoms(inner, offset.checked_add(1)?, constant, atoms, budget)?,
            LevelTerm::Max(a,b) => {
                collect_atoms(a,offset,constant,atoms,budget)?;
                collect_atoms(b,offset,constant,atoms,budget)?;
            }
            LevelTerm::Param(_) | LevelTerm::IMax(_,_) => {
                let entry=atoms.entry(term.clone()).or_default();
                *entry=(*entry).max(offset);
            }
        }
        Some(())
    }
    let normalize=|term: &LevelTerm, budget: &mut Budget| {
        let mut constant=0;let mut atoms=HashMap::new();
        collect_atoms(term,0,&mut constant,&mut atoms,budget)?;
        if atoms.values().any(|offset| *offset>=constant) {constant=0;}
        Some((constant,atoms))
    };
    let (left_constant,left_atoms)=normalize(left,budget)?;
    let (right_constant,right_atoms)=normalize(right,budget)?;
    if left_constant!=right_constant || left_atoms.len()!=right_atoms.len() {return Some(false);}
    let mut unmatched=right_atoms.into_iter().collect::<Vec<_>>();
    for (left_atom,left_offset) in left_atoms {
        let mut matched=None;
        for (index,(right_atom,right_offset)) in unmatched.iter().enumerate() {
            budget.tick().ok()?;
            if left_offset!=*right_offset {continue;}
            let same=if left_atom==*right_atom {true} else {
                match (&left_atom,right_atom) {
                    (LevelTerm::IMax(a,b),LevelTerm::IMax(c,d)) =>
                        opaque_max_equal(a,c,budget)? && opaque_max_equal(b,d,budget)?,
                    _=>false,
                }
            };
            if same {matched=Some(index);break;}
        }
        let Some(index)=matched else{return Some(false);};
        unmatched.swap_remove(index);
    }
    Some(true)
}

impl Budget {
    fn new(remaining: usize) -> Self {
        Self {
            remaining,
            exhausted: false,
        }
    }

    fn tick(&mut self) -> Result<(), ()> {
        if self.remaining == 0 {
            self.exhausted = true;
            Err(())
        } else {
            self.remaining -= 1;
            Ok(())
        }
    }
}
