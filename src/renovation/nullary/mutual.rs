//! A complete standalone block of two monomorphic Type families. Constructors
//! are leaves or take one field of the other family. No block is installed in
//! an environment, so this certificate grants no authority to later terms.
use super::*;

struct Constructor {
    name: usize,
    owner: usize,
    recursive: bool,
}

struct Block<'a> {
    tables: &'a Tables,
    names: [usize; 2],
    recursors: [usize; 2],
    constructors: Vec<Constructor>,
    universe: usize,
}

impl Block<'_> {
    // Peel motives and minors in declaration order. At minor j, motive i is
    // at index j + 1 - i. Each subsequent binder shifts that index by one.
    fn prefix(&self, mut e: usize, pi: bool) -> Option<usize> {
        let t = self.tables;
        for name in self.names {
            let (motive, tail) = t.binder(e, pi)?;
            let (family, sort) = t.binder(motive, true)?;
            need(t.constant(family, name) && t.motive_level(sort, Some(self.universe)))?;
            e = tail;
        }
        for (j, c) in self.constructors.iter().enumerate() {
            let (minor, tail) = t.binder(e, pi)?;
            let motive = j + 1 - c.owner;
            if c.recursive {
                let other = 1 - c.owner;
                let (field, body) = t.binder(minor, true)?;
                let (ih, result) = t.binder(body, true)?;
                need(t.constant(field, self.names[other]))?;
                need(t.app_of(ih, j + 2 - other, |x| t.variable(x, 0)))?;
                need(t.app_of(result, motive + 2, |x| {
                    matches!(t.exprs.get(x),Some(Expr::App(f,a))
                        if t.constant(*f,c.name) && t.variable(*a,1))
                }))?;
            } else {
                need(t.app_of(minor, motive, |x| t.constant(x, c.name)))?;
            }
            e = tail;
        }
        Some(e)
    }

    fn rule(&self, j: usize, rule: &Value) -> Option<()> {
        let t = self.tables;
        let c = &self.constructors[j];
        need(keys(rule, &["ctor", "nfields", "rhs"]))?;
        need(num(rule,"ctor")? == c.name && num(rule,"nfields")? == usize::from(c.recursive))?;
        let body = self.prefix(num(rule,"rhs")?, false)?;
        let count = self.constructors.len();
        if !c.recursive {
            return need(t.variable(body, count - 1 - j));
        }
        let other = 1 - c.owner;
        let (domain, body) = t.binder(body, false)?;
        need(t.constant(domain, self.names[other]))?;
        let Expr::App(minor_app, hypothesis) = *t.exprs.get(body)? else { return None };
        need(t.app_of(minor_app, count-j, |x| t.variable(x,0)))?;
        // Other.rec motive0 motive1 minor0 ... minorN field. In the rule's
        // lambda context these arguments run from the oldest to newest binder.
        let mut head = hypothesis;
        for index in 0..count+3 {
            let Expr::App(f, a) = *t.exprs.get(head)? else { return None };
            need(t.variable(a, index))?;
            head = f;
        }
        let Expr::Const(name, levels) = t.exprs.get(head)? else { return None };
        need(*name == self.recursors[other] && levels.len() == 1
            && matches!(t.levels.get(levels[0]),Some(Level::Param(p)) if *p == self.universe))
    }
}

pub(super) fn check(t: &Tables, block: &Value) -> Option<()> {
    need(keys(block, &["types","ctors","recs"]))?;
    let types = arr(block,"types")?;
    let ctors = arr(block,"ctors")?;
    let recs = arr(block,"recs")?;
    need(types.len() == 2 && recs.len() == 2 && (2..=8).contains(&ctors.len()))?;
    let names = [num(&types[0],"name")?,num(&types[1],"name")?];
    // Export order is independent of family order, including for native exports.
    let recs = if t.name(num(&recs[0],"name")?, names[0], "rec") {
        [&recs[0], &recs[1]]
    } else {
        [&recs[1], &recs[0]]
    };
    let recursors = [num(recs[0],"name")?,num(recs[1],"name")?];
    let mut declared = HashSet::new();
    for n in names.into_iter().chain(recursors) {
        need(t.valid_name(n) && declared.insert(n))?;
    }
    let mut constructors = Vec::new();
    let mut cross = [false; 2];
    for (owner, ty) in types.iter().enumerate() {
        need(keys(ty,&["all","ctors","hasEta","hasLargeElim","hasProjections",
            "isImpredicative","isK","isRec","isUnsafe","levelParams","name",
            "numIndices","numNested","numParams","type"]))?;
        let members = numbers(ty,"ctors")?;
        let flags = Features::read(ty).ok()?;
        need(!members.is_empty() && (!flags.eta || flags.projections) && flags.large && !flags.imp && !flags.k
            && (!flags.projections || members.len() == 1))?;
        need(numbers(ty,"all")? == names && numbers(ty,"levelParams")?.is_empty()
            && !boolean(ty,"isUnsafe")? && num(ty,"numIndices")? == 0
            && num(ty,"numNested")? == 0 && num(ty,"numParams")? == 0
            && t.closed_level(t.sort_of(num(ty,"type")?)?)? == 1)?;
        for (index,name) in members.into_iter().enumerate() {
            let c = ctors.get(constructors.len())?;
            need(keys(c,&["cidx","induct","isUnsafe","levelParams","name","numFields","numParams","type"]))?;
            need(t.valid_name(name) && declared.insert(name)
                && matches!(t.names[name].as_ref(),Some((parent, NamePart::Str(_))) if *parent == names[owner])
                && num(c,"name")? == name && num(c,"induct")? == names[owner]
                && num(c,"cidx")? == index && !boolean(c,"isUnsafe")?
                && numbers(c,"levelParams")?.is_empty() && num(c,"numParams")? == 0)?;
            let sig = num(c,"type")?;
            let recursive = match num(c,"numFields")? {
                0 => { need(t.constant(sig,names[owner]))?; false }
                1 => {
                    let (domain, result) = t.binder(sig,true)?;
                    need(t.constant(domain,names[1-owner]) && t.constant(result,names[owner]))?;
                    cross[owner] = true;
                    true
                }
                _ => return None,
            };
            constructors.push(Constructor {name,owner,recursive});
        }
    }
    need(constructors.len() == ctors.len() && cross[0] == cross[1])?;
    // The actual kernel checks eta permission against recursion of
    // the block. This standalone certificate installs no reduction
    // authority: all recursors and constructor scopes still checked.
    if cross.iter().any(|r| *r) {
        need(types.iter().all(|ty| boolean(ty,"hasEta")==Some(false)))?;
    }
    let params = numbers(recs[0],"levelParams")?;
    need(params.len() == 1 && t.name(params[0],0,"u"))?;
    let b = Block {tables:t,names,recursors,constructors,universe:params[0]};
    for (owner,rec) in recs.iter().enumerate() {
        need(boolean(&types[owner],"isRec")? == cross[owner])?;
        need(keys(rec,&["all","isUnsafe","k","levelParams","name","numIndices",
            "numMinors","numMotives","numParams","rules","type"]))?;
        need(numbers(rec,"all")? == names && !boolean(rec,"isUnsafe")? && !boolean(rec,"k")?
            && numbers(rec,"levelParams")? == params && t.name(recursors[owner],names[owner],"rec")
            && num(rec,"numMotives")? == 2 && num(rec,"numMinors")? == ctors.len()
            && num(rec,"numIndices")? == 0 && num(rec,"numParams")? == 0)?;
        let major = b.prefix(num(rec,"type")?,true)?;
        let (domain,result) = t.binder(major,true)?;
        need(t.constant(domain,names[owner]) && t.app_of(result,ctors.len()+2-owner,|x| t.variable(x,0)))?;
        let mut rules = arr(rec,"rules")?.iter();
        for (j,_) in b.constructors.iter().enumerate().filter(|(_,c)| c.owner == owner) {
            b.rule(j,rules.next()?)?;
        }
        need(rules.next().is_none())?;
    }
    Some(())
}
