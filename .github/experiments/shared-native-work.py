#!/usr/bin/env python3
"""Account for the actual work of nested native judgments under one owner.

Exhaustion supplies no mathematical contradiction and no proof. This is
scoped to the exact native receiver profile and leaves all source rules
and their independent premise checks unchanged.
"""
import sys
from pathlib import Path
allowance=int(sys.argv[1])
assert allowance in (500_000,4_000_000)
def patch(path,old,new):
    p=Path(path);s=p.read_text();assert s.count(old)==1,(path,old,s.count(old));p.write_text(s.replace(old,new))
patch("src/renovation.rs",
    "    static RECEIVER_PROFILE:std::cell::Cell<bool>=const{std::cell::Cell::new(false)};",
    """    static RECEIVER_PROFILE:std::cell::Cell<bool>=const{std::cell::Cell::new(false)};
    static NATIVE_WORK:std::cell::Cell<Option<usize>>=const{std::cell::Cell::new(None)};""")
patch("src/renovation.rs",
    "pub(crate) fn native_literal_expansion_allowed",
    """// One exact native export owns this work allowance. A child, a failed
// speculative conversion, or a fresh TypeChecker cannot restore spent work.
pub(crate) fn native_work(cost:usize)->bool{
    NATIVE_WORK.with(|w|match w.get(){
        None=>true,
        Some(left)=>match left.checked_sub(cost){
            Some(next) if next>0=>{w.set(Some(next));true},
            _=>{w.set(Some(0));false}
        }
    })
}
pub(crate) fn native_literal_expansion_allowed""")
patch("src/renovation.rs",
    "    check_inner(reader,true,Some(meta))",
    """    struct RestoreWork(Option<usize>);
    impl Drop for RestoreWork{fn drop(&mut self){NATIVE_WORK.with(|w|w.set(self.0));}}
    let initial=__ALLOWANCE__;
    let _work=RestoreWork(NATIVE_WORK.with(|w|w.replace(if exact{Some(initial)}else{None})));
    let result=check_inner(reader,true,Some(meta));
    let left=NATIVE_WORK.with(|w|w.get());
    #[cfg(feature="diagnostics")]
    if let Some(left)=left{
        eprintln!("NUCLEUS_NATIVE_WORK spent={} exhausted={}",initial-left,left==0);
    }
    // An exhausted semantic search is not an invalid export. Prevent any
    // downstream incomplete-judgment interpretation from becoming decisive.
    if left==Some(0) && result.is_ok(){Ok(Outcome::Unknown)}else{result}""".replace("__ALLOWANCE__",str(allowance)))
patch("src/convert.rs",
    "    while let Some((left, right, depth, local_context)) = work.pop() {\n        let context",
    """    while let Some((left, right, depth, local_context)) = work.pop() {
        if !crate::renovation::native_work(1){return Judgment::unknown("native-export-work-exhausted");}
        let context""")
patch("src/convert.rs",
    "    let mut current_budget = budget;\n    loop {\n        match (&current_left, &current_right)",
    """    let mut current_budget = budget;
    loop {
        if !crate::renovation::native_work(1){return Judgment::unknown("native-export-work-exhausted");}
        match (&current_left, &current_right)""")
patch("src/typecheck.rs",
    "fn take_step(remaining: &mut usize) -> bool {\n    if *remaining == 0 {",
    """fn take_step(remaining: &mut usize) -> bool {
    if *remaining == 0 || !crate::renovation::native_work(1) {""")
patch("src/typecheck.rs",
    "        // Closed spines are checked under empty Γ, so their elimination",
    """        if !crate::renovation::native_work(1){return Judgment::unknown("native-export-work-exhausted");}
        // Closed spines are checked under empty Γ, so their elimination""")
patch("src/machine.rs",
    "        if self.exposure_fuel.get().is_some() && self.exposure_depth.get() >= 64 { return Judgment::unknown(\"constructor-demand-depth-exhausted\"); }",
    """        if !crate::renovation::native_work(1){return Judgment::unknown("native-export-work-exhausted");}
        if self.exposure_fuel.get().is_some() && self.exposure_depth.get() >= 64 { return Judgment::unknown("constructor-demand-depth-exhausted"); }""")
patch("src/machine.rs",
    "        loop {\n            if budget == 0 || self.exposure_fuel.get() == Some(0) {",
    """        loop {
            if !crate::renovation::native_work(1){return Judgment::unknown("native-export-work-exhausted");}
            if budget == 0 || self.exposure_fuel.get() == Some(0) {""")
patch("src/machine.rs",
    "    fn reserve_replay_work(&self,cost:usize)->bool {\n        let Some(remaining)",
    """    fn reserve_replay_work(&self,cost:usize)->bool {
        if !crate::renovation::native_work(cost){return false;}
        let Some(remaining)""")
patch("src/machine.rs",
    "        let spend = || {\n            let Some(fuel)=self.exposure_fuel.get() else { return false; };",
    """        let spend = || {
            if !crate::renovation::native_work(1){return false;}
            let Some(fuel)=self.exposure_fuel.get() else { return false; };""")
