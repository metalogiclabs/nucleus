#!/usr/bin/env python3
"""Refine only established UNKNOWN outcomes, with exact bytes and bounded work."""
from pathlib import Path
def patch(path,old,new):
    p=Path(path);s=p.read_text();assert s.count(old)==1,(path,old,s.count(old));p.write_text(s.replace(old,new))
patch("src/renovation.rs",
    "    static NATIVE_WORK:std::cell::Cell<Option<usize>>=const{std::cell::Cell::new(None)};",
    """    static NATIVE_WORK:std::cell::Cell<Option<usize>>=const{std::cell::Cell::new(None)};
    static NATIVE_IDENTITY_REFINEMENT:std::cell::Cell<bool>=const{std::cell::Cell::new(false)};""")
patch("src/renovation.rs","pub(crate) fn native_work(cost:usize)->bool{",
    """pub(crate) fn native_identity_refinement()->bool{
    NATIVE_IDENTITY_REFINEMENT.with(|p|p.get())
}
pub(crate) fn native_work(cost:usize)->bool{""")
patch("src/renovation/nullary/parametric.rs",
    "if is_def&&crate::renovation::receiver_profile(){",
    "if is_def&&crate::renovation::native_identity_refinement(){")
patch("src/renovation.rs",
    """    let initial=500000;
    let _work=RestoreWork(NATIVE_WORK.with(|w|w.replace(if exact{Some(initial)}else{None})));
    let result=check_inner(reader,true,Some(meta));
    let left=NATIVE_WORK.with(|w|w.get());
    #[cfg(feature="diagnostics")]
    if let Some(left)=left{
        eprintln!("NUCLEUS_NATIVE_WORK spent={} exhausted={}",initial-left,left==0);
    }
    // An exhausted semantic search is not an invalid export. Prevent any
    // downstream incomplete-judgment interpretation from becoming decisive.
    if left==Some(0) && result.is_ok(){Ok(Outcome::Unknown)}else{result}""",
    """    let _work=RestoreWork(NATIVE_WORK.with(|w|w.replace(None)));
    struct RestoreIdentity(bool);
    impl Drop for RestoreIdentity{
        fn drop(&mut self){NATIVE_IDENTITY_REFINEMENT.with(|p|p.set(self.0));}
    }
    let _identity=RestoreIdentity(NATIVE_IDENTITY_REFINEMENT.with(|p|p.replace(false)));
    if !exact{return check_inner(reader,true,Some(meta));}
    // The external native launcher already bounds the whole input at
    // 10 MiB. Keep this independent direct-reader buffering bounded too.
    const TAIL_LIMIT:u64=10*1024*1024;
    let mut bytes=Vec::new();
    reader.take(TAIL_LIMIT+1).read_to_end(&mut bytes).map_err(|_|"input read error")?;
    if bytes.len() as u64>TAIL_LIMIT{return Ok(Outcome::Unknown);}
    // Preserve the established capability and its resource policy. Only
    // an unresolved outcome authorizes a fresh, independent typed check.
    let prior=check_inner(std::io::Cursor::new(&bytes),true,Some(meta.clone()));
    if !matches!(&prior,Ok(Outcome::Unknown)){return prior;}
    NATIVE_IDENTITY_REFINEMENT.with(|p|p.set(true));
    let initial=500000;
    NATIVE_WORK.with(|w|w.set(Some(initial)));
    let result=check_inner(std::io::Cursor::new(&bytes),true,Some(meta));
    let left=NATIVE_WORK.with(|w|w.get());
    #[cfg(feature="diagnostics")]
    if let Some(left)=left{
        eprintln!("NUCLEUS_NATIVE_REFINEMENT spent={} exhausted={}",initial-left,left==0);
    }
    // This additional rule supplies only independently checked admissions.
    // Resource exhaustion or unsuccessful refinement cannot refute a proof.
    // An actual input/operational error remains distinct from UNKNOWN.
    match result{
        Err(reason)=>Err(reason),
        Ok(Outcome::AcceptOrdinary) if left!=Some(0)=>Ok(Outcome::AcceptOrdinary),
        Ok(Outcome::AcceptReconstructed) if left!=Some(0)=>Ok(Outcome::AcceptReconstructed),
        Ok(_)=>Ok(Outcome::Unknown),
    }""")
