#!/usr/bin/env python3
"""Check all certified families even when there is no ordinary theorem.

Only earlier source signatures can assist reconstruction. Actual typing of
each ordinary definition precedes installation of any dependent certificate.
"""
from pathlib import Path
def patch(path,pairs):
    p=Path(path);s=p.read_text()
    for a,b in pairs:
        assert s.count(a)==1,(path,a,s.count(a))
        s=s.replace(a,b)
    p.write_text(s)
patch("src/parser.rs",[
    ('    if export.declarations.is_empty() || export.declarations.iter().enumerate().any(|(i,d)|',
     '    if (!allow_quot && export.declarations.is_empty()) || export.declarations.iter().enumerate().any(|(i,d)|')
])
patch("src/renovation/nullary/composite.rs",[
    ('        stages.push(Stage::Ordinary(count));',
     '''        // This is a source signature, not admitted authority. The
        // sequential stage must check the entire preceding declaration
        // before installing any later family certificate using it.
        let _=prior.remember_ordinary(&tables,item);
        stages.push(Stage::Ordinary(count));'''),
    ('    need(families>0&&count>quotient_count&&(quotient_count==0||quotient_count==4))?;',
     '    need(families>0&&(quotient_count==0||quotient_count==4))?;')
])
patch("src/renovation/nullary/parametric.rs",[
    ('impl PriorFamilies {\n    pub(super) fn certify',
     '''impl PriorFamilies {
    pub(super) fn remember_ordinary(&mut self,t:&Tables,item:&Value)->Option<()> {
        let n=num(item,"name")?;
        let ps=numbers(item,"levelParams")?;
        let ty=from_expr(t,num(item,"type")?,&mut Budget(100_000),0)?;
        need(term_scope(&ty,&ps)&&!self.0.contains_key(&n))?;
        self.0.insert(n,(ps,ty));
        Some(())
    }
    pub(super) fn certify''')
])
