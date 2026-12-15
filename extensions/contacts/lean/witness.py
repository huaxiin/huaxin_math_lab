"""Prepare the 62 individual Lean proofs. Each is a direct application
of White.check_sound to a concrete positional list. Cover.lean proves
that these positions suffice. No names or values are inferred from a log.
"""
from pathlib import Path
import json,sys,os
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"mb-lean"))
from native import compile_module,setup
CASES="""win00 win03 win04 win06 win12 win14 win16 win17 win18 win22 win24 win25 win26 win27 win28 win30 win31 extra00 all00 extra01 joint03 extra03 all03 joint04 extra04 six040 six041 six042 six043 six044 help04 extra05 all05 extra06 all06 joint07 extra07 all07 joint08 extra08 six081 six083 six084 help08 extra09 joint10 extra10 all10 joint11 extra11 all11 extra12 all12 extra13 all13 extra14 all14 joint15 extra15 all15 help20 help24""".split()
def statement(k,g):
    return f"""module
public import White
meta import White

namespace Contacts.Proofs
@[expose] public def g_{k} : Game := {g}
private def data_{k} := (include_str "{k}.dat").toUTF8
public theorem wins_{k} : Safe g_{k} := by
  apply White.check_sound (d := data_{k})
  native_decide
#print axioms wins_{k}
end Contacts.Proofs
"""
def union(names):
    lines=['module', *('public import Case_'+n for n in names),'',
           'namespace Contacts.Proofs',
           '@[expose] public def roots : List Game := ['+', '.join('g_'+n for n in names)+']',
           'public theorem validated : ∀ g ∈ roots, Safe g := by',
           '  intro g hg','  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at hg',
           '  rcases hg with '+'|'.join('h' for _ in names)]
    for n in names:lines.append(f'  · exact h.symm ▸ wins_{n}')
    return '\n'.join(lines+['end Contacts.Proofs',''])
def verify(d,src,names,env,skip=False,combine=True):
    raw=json.loads((src/'positions.json').read_text())
    for k in names:
        module='Case_'+k
        if skip and (d/(module+'.olean')).exists():continue
        file=d/(k+'.dat')
        if not file.exists():
            try:os.link(src/file.name,file)
            except OSError:
                import shutil
                shutil.copyfile(src/file.name,file)
        (d/(module+'.lean')).write_text(statement(k,raw[k][1]),encoding='utf8')
        compile_module(d,env,module,dyn=True,folder=d)
    if combine:
        (d/'Receipts.lean').write_text(union(names),encoding='utf8')
        compile_module(d,env,'Receipts',folder=d,public=['Case_'+k for k in names])
if __name__=='__main__':
    src=Path(sys.argv[1]).resolve()
    d=src/'proof'
    verify(d,src,sys.argv[2:] or CASES,setup(d),skip=True,combine=len(sys.argv)==2)
