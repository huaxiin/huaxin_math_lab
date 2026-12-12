"""Turn the two finite witnesses into closed Lean terms.
Nothing in the proof requires the correctness of this translator:
the checker verifies these terms, not the strings that produced them.
"""
from pathlib import Path
from collections import OrderedDict
import sys
root=Path(__file__).resolve().parent
def rows(name):
    for line in (root/name).read_text('ascii').splitlines():
        yield list(map(int,line.split()))
def nats(l):return '['+','.join(map(str,l))+']'
def family(xs):return nats('z'+str(x)for x in xs)
def block(txt):return '[\n    '+',\n    '.join(txt)+']'
def collect():
    ids=set()
    attacks=[]
    for n,*rest in rows('attacks.dat'):
        ids.update(rest[:n])
        attacks.append('⟨'+family(rest[:n])+','+nats(rest[n:])+'⟩')
    db=OrderedDict()
    for i,j,n,*rest in rows('rowproof.dat'):
        p=rest[:n]
        m=rest[n]
        q=rest[n+1:n+1+m]
        parts=rest[n+1+m:]
        ids.update(p+q)
        s=f'({i},{j})'
        db.setdefault(s,[]).append(f'(⟨{s},⟨{family(p)},{family(q)}⟩⟩,{nats(parts)})')
    defs=''.join(f'private def z{v} : List Nat := '+nats(i for i in range(v.bit_length())if v>>i&1)+'\n'for v in sorted(ids))
    limits=[0,10,21,31,40,45,46,49,50,56]
    groups=['group'+str(k)for k in range(len(limits)-1)]
    for group,a,b in zip(groups,limits,limits[1:]):
        defs+='\nprivate def '+group+' : List AttackRow := '+block(attacks[a:b])+'\n'
    defs+='\ndef attacks : List AttackRow := '+' ++ '.join(groups)+'\n'
    terms=''
    for k,(s,r)in enumerate(db.items()):
        terms+=f'private def db{k} : List (Claim × List Nat) := '+block(r)+'\n'
        terms+=f'private theorem check{k} : audit {s} [] db{k} = true := by decide +kernel\n\n'
    for group in groups:
        terms+=f'private theorem proof{group} : {group}.all (fun a => Attack.confirms a.sample a.code) = true := by decide +kernel\n'
    terms+='theorem table : verified = true := by\n'
    terms+='  simp only [verified,attacks,List.all_append,'+','.join('proof'+g for g in groups)+',Bool.and_self]\n'
    terms+='theorem roots (s : Grip) (h : s ∈ grips) : ∃ db, audit s [] db = true := by\n'
    terms+='  have v : s ∈ '+nats(db)+' := h\n'
    terms+='  simp only [List.mem_cons,List.not_mem_nil,or_false] at v\n'
    terms+='  rcases v with '+'|'.join(['rfl']*len(db))+'\n'
    terms+=''.join(f'  · exact ⟨db{k},check{k}⟩\n'for k in range(len(db)))
    return defs,terms
def check():
    a,b=collect()
    source=(root/'Steps.lean').read_text('utf8')
    if a not in source or b not in source:raise ValueError("proof data differ from Lean literals")
    print('PASS all Lean attack and split literals agree with the certificate tables')
if __name__=='__main__':check()
