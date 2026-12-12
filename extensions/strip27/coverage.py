"""Which first moves can be handled by the printed library alone?
Independent of strategy verification. The coefficients count missing first moves
for this one method, not forced wins by the attacker.
"""
import json
from pathlib import Path
ROOT=Path(__file__).resolve().parent
def coeff(U,k):
    return sum(1 for i in U if k-i in U)
def main():
    spec=json.loads((ROOT/'plans.json').read_text('utf-8'))
    plans=set()
    for entry in spec['T27']:
        h=entry['h']
        i=entry['line'][0][0]
        x=i%4
        plans.add((h,h-1-i//4,min(x,3-x)))
    if len(plans)!=28:raise ValueError('class count')
    for n in range(27,201):
        missed=0;literal=0
        for c in (0,1):
            covered={t for h,t,a in plans if a==c and 4<=n-h<=13}
            U=set(range(n))-covered
            count=coeff(U,n-1)
            missed+=2*count
        for i in range(4*n):
            capable=any(4<=n-h<=13 and i//4 in (t,n-1-t)and i%4 in (a,3-a)for h,t,a in plans)
            literal+=int(not capable)
        expected={27:0,28:104,29:112}.get(n,4*n)
        if not literal==missed==expected:
            raise ValueError(('coefficient mismatch',n,literal,missed,expected))
        if n<=30:print('Table 2 only, height',n,'uncovered first moves',missed,flush=True)
    if max(t[0]for t in plans)!=16:raise ValueError('wrong cutoff')
    print('PASS first-move coverage polynomial and direct comparison',flush=True)
if __name__=='__main__':main()

