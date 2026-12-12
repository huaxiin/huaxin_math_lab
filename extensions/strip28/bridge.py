"""Replay every white response on the four-row middle board.
Families are checked exactly as sets of cells. No solver is called.
"""
from collections import Counter
from functools import reduce
from operator import or_
from tiny import root,need,restrictions
from middle import base,S,goals,dual,reflect
from four import flip,opposite

def catalogue():
    classes={}
    for i,u in enumerate(S):
        orbit={u,flip(u),opposite(u),flip(opposite(u))}
        need(len(orbit)in (2,4)and orbit<=set(S),'not closed')
        classes[min(orbit)]=orbit
    need(len(classes)==18 and sum(map(len,classes.values()))==66,'18 types')
    need([S.index(x)for x in sorted(classes)]==[0,1,3,4,5,6,7,8,9,11,13,14,15,18,20,24,26,32],'catalogue')
    need(len({min(i,reflect[i])for i in range(66)})==35,'reflection classes')
    need(dual[41]==24 and S[24]==((4,3,3,4),0) and S[32]==((4,4,4,4),1),'special labels')
    return classes

def replay(rows):
    proof=[]
    count=Counter()
    for row in rows:
        values=list(map(int,row.split()))
        n=values[0]
        need(0<n<=16 and len(values)==n+18 and values[n+1]==0,'bad white record')
        G=tuple(values[1:n+1])
        choices=values[n+2:]
        need(all(0<e<65536 and e.bit_count()>=2 for e in G),'bad goal')
        active=reduce(or_,G)
        for b,z in enumerate(choices):
            if not active&(1<<b):
                need(not z,'extra choice')
                continue
            offset,w=divmod(z,256)
            need(0<=offset<=len(proof) and w<16 and w!=b and active&(1<<w),'bad move')
            H=tuple(g&~(1<<b)for g in G if not g&(1<<w))
            parent=proof[-1-offset] if offset<len(proof)else ()
            need(H==parent,'wrong child')
            count['replies']+=1
            count['terminal']+=int(not H)
        proof.append(G)
    actual=tuple(sorted(sum(1<<x for x in g)for g in restrictions(4,41,41)))
    need(proof and proof[-1]==actual,'wrong root')
    expected=base(4).union(*(goals(4,S[24],lo)for lo in (True,False)))
    need(expected==set(restrictions(4,41,41)),'geometry mismatch')
    need([int(k)%256 for k in rows[-1].split()[-16:]]==[5,6,5,6,9,9,10,10,5,5,6,6,6,10,9,5],'root moves')
    return count

def main():
    classes=catalogue()
    rows=(root/'fourWhite.dat').read_text('ascii').splitlines()
    need(len(rows)==3802,'row count')
    count=replay(rows)
    for damaged in [rows[:-1],['1 16896 0 0']+rows[1:],[rows[0].replace(' 14 ',' 9 ')]+rows[1:]]:
        try:replay(damaged)
        except ValueError:pass
        else:raise ValueError('accepted invalid defense')
    print('PASS',len(classes),'classes,',len(rows),'white records,',dict(count),'and three negative tests',flush=True)

if __name__=='__main__':main()

