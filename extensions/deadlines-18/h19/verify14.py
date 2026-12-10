"""Check every claimed H19 opening and its central game using raw minimax."""
import json
from pathlib import Path
from small import HERE, raw_check


def ordinary(start,stop):
    families=set()
    for dy,dx,k in ((1,0,7),(0,1,4),(1,1,4),(-1,1,4)):
        for y in range(start,stop):
            for x in range(4):
                line=frozenset((x+t*dx,y+t*dy) for t in range(k))
                if all(0<=i<4 and start<=j<stop for i,j in line):
                    families.add(line)
    return families


def end(start,stop,lower,flip):
    family=ordinary(start,stop)
    shapes=[[(x,t) for t in range(4)] for x in range(4)]
    shapes += [[(1,0),(0,1)],[(1,0),(2,1),(3,2)],[(2,0),(1,1),(0,2)]]
    for shape in shapes:
        family.add(frozenset((3-x if flip else x,stop-1-t if lower else start+t) for x,t in shape))
    return family


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    records={int(k):v for k,v in json.loads((HERE/"central-first.json").read_text()).items()}
    assert set(records)=={4*y+x for y in range(6,13) for x in (0,3)}
    real=ordinary(0,19);assert len(real)==103
    for b,v in records.items():
        a,m,l,r,fb,fw=(v[t] for t in ("cut","m","left","right","black","white"))
        assert 4<=a<=9 and 4<=19-a-m<=9 and m==4 and b==4*a+fb and 0<=fw<16 and fw!=fb
        small={frozenset((i%4,a+i//4) for i in range(16) if (mask>>i)&1) for mask in v["family"]}
        assert len(small)==len(v["family"]) and all(len(e)>=2 for e in small)
        all_local=end(0,a,True,l)|end(a+m,19,False,r)|small
        assert all(any(s<=g for s in all_local) for g in real)
    count=raw_check(records)
    print(f"14 complete first moves. All {len(real)} full targets covered at every opening.")
    print(f"Independent raw minimax checked 14 central games, {count} nonterminal visits.")


if __name__=="__main__":
    main()
