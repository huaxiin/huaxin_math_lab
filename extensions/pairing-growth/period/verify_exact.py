"""Exclude the remaining lower candidates for the supplied exact deadlines."""
from functools import lru_cache
from itertools import product
from pathlib import Path
import json

def reject(h,t):
    n=h-3
    cap=2*t-h+6
    def gap(length):
        # A white-free run of L rows has max(0,L-6) internal live sevens.
        return max(0,(length-1)//6)
    def edge_loss(x,y):
        return int(not (0<=y-x<n)) + int(not (0<=y-3+x<n))
    @lru_cache(None)
    def least(x,c,start):
        if c==0:return gap(h-start)
        return min(gap(y-start)+edge_loss(x,y)+least(x,c-1,y+1) for y in range(start,h-c+1))
    @lru_cache(None)
    def profiles(x,c,budget):
        out=[]
        def choose(k,start,spent,mask):
            if spent+least(x,k,start)>budget:return
            if k==0:
                line=(1<<n)-1
                # Other columns must still pay their respective minima. Store
                # just the extra cost above this column's unavoidable amount.
                extra=spent+gap(h-start)-least(x,c,0)
                out.append((mask,(mask>>x)&line,(mask>>(3-x))&line,extra))
                return
            for y in range(start,h-k+1):
                choose(k-1,y+1,spent+gap(y-start)+edge_loss(x,y),mask|(1<<y))
        choose(c,0,0,0)
        return out
    def cover(rest,A,B,C,budget):
        if not rest:return True
        for a,b,c,cost in rest[0]:
            spent=cost+(a&A).bit_count()+(b&B).bit_count()+(c&C).bit_count()
            if spent<=budget and cover(rest[1:],a|A,b|B,c|C,budget-spent):return True
        return False
    for c0 in range(t+1):
        for c1 in range(t-c0+1):
            for c2 in range(t-c0-c1+1):
                counts=(c0,c1,c2,t-c0-c1-c2)
                minima=[least(x,c,0) for x,c in enumerate(counts)]
                surplus=cap-sum(minima)
                if surplus<0:continue
                cols=[profiles(x,c,b+surplus) for x,(c,b) in enumerate(zip(counts,minima))]
                if cover(sorted(cols,key=len),0,0,0,surplus):
                    raise AssertionError(f"surviving white profile for {h},{t}")
    print(f"h={h}: excludes {t} rounds")

if __name__=="__main__":
    root=Path(__file__).resolve().parent
    # Height 36 has its separate previous 17-round certificate.
    for h in (*range(17,36), *range(37,46)):
        record=min(len(json.loads(p.read_text())["white"]) for p in root.glob(f"height{h}-round*.json"))
        # Each selected vertical 7, horizontal 4 or diagonal 4 meets the others in at most one cell.
        lower=max((h-6+4*(h//7)+2)//3, (10*h-60+18)//19)
        if record==lower:continue
        if record!=lower+1:raise AssertionError((h,record,lower))
        reject(h,lower)
