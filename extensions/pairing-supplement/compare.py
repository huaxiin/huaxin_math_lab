"""Algebraic consequences, independently evaluated from the two formulas."""
from pathlib import Path
from collections import Counter
import sys
if not __debug__:
    raise SystemExit("Do not disable assertions")
root=Path(__file__).resolve().parent
sys.path[:0]=[str(root/x) for x in ('open','periodic')]
from check_upper import earliest as e,gcd_mod
from check_words import periodic as c

def last(k):
    if k<0:return -1
    if k<50:
        return max(h for h in range(101) if e(h)<=k)
    return 5+19*k//10-int(k%40 in {0,19,20,29,30})
def layer(k):
    return list(range(last(k-1)+1,last(k)+1))

def check():
    assert all(0<=e(i+1)-e(i)<=1 for i in range(7,175))
    assert e(6)==0 and e(7)==2
    for k in range(91):
        b=last(k)
        assert e(b)<=k<e(b+1)
        if k>=50:assert b>=99 and last(k+40)==b+76
        if k>=51:
            assert len(layer(k))==2-int(k%40 in {0,11,19,29})
            assert layer(k+40)==[v+76 for v in layer(k)]
    assert last(49)==97 and last(89)==174
    assert layer(50)==[98,99,100] and layer(90)==[175,176]
    p=[len(layer(k))-(len(layer(k-40)) if k>=40 else 0) for k in range(91)]
    q=[1]+[0]*39+[-1]
    good=next(k for k in [2,3,5,7,11,13,17,19,23,29] if gcd_mod(p,q,k)==0)
    assert p[-1] and sum(p)==76
    print('Layer counts: degree 90 numerator, reduced denominator 1-y^40, prime',good)
    dif=[c(h)-e(h) for h in range(7,308)]
    assert set(dif)=={2,3,4}
    tail=Counter(c(h)-e(h) for h in range(232,308))
    assert tail=={2:16,3:59,4:1}
    assert all((c(h)-e(h)==4)==(h%76==24) for h in range(232,308))
    assert c(231)-e(231)!=c(307)-e(307)
    print('Closing the boundary costs exactly 2 to 4 rounds. Counts per tail period:',sorted(tail.items()))
    # Arithmetic sections from GitHub 218b922
    initial=[(0,6),None,(7,8),(9,11),(12,12),(13,13),(14,16),(17,18),(19,19),(20,21),(22,24),(25,25),(26,27),(28,29),(30,31),(32,33),(34,34),(35,37)]
    for k,bounds in enumerate(initial):
        assert layer(k)==([] if bounds is None else list(range(bounds[0],bounds[1]+1)))
    for h in (12,27,29,31,33,36,46,48,50,54,65,67,69,71,84,86,88,92):
        assert e(h)==(17 if h==36 else (10*h-60+18)//19)
        assert all(e(h+76*i)==e(h)+40*i for i in range(4))
    print('Matched all 18 initial layers and all 18 distinct published arithmetic sections tested.')
if __name__=='__main__':
    check()
    if '--table' in sys.argv:
        with (root/'values.csv').open('w',encoding='utf-8',newline='') as f:
            import csv
            w=csv.writer(f)
            w.writerow(['height','open_earliest','periodic_earliest','difference','open_forced_lower_from_e_and_sweep'])
            for h in range(7,1001):
                w.writerow([h,e(h),c(h),c(h)-e(h),max(e(h),h-10)])


