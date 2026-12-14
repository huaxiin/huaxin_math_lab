"""Independent geometry enumeration with arbitrary periodic vertical offsets.
Each answer is the first prefix containing one of the protected targets.
"""
from collections import defaultdict, Counter
from itertools import product
from plane import D, board, check

def prefixes(h, A, B, offsets, cutoff=50):
    G=board(h,A,B)
    period=4*len(offsets)
    out={}
    for x,y,d in product(range(period),range(h),range(4)):
        dx,dy=D[d]
        bits=defaultdict(int)
        for j in range(cutoff):
            a=x+j*dx
            b=y+j*dy
            i,u=divmod(a,4)
            offset=offsets[i%len(offsets)]
            k,v=divmod(b-offset,h)
            check(4*i+u==a and k*h+v+offset==b,'coordinate reconstruction')
            bits[i,k]|=1<<(4*v+u)
            if any(e&bits[i,k]==e for e in G):
                out[x,y,d]=j+1
                break
        else:
            out[x,y,d]=float('inf')  # only reports failure to meet cutoff
    return out

def report(h,A,B,offsets,loss,thresholds,verbose=True):
    first=prefixes(h,A,B,offsets)
    missing=tuple((x,y,d,n)for (x,y,d),n in first.items()if n>7)
    bydir=tuple(sum(u==d for x,y,u,n in missing)for d in range(4))
    worst=tuple(max(n for (x,y,u),n in first.items()if u==d)for d in range(4))
    print('PERIOD',h,A,B,offsets,'protected',len(first)-len(missing),'of',len(first))
    print('Missing by direction',bydir,'Guaranteed lengths',worst)
    if verbose:
        for i,key in enumerate(('H','V','D+','D-')):
            print(key,[(x,y,n) for x,y,d,n in missing if d==i])
    check(bydir==loss and thresholds==worst,'unexpected geometry')
    return missing

def nine():
    report(9,'4444','4554',(0,4),(0,4,6,6),(7,8,13,13))
    report(9,'4444','4554',(0,),(0,2,4,4),(7,8,11,11),False)
    # With constant shift 4, the following line is a succession of two-cell fragments.
    G=board(9,'4444','4554')
    pieces=[(1<<28)|(1<<33), (1<<2)|(1<<7)]
    for f in pieces:check(not any(e&f==e for e in G),'both fragments uncovered')
    print('Constant shift 4: entire diagonal y = x + 7 unprotected')

def ten():
    report(10,'4444','4455',(0,5),(0,4,4,4),(7,8,9,9))
    report(10,'4444','4555',(0,5),(0,6,4,4),(7,8,9,9))
    report(10,'4554','4554',(0,5),(0,8,4,4),(7,9,9,9))

if __name__=='__main__':
    nine()
    ten()
