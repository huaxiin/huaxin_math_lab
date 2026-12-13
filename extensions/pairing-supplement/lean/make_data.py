"""Pack both independently checked strategy tables for the Lean checker."""
from pathlib import Path
from collections import Counter
root=Path(__file__).resolve().parent
def digits(v,n):
    assert 0<=v<90**n
    return bytes(33+v//(90**i)%90 for i in range(n))
def table(name):
    d={}
    for s in (root.parent/'periodic'/name).read_text().splitlines():
        b,w,*r=map(int,s.split())
        assert (b,w) not in d
        d[b,w]=r
    return d
def upper():
    d=table('white5.txt')
    first=[(1,8),(2,4)]
    keys=first+sorted(set(d)-set(first))
    ix={k:i+1 for i,k in enumerate(keys)}
    out=bytearray()
    for b,w in keys:
        moves=iter(d[b,w])
        for i in range(28):
            a=0
            if (b|w)>>i&1==0:
                j=next(moves)
                a=ix.get((b|1<<i,w|1<<j),0)*28+j
            out.extend(digits(a,3))
        assert next(moves,None) is None
    (root/'upper.dat').write_bytes(out)
def lower():
    d=table('black4.txt')
    keys=sorted(d)
    ix={k:i+1 for i,k in enumerate(keys)}
    assert keys[0]==(0,0)
    out=bytearray()
    for b,w in keys:
        i,=d[b,w]
        out.extend(digits(i,1))
        for j in range(28):
            out.extend(digits(ix.get((b|1<<i,w|1<<j),0),2))
    (root/'lower.dat').write_bytes(out)
if __name__=='__main__':
    upper()
    lower()
