import itertools
from collections import Counter
HEAD=["XOOXXXXOOO","OXOXXXXXOO","OOXXXXXOXO","OOX....XXX","OOO....XXX","OOX....XXO","XXX....XOO","XXX....OXO","OXX....XOX","XOX....XXO"]
END=[["XOOOOOOXXX","OOOOOXOOXX","OOOOOXOOOO"],["XOOOOOOXXX","OOOOOXOXXO","OOOXOOOOOO"],["OOXOOOOXXX","OXOXOOOOOO","XOOOOXOOOO"],["OXXOOOOXOO","XXOOOXOOOO","OOOOOXOOOX"],["XXXOOOOOOX","OXOOOOOXOO","XOOOOOOXOO"],["OXXOOOOXOO","OXOOOOOOXO","XOOXOOOOOX"],["OOXOOOOXXO","OOOOXOOOXX","OOOXOOOOOX"]]
EXCEPTION={"4":["XXXOOOOXXO","XXOOOOXOOX","XOOOOXOOOO"],"5":["OXXOOOOXOX","XXOOOOOOXO","XOOOXOOXOO"],"6":["XOXOOOOXXO","OXOOOOOOXO","XOOOOOOXOX"]}
V=[0,0,1,2,3,2,1]
def level(n,r=3):
    return 'O'*(r-n)+'X'*n+'.'*(r+1)+'X'*(r-n)+'O'*n

def capRows(h):
    return HEAD[:h+3]+[level(V[y%7])for y in range(7,h)]+EXCEPTION.get(str(h),END[h%7])

def gridWins(w,h,k):
    for x in range(w):
     for y in range(h):
      for u,v in ((1,0),(1,1),(-1,1),(0,1)):
        if 0<=x+u*(k-1)<w and 0<=y+v*(k-1)<h:
            yield tuple((x+j*u,y+j*v)for j in range(k))

def realF(rows,r=3):
    area=Counter(''.join(rows))
    h=len(rows)-2*r
    if area['X']!=area['O']: raise ValueError(('counts',area))
    cells=[(x-r,y-r)for y,row in enumerate(rows)for x,c in enumerate(row)if c=='.']
    if cells!=[(x,y)for y in range(h)for x in range(r+1)]:raise ValueError('empty')
    f=[]
    for g in gridWins(3*r+1,len(rows),2*r+1):
      c=[rows[y][x]for x,y in g]
      if 'X' not in c and '.' not in c:raise ValueError(('white',g))
      if 'O' not in c:
        if '.' not in c:raise ValueError(('black',g))
        f.append(frozenset((x-r,y-r)for x,y in g if rows[y][x]=='.'))
    return f

def tileF(h,r=3,cap=False):
    f=[]
    for y in range(h):
        f.append(frozenset((x,y)for x in range(r+1)))
        if y+r<h:
            for slope in (-1,1):
                f.append(frozenset((x,y+(x if slope==1 else r-x))for x in range(r+1)))
        if y+2*r<h:
            for x in range(r+1):
                f.append(frozenset((x,y+j)for j in range(2*r+1)))
    if cap:
        f+=[frozenset((x,y)for y in range(4))for x in range(4)]
        for path in (((2,0),(1,1),(0,2)),((1,0),(2,1),(3,2)),((1,0),(0,1))):
            f.append(frozenset(path))
    return f

def verifyCap(h):
    f=realF(capRows(h))
    g=tileF(h,cap=True)
    if any(not any(t<=s for t in g)for s in f) or any(not any(t<=s for t in f) for s in g):
        raise ValueError('not equivalent')
    return len(f)-len(g),len(set(g)-set(f)),len(f)-len(set(f))

def validate(value, label):
    if not value:
        raise ValueError(label)


def phases(r):
    return tuple(min(i,2*r-i) for i in range(2*r+1))


def board(h, r, phase=None):
    """A balanced rectangular position for each odd length >= 7."""
    assert h>0 and r>=3
    wave = phases(r)
    if phase is None:
        phase=next(t for t in range(len(wave))
                   if 0<wave[(t-1)%len(wave)]<r and 0<wave[(t+h)%len(wave)]<r)
    def inner(t):
        return 0<wave[(phase+t)%len(wave)]<r
    validate(inner(-1) and inner(h), 'bad phase')
    # r(r+1)/2 black sites per cap, distributed over the r-1 non-adjacent rows.
    q,e=divmod(r*(r+1)//2,r-1)
    out=[]
    for y in range(-r,h+r):
        line=level(wave[(phase+y)%len(wave)],r)
        if y<0 or y>=h:
            d=-y if y<0 else y-h+1
            m=0 if d==1 else q+int(d-1<=e)
            line=line.replace('.'*(r+1),'X'*m+'O'*(r+1-m))
        out.append(line)
    return out


def accepts(a):
    r,k=(len(a)-1)//2,len(a)
    return all(any(all((a[(y+d*x)%k]>=-x if x<0 else r-a[(y+d*x)%k]>=x-r)
                       for x in range(-j,k-j) if x<0 or x>r) for j in range(r+1))
               for y in range(k) for d in (-1,0,1))


def classification():
    allowed=[]
    for q in itertools.product(range(4),repeat=7):
        if min(q)!=0 or max(q)!=3:continue
        test=all(abs(q[i]-q[i-1])<=1 for i in range(7))
        validate(test==accepts(q),('cut classification',q))
        if test:allowed.append(q)
    def canon(q):
        inv=tuple(3-x for x in q)
        return min(t[i:]+t[:i] for t in (q,q[::-1],inv,inv[::-1]) for i in range(7))
    hist=Counter(canon(q) for q in allowed)
    validate(len(allowed)==42 and len(hist)==2, 'rigid words')
    print('PASS periodic rows, 42 words and two classes',hist)


def check():
    classification()
    tests=0
    for r in range(3,11):
        for h in range(1,2*(2*r+1)+4):
            f=realF(board(h,r),r)
            g=tileF(h,r)
            validate(Counter(f)==Counter(g),('not one-to-one',r,h))
            tests+=1
    print('PASS',tests,'odd-board examples including every residue twice')
    for h in range(4,45):
        count,missing,repeated=verifyCap(h)
        validate(missing==0,('omitted target',h))
        validate(count-repeated==4*min(2,h-4),('unexpected extra goal',h))
        f=set(realF(capRows(h)))
        g=set(tileF(h,cap=True))
        extra={frozenset((x,y)for y in range(d)) for x in range(4) for d in (5,6) if d<=h}
        validate(f==g|extra,('strict supersets',h))
    print('PASS C_h from h=4 to h=44: all original sets; extra sets are vertical 5 and 6.')
if __name__=='__main__':check()

