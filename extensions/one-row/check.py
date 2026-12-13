"""Independent audit of the one-row classification. Python >= 3.10, stdlib only."""
from collections import Counter
from functools import lru_cache
from itertools import permutations
from pathlib import Path
import gzip,hashlib,os,shutil,subprocess,sys,tempfile

root=Path(__file__).resolve().parent
def require(value,message='failed condition'):
    if not value: raise ValueError(message)

def tile(n):
    # Use coordinate pairs throughout the geometry check.
    for t in range(n): yield [(x,t) for x in range(4)]
    for sign in (+1,-1):
        for t in range(n-3):
            yield [(x,t+(x if sign>0 else 3-x)) for x in range(4)]
    for x in range(4):
        for t in range(n-6): yield [(x,t+i) for i in range(7)]

def mask(points): return sum(1<<k for k in set(points))
def tile_masks(n): return [mask(1+x+4*t for x,t in g)for g in tile(n)]
def extras(flip=False):
    a=[[None,1,5],[None,2,7],[1,4],[2,5,8],[1,6,11]]
    a.extend([[x+4*t for t in range(k)] for x,k in [(0,3),(2,5),(3,4)]])
    return [mask(0 if u is None else 1+(u^3 if flip else u) for u in g)for g in a]
def easier(left,right):
    return all(any(z&g==z for z in right)for g in left)
def geometry(m,n):
    def cell(x,y):
        if y<m: return (0,1+x+4*(m-1-y))
        if y>m: return (1,1+(3-x)+4*(y-m-1))
        if x==1:return (0,0)
        if x==2:return (1,0)
        return (2,x)
    pieces=[tile_masks(t)+extras()for t in (m,n)]+[[9]]
    spots=[cell(x,y)for x in range(4)for y in range(m+1+n)]
    require(len(set(spots))==len(spots),'duplicate cell in gluing')
    cross=Counter()
    for g in tile(m+1+n):
        parts=[0,0,0]
        for x,y in g:
            layer,i=cell(x,y)
            parts[layer]|=1<<i
        require(any(easier([p],f)for p,f in zip(parts,pieces)),('unprotected',g))
        if any(y==m for x,y in g):
            k='H' if all(y==m for x,y in g) else 'V' if len(g)==7 else 'D'
            cross[k]+=1
    require(cross=={'D':8,'V':28,'H':1},'wrong window')
    return cross

def crossing():
    for g in tile(13):
        x=[x for x,y in g if y==6]
        if len(x)!=1:continue
        lo=mask(1+a+4*(5-y) for a,y in g if y<6)
        hi=mask(1+a+4*(y-7) for a,y in g if y>6)
        yield lo,x[0],hi

GRIPS=list(permutations(range(4),2))+[(4,4)]
def options(mode,line):
    l,x,r=line
    i,j=mode
    if i==x:l|=1
    if j==x:r|=1
    if l.bit_count()>=2:yield [l],[]
    if r.bit_count()>=2:yield [],[r]
    if mode==(4,4) and l and r:yield [l|1],[r|1]

@lru_cache(None)
def breaker(board,white=False):
    # board consists of the masks of the surviving unclaimed parts.
    if not board:return True
    if 0 in board:return False
    pool=0
    for t in board:pool|=t
    for i in range(6):
        b=1<<i
        if not pool&b:continue
        if white:rest={e for e in board if not b&e}
        else:rest={e&~b for e in board}
        val=breaker(tuple(sorted(rest)),not white)
        if val==white:return white
    return not white

def center():
    flags=[(x,k)for x in range(4)for k in (16,32,48)]
    best=set()
    for i,j in GRIPS:
        best.add(mask(t for t,(x,k) in enumerate(flags)
                 if (k&16 and x==i)or(k&32 and x==j)or(i==4 and k==48)))
    require(len(best)==13)
    good=[]
    for subset in range(4096):
        game=[15]+[k|(1<<x)for t,(x,k)in enumerate(flags)if subset>>t&1]
        val=breaker(tuple(sorted(game)))
        require(val==any(subset&u==subset for u in best),'middle mismatch')
        if val:good.append(subset)
    require({u for u in good if not any(u!=v and u&v==u for v in good)}==best)
    print('PASS center: 4096 subsets,',len(good),'defensible,',len(best),'maximal')

def proof_attack(goals,word,counts):
    # The returned set is a support. White can prevent this continuation
    # only by occupying a member of the support before it starts.
    src=iter(word)
    def visit(black,depth):
        v=next(src,-1)
        require(0<=v and depth<64,'invalid attack length')
        k,b=divmod(v,128)
        counts['depth']=max(counts['depth'],depth)
        if not k:
            require(b<len(goals),'invalid tip index')
            empty=goals[b]&~black
            require(empty.bit_count()<=1,'early tip')
            counts['tips']+=1
            return empty
        require(1<k<=64 and b<25 and (1<<b)&black==0,'invalid move')
        counts['moves']+=1
        common=-1
        support=1<<b
        for _ in range(k):
            c=visit(black|1<<b,depth+1)
            common&=c
            support|=c
        require(common==0,'unanswered white move')
        return support
    visit(0,0)
    require(next(src,None)is None,'trailing attack data')

def read(name):
    for row in (root/name).read_text(encoding='ascii').splitlines():
        code=list(map(int,row.split()))
        require(code and min(code)>=0,'invalid row')
        yield code
def audit(data,samples):
    window=list(crossing())
    require(len(window)==len(set(window))==36,'crossing targets')
    short,other=extras(),extras(True)
    core=tile_masks(5)
    roots=set()
    prev=[]
    tally=Counter()
    refs=set()
    for row in data:
        i,j,p,*rest=row
        mode=(i,j)
        require(mode in GRIPS and p<len(rest))
        left=rest[:p]
        q=rest[p]
        right=rest[p+1:p+1+q]
        typ,*args=rest[p+1+q:]
        require(all(0<e<1<<25 for e in left+right),'invalid mask')
        if typ in (0,1):
            require(not args)
            a,b=(short,other) if typ==0 else (other,short)
            require(easier(a,left)and easier(b,right),'invalid terminal obligation')
            tally['J']+=1
        elif typ in (2,3):
            require(len(args)==1 and args[0]<len(samples))
            refs.add(args[0])
            require(easier(samples[args[0]],core+(left if typ==2 else right)),'invalid attack use')
            tally['attack']+=1
        else:
            require(typ-4<len(window)and all(j<len(prev) for j in args),'bad branch')
            children=[prev[-1-j] for j in args]
            for a,b in options(mode,window[typ-4]):
                require(any(t==mode and easier(u,left+a)and easier(v,right+b)for t,u,v in children),
                        'missing option')
            tally['split']+=1
        prev.append((mode,left,right))
        if not left and not right:roots.add(mode)
    require(roots==set(GRIPS),'missing root')
    return tally,len(refs)

def sharp(samples):
    # A four-row obstruction to inferring the end obligations.
    # The 2734 reply rows are stored in topological order.
    X=[546,584,4228,34952,69904,3,265,1093]
    def turn(g):return (g&1)|mask(1+(i^3)for i in range(24)if g>>(i+1)&1)
    Y=[turn(g)for g in X]
    pairs=[9,18,36]
    def served(a,x,b):
        u=1<<x
        return (easier([a],X)or easier([b],Y)or
                easier([a|1],X)and easier([u|16],pairs)or
                easier([b|1],Y)and easier([u|32],pairs)or
                easier([a|1],X)and easier([b|1],Y)and easier([u|48],pairs))
    require(all(served(*k)for k in crossing())and easier([15],pairs))
    require(not easier(extras(),X)and not easier(extras(True),X))
    require(not easier(extras(),Y)and not easier(extras(True),Y))
    book=[]
    actions=0
    for n,*row in read('row4.dat'):
        g=row[:n]
        z,*entries=row[n:]
        require(0<n and z==0 and len(entries)==17 and all(0<v<1<<17 for v in g))
        for b,e in enumerate(entries):
            if not any(t>>b&1 for t in g):continue
            offset,w=divmod(e,256)
            require(0<=w<17 and b!=w and offset<=len(book),'bad reply')
            old=[]if offset==len(book)else book[-1-offset]
            require([t&~(1<<b)for t in g if not t>>w&1]==old,'bad residual')
            actions+=1
        book.append(g)
    require(len(book)==2734 and book[-1]==sorted(X+tile_masks(4)))
    require(sorted(turn(g)for g in book[-1])==sorted(Y+tile_masks(4)))
    print('PASS four-row counterexample:',len(book),'nodes,',actions,'replies')
    for k,b in [(3,264),(19,17)]:
        require(easier(samples[k],tile_masks(4)+extras()+[b]),'missing rigid pair witness')
    require({(264,1,2),(16,2,36),(36,2,16),(2,1,264)}<=set(crossing()))
    print('PASS four diagonal tests forcing the two middle pair orientations')

def tests():
    center()
    print('PASS direct coverage including asymmetric heights:',dict(geometry(6,6)))
    for m,n in [(6,7),(11,6),(10,10),(14,14),(17,13)]:geometry(m,n)
    samples=[]
    counts=Counter()
    levels=Counter()
    for size,*rest in read('attacks.dat'):
        g=rest[:size]
        require(0<size<128 and all(0<x<1<<25 for x in g))
        proof_attack(g,rest[size:],counts)
        levels[(max(g).bit_length()+2)//4]+=1
        samples.append(g)
    print('PASS',len(samples),'attack trees:',dict(counts),'maximum rows',dict(levels))
    sharp(samples)
    data=list(read('rowproof.dat'))
    tally,used=audit(data,samples)
    print('PASS',len(data),'proof nodes:',dict(tally),'distinct attacks used:',used)
    require(tally==dict(split=423,J=2,attack=254)and used==len(samples)==56)
    for f in (lambda:audit(data[:-1],samples),lambda:audit([*data[:-1],[*data[-1][:4],0]],samples),
              lambda:proof_attack([3,5],[256,0,0],Counter()),
              lambda:proof_attack([3,5],[256,0],Counter()),
              lambda:proof_attack([3,5],[0],Counter())):
        try:f()
        except ValueError:pass
        else:raise ValueError('invalid test accepted')
    print('PASS five invalid proofs rejected')
    require(list(read('j10.goals'))==[[48,*tile_masks(10),*extras()]],'mismatch with J_10')
    print('PASS J_10 input is exactly the 48 intended targets')

def trace(name,expected,run):
    goals=root/(name+'.goals')
    source=root/(name+'.gz')
    result=root/(name+'.out')
    code=(root/'Example.lean').read_text(encoding='utf8')
    if name=='j10':
        [row]=read(goals.name)
        require('def masks10 : List Nat := ['+','.join(map(str,row[1:]))+']'in code,
                'Lean and replay data disagree')
    with tempfile.TemporaryDirectory(prefix='row-check-')as tmp:
        z=Path(tmp)
        digest=hashlib.sha256()
        with gzip.open(source,'rb')as src,(z/'data').open('wb')as out:
            while chunk:=src.read(1<<20):
                digest.update(chunk)
                if run:out.write(chunk)
        require(digest.hexdigest()==expected,'altered stream')
        print('PASS',name,'SHA-256 of the uncompressed trace:',expected,flush=True)
        if not run:return
        path=z/('verify.exe'if os.name=='nt'else'verify')
        cc=os.environ.get('CXX','g++')
        subprocess.run([cc,'-std=c++17','-O3',str(root/'verify.cpp'),'-o',str(path)],check=True)
        with (z/'data').open('rb')as src:
            log=subprocess.check_output([path,goals.name],cwd=root,stdin=src,text=True)
        require(log.splitlines()==result.read_text(encoding='ascii').splitlines(),'unexpected transcript')
        require(log.splitlines()[-1].startswith('PASS '),'rejected proof')
        print(log.strip(),flush=True)

def manifest():
    sums=root/'SHA256SUMS'
    if not sums.exists():return
    for row in sums.read_text(encoding='ascii').splitlines():
        digest,name=row.split('  ')
        require(hashlib.sha256((root/name).read_bytes()).hexdigest()==digest,name+' changed')
    print('PASS distribution checksums')

if __name__=='__main__':
    manifest()
    tests()
    import literals
    literals.check()
    trace('j10','1636a9eee951016e2980cbe88d37218148fc59e6749bb547b81982d84dbce421','--replay' in sys.argv)
    if '--lean' in sys.argv:
        subprocess.run([sys.executable,'-B',root/'build.py'],check=True)
    if '--replay' not in sys.argv:print('J_10 tree not replayed in this run. Pass --replay to check it.')

