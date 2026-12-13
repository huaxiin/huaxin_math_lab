"""The positions used for the observation radius. No third-party modules."""
def sevens(w,h):
    for dx,dy in ((1,0),(0,1),(1,1),(-1,1)):
        for y in range(h-6*dy):
            for x in range(max(0,-6*dx),min(w,w-6*dx)):
                yield tuple((x+i*dx,y+i*dy) for i in range(7))

PAT=(
    '.XXOOOXOOOXX',
    'OXXOOOXOOOXX',
    'OXXOOOXOOOXX',
    'OXX.XOOOX.XX',
    'XXOXXOOOXXOX',
    'XXXOOXOXOOXX',
    'XOXXOO.OOXXO',
)
def board(L,orient,h):
    rows=[s*L+s[0] for s in PAT]
    rows[0]='XO'[orient]+rows[0][1:-1]+'OX'[orient]
    for y in range(7,h):
        rows.append(''.join("XO"[(x+(y-6)//2)%2] for x in range(12*L+1)))
    if h%2==0:rows[-1]=rows[-1][:4]+'.'+rows[-1][5:]
    return rows

def check(L,orient,h):
    rows=board(L,orient,h)
    w=len(rows[0])
    data=''.join(rows)
    if data.count('X')!=data.count('O'):raise ValueError('Counts')
    expected=[]
    for i in range(2*L):
        if i==(0 if orient else 2*L-1):continue
        line=tuple((6*i+j,6-j if i%2 else j) for j in range(7))
        holes=tuple(line[j]for j in (0,3,6) if 0<line[j][0]<12*L)
        expected.append((line,holes))
    actual=[]
    for line in sevens(w,h):
        colors={rows[y][x] for x,y in line}
        if 'X' not in colors:raise ValueError(('Could make a white seven',line))
        if 'O' not in colors:
            line=tuple(sorted(line))
            actual.append((line,tuple((x,y)for x,y in line if rows[y][x]=='.')))
    if sorted(expected)!=sorted(actual):raise ValueError(('Unexpected unblocked goal',L,orient,h))
    # A crossing with at least four outside sites will be guarded in a
    # four-column game on the exterior. Test all other real crossings.
    for line in sevens(w+12,h):
        inside=[(x-6,y)for x,y in line if 0<=x-6<w]
        if 4<=len(inside)<=6 and not {'X','O'}<={rows[y][x] for x,y in inside}:
            raise ValueError(('Boundary',L,orient,h,line))
    pairs=[]
    for i in range(2*L):
        c=6*i+3
        j=6*(i+1-orient)
        if 0<j<12*L:
            pairs.append({(c,3),(j,min(j%12,12-j%12))})
    if any(not any(p<=set(holes)for p in pairs)for line,holes in actual):
        raise ValueError("Missing pair")
    if len(set().union(*pairs))!=2*len(pairs):raise ValueError("Overlap")
    return len(actual)

if __name__=='__main__':
    total=0
    for L in (1,2,3,4,5,8):
        for orient in range(2):
            for h in range(7,19):
                check(L,orient,h);total+=1
    print("Verified",total,"boards, both orientations, exact surviving windows, crossing windows and pairs.")
    print(*board(1,0,7),sep='\n')

