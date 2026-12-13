"""Ordered first-hit tests of genuine strip strategies, no short-goal assumptions."""
from collections import defaultdict, Counter
from itertools import combinations
import check
import sys

D=[(1,0),(0,1),(1,1),(1,-1)]
def samples(h,left=0):
    if h==8:
        for x in [left+1,left+7]:
            for y in range(1,7):yield (x,y),0
        for x in range(left+1,left+13):yield (x,1),1
        for x in range(left+1,left+8):yield (x,1),2
        for x in range(left+1,left+8):yield (x,6),3
    elif h==7:
        for x in range(left,left+28,7):
            for y in range(7):yield (x,y),0
        for x in range(left,left+28):yield (x,0),1
        for x in range(left,left+22):yield (x,0),2
        for x in range(left,left+22):yield (x,6),3

def trial(o,d,h,k,skip,lead=None):
    a,b=D[d]
    def pt(i):return o[0]+i*a,o[1]+i*b
    box={pt(i) for i in (range(-1,7) if k==6 else range(7))}
    state={}
    history=[]
    order=[i for i in range(k) if i!=skip]
    if lead is not None:
        assert lead!=skip and lead in order
        order.remove(lead)
        order.insert(0,lead)
    for i in order:
        x=pt(i)
        assert x not in state
        w=check.reply(state,x,h)
        assert w not in state and w!=x
        state[x]='B'
        state[w]='W'
        history.append((x,w))
        if w in box:
            assert w in {pt(j) for j in range(-1 if k==6 else 0,7) if j!=i}
            assert len(history)<=k-1
            return i,tuple(history)
    raise AssertionError('Defense fails on a pure-line test')

def study(h,left=0,details=False):
    game=defaultdict(dict)
    k=6 if h==8 else 7
    frames=list(samples(h,left))
    assert len(frames)==(38 if h==8 else 100)
    for o,d in frames:
        skip=0
        for _ in range(2):
            j,q=trial(o,d,h,k,skip)
            assert j!=skip
            x=q[-1][0]
            assert d not in game[x]
            game[x][d]=(o,skip,q)
            skip=j
    assert sum(len(a) for a in game.values())==2*len(frames)
    bends={z:rows for z,rows in game.items() if len(rows)>=2}
    for x,rows in bends.items():
        assert len({r[-1][-1][-1] for r in rows.values()})==len(rows)
    number=72 if h==8 else 196
    assert len(game)<=number
    hist=[number-len(game)]+[sum(len(r)==j for r in game.values())for j in range(1,5)]
    assert sum(hist[2:])>=2
    print("PASS",h,"rows,",2*len(frames),"trials, origin",left,"bins",hist,"multi-directional sites",len(bends))
    if details:
        for x,rows in sorted(bends.items()):
            print(' ',x,' | '.join(f'{d}: {o} skip={i} {q}'for d,(o,i,q)in rows.items()))
        for y in range((6 if h==8 else 6), (0 if h==8 else -1), -1):
            print(' '.join(str(len(game.get((x,y),{}))) for x in range(left+int(h==8),left+(13 if h==8 else 28))))
    return hist,bends

def complete(h,left=0):
    k=6 if h==8 else 7
    sets=defaultdict(set)
    starts=defaultdict(set)
    for o,d in samples(h,left):
        hit=set()
        first=set()
        for skip in range(k):
            for lead in range(k):
                if skip==lead:continue
                i,q=trial(o,d,h,k,skip,lead)
                x=q[-1][0]
                hit.add(x)
                sets[x].add(d)
                if len(q)==1:
                    first.add(x)
                    starts[x].add(d)
        assert len(hit)>=2 and (len(hit)>2 or hit==first)
        assert 2*len(hit)+len(first)>=6
    assert all(len(m)==1 for m in starts.values())
    m=sum(len(v)>1 for v in sets.values())
    p=sum(len(v) for v in sets.values())
    q=sum(len(v) for v in starts.values())
    assert 2*p+q<=3*len(sets)+6*m
    print('PASS all leaders',h,'rows',len(list(samples(h,left)))*k*(k-1),
          'tests, origin',left,'incidences',p,'immediate',q,'multiple',m)
    return m

def guess_dir(x,y):
    a,b=y[0]-x[0],y[1]-x[1]
    assert a or b
    return 0 if not b else 1 if not a else 2 if a==b else 3 if a==-b else 0

def same_game(h,episodes=72,detail=False):
    # Actual turns all change the same board. Hypothetical opening
    # replies are queried without modifying it, once per fresh box.
    width=14 if h==8 else 28
    k=6 if h==8 else 7
    board={};lengths=Counter(); old_still_free=0; lines=[]
    for j in range(episodes):
        left=0 if not board else 1+max(x for x,_ in board)
        pointset=lambda o,d:[(o[0]+D[d][0]*t,o[1]+D[d][1]*t)for t in range(k)]
        forecast={(x,y):check.reply(board,(x,y),h) for x in range(left,left+width)for y in range(h)}
        legal=[]
        for o,d in samples(h,left):
            inside=pointset(o,d)
            agree=[x for x in inside if guess_dir(x,forecast[x])==d]
            if len(agree)>1:continue
            omitted=agree[0] if agree else inside[0]
            order=[x for x in inside if x!=omitted]
            assert len(order)==k-1 and all(guess_dir(x,forecast[x])!=d for x in order)
            full=set(inside)
            if h==8:full.update({(o[0]+t*D[d][0],o[1]+t*D[d][1])for t in [-1,6]})
            assert all(x in forecast and x not in board for x in full)
            legal.append((o,d,order,full))
        assert len(legal)>=2
        o,d,order,full=legal[j%len(legal)]
        played=[]
        for x in order:
            assert x not in board
            y=check.reply(board,x,h)
            assert y not in board and y!=x
            board[x]='B'
            played.append((x,y))
            if y in full:
                assert 2<=len(played)<=k-1
                assert forecast[x]!=y and guess_dir(x,y)==d
                assert max(abs(x[0]-y[0]),abs(x[1]-y[1]))<=6
                if forecast[x] not in board:old_still_free+=1
                if detail and j<3:print(j+1,'segment',o,D[d],'turns',played,'initial prediction',forecast[x])
                board[y]='W'
                lines.append((j,len(played),x,forecast[x],y))
                lengths[len(played)]+=1
                break
            board[y]='W'
        else:
            raise AssertionError('No hit in test.')
    assert len(lines)==episodes and 2*sum(q[1] for q in lines)==len(board)
    for x,y in list(board):
        if board[x,y]!='B':continue
        for i,j in D:
            assert not all(board.get((x+i*t,y+j*t))=='B' for t in range(7))
    print('PASS one play',h,'rows,',len(board)//2,'turns in',episodes,'blocks,',
          dict(sorted(lengths.items())),'initial prediction still free',old_still_free)
    if episodes==72:
        expected={8:{2:11,3:18,4:27,5:16},7:{2:11,3:5,4:14,5:38,6:4}}
        assert dict(lengths)==expected[h] and old_still_free==0
        if h==8:
            assert lines[0]==(0,4,(1,5),(0,5),(1,6))
    return lengths

def matches():
    # Two identical occupied sets. The colours are interchanged.
    z=(2,2);u=(4,4);v=(2,6)
    for x,y,needed in [((1,1),(2,1),u),((2,1),(1,1),v)]:
        assert check.reply({},x,8)==y
        assert check.reply({x:'B',y:'W'},z,8)==needed
    print('PASS both alternatives were vacant for the colour swap at (2,2).')
    assert check.reply({},(4,4),8)==(1,1)
    hist,G=study(8,0)
    assert hist==[15,38,19,0,0]
    u=G[4,4]
    assert u=={2:((1,1),1,(((1,1),(2,1)), ((3,3),(2,4)), ((4,4),(2,2)))),
               3:((2,6),4,(((2,6),(1,1)), ((3,5),(2,4)), ((4,4),(8,0))))}
    for o,skip,seq in u.values():
        played={cell for turn in seq[:-1] for cell in turn}
        assert not played.intersection({(2,2),(8,0),(4,4)})
    assert [study(8,a)[0][2]for a in range(1,6)]==[19]*5
    assert [study(7,a)[0][2]for a in range(5)]==[49,48,47,47,49]
    print('PASS both alternative replies were available in both positions.')
    for h in (8,7):
        for a in range(check.PERIOD[h]):complete(h,a)
        same_game(h)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    if '--details' in sys.argv:
        for h in (8,7):
            study(h,0,True)
            same_game(h,72,True)
    else:
        matches()


