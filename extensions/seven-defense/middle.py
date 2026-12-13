from functools import lru_cache

# Four-by-four board, encoded by 4*y+x.
def goal(*a):
    return sum(1<<x for x in a)

base=tuple([goal(*range(x,16,4)) for x in range(4)]+[
    goal(0,5,10,15),goal(3,6,9,12),
    goal(1,4),goal(2,5,8),goal(1,6,11),
    goal(13,8),goal(14,9,4),goal(13,10,7)])
assert set(base)=={18,292,2114,4369,4680,8448,8738,9344,16912,17476,33825,34952}

def bits(n):
    while n:
        yield n&-n
        n &= n-1

def simplify(es):
    out=[]
    for e in sorted(set(es),key=lambda a:(a.bit_count(),a)):
        if not any(s&e==s for s in out):
            out.append(e)
    return tuple(out)


@lru_cache(maxsize=450000)
def win(es):
    # Only terminal tests, forced mates, dominance by smaller goals,
    # and the elementary operation of pairing private vertices.
    if not es:
        return True
    active=twice=forced=0
    for e in es:
        if e.bit_count()<=1:
            return False
        if e.bit_count()==2:
            if forced&e:
                return False
            forced|=e
        twice|=active&e
        active|=e
    private=active^twice
    if private:
        rest=tuple(e for e in es if (e&private).bit_count()<2)
        if len(rest)<len(es):
            return win(rest)
    def value(b):
        return sum(60//(e.bit_count()-1) for e in es if e&b)
    order=sorted(bits(active),key=value,reverse=True)
    if not order:
        raise RuntimeError('empty active set')
    for b in order:
        if b&forced:
            ws=[next(e^b for e in es if e.bit_count()==2 and e&b)]
        else:
            ws=[w for w in order if w!=b]
        if not any(win(simplify((e&~b) for e in es if not e&w)) for w in ws):
            return False
    return True


def prepare(order,required,row=0):
    target=15<<(4*row)
    visited=set()
    terminal=0
    white_choices=[]
    def go(black,white,t):
        nonlocal terminal
        if (black,white,t) in visited:
            return
        visited.add((black,white,t))
        def internal(a,b):
            return win(simplify(e&~a for e in base if not e&b))
        assert internal(black,white)
        if t==len(order):
            assert (black&target)==required<<(4*row) and not white&target
            terminal+=1
            return
        b=1<<order[t]
        assert not b&(black|white)
        nb=black|b
        # Passing or responding outside the board loses even on the
        # twelve internal goals alone.
        assert not internal(nb,white)
        allowed=0
        for w in bits(65535^(nb|white)):
            if internal(nb,white|w):
                allowed+=1
                go(nb,white|w,t+1)
        white_choices.append(allowed)
    go(0,0,0)
    assert terminal
    print('PASS forcing preparation',order, 'states',len(visited),
          'distinct safe terminal positions',terminal)
    return terminal


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions')
    rows=[15<<(4*i) for i in range(4)]
    assert win(simplify(base))
    with_ports=tuple(e|(1<<(16+j)) for j,e in enumerate(rows))
    assert win(simplify(base+with_ports))
    print('PASS 12 internal goals plus 4 marked rows',win.cache_info(),flush=True)
    for i,e in enumerate(rows):
        assert not win(simplify(base+(e,)))
        # All proper triples, including the interior omissions.
        print('row',i,'strong fails, three-cell weak grades',end=' ',flush=True)
        vals=[]
        for u in bits(e):
            t=(e^u)|(1<<16)
            vals.append(2 if win(simplify(base+(t,))) else 1)
        print(vals,win.cache_info(),flush=True)
        assert vals[0]==vals[-1]==1
    prepare((1,0,2),7)
    prepare((1,6,13,2,3),14)
    prepare((4,8,5,6),7,1)
    prepare((8,4,9,10),7,2)
    prepare((13,12,14),7,3)
    # Five tiles, two actual intervals.  The center and the two
    # one-point extensions are in addition to the prepared triples.
    have={4*j+i for j in (0,1) for i in (1,2,3)}
    have|={4*j+i for j in (3,4) for i in (0,1,2)}
    have|=set(range(8,12))
    assert set(range(1,15))-have=={4}
    assert set(range(5,19))-have=={15}
    for start in range(8):
        assert any(start<=u and u+7<start+15 for u in (0,8))
    print('PASS: local hypotheses and integer geometry')

if __name__=='__main__':
    main()

