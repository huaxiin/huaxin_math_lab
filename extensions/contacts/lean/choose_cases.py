"""Shrink proof generation by selecting sufficient representative residual games.
Coverage is a Lean theorem, so these choices need not be trusted.
"""
from extract import goals, ROOT
def flip(m):
    return sum(1<<(j^28 if j<32 else j) for j in range(m.bit_length()) if m>>j&1)

def choose():
    g={k:tuple(v[1])for k,v in goals().items() if v[0]}
    def harder(x,y):
        return all(any((u&t)==u for u in x) for t in y)
    def sufficient(x,y):
        return harder(x,y) or harder(tuple(flip(v) for v in x),y)
    selected=[]
    data={i:set(j for j,t in g.items() if sufficient(r,t)) for i,r in g.items()}
    for i,r in g.items():
        if any(i in data[j] and (len(data[j])>len(data[i]) or (j<i and len(data[j])==len(data[i]))) for j in g):
            continue
        selected.append(i)
    assert set.union(*(data[k] for k in selected))==set(g)
    return selected

if __name__=='__main__':
    print(*choose())
