"""Direct necessary constraints for an exact balanced frame of shape (c,h,t,b).

A positive variable means a black stone. Extra variables are existential,
so a refutation of these constraints suffices. Python standard library only.
"""
from geometry import irreducible, targets, sevens, require


class CNF:
    def __init__(self):
        self.n=0
        self.rows=[]

    def var(self):
        self.n+=1
        return self.n

    def put(self,*args):
        clause=tuple(dict.fromkeys(args))
        if not any(-a in clause for a in clause):
            self.rows.append(clause)

    def at_most(self,items,budget):
        # prev[j-1] is forced true if >=j of the preceding items are true.
        if budget<0:
            self.put()
            return
        prev=[]
        for i,x in enumerate(items):
            curr=[self.var() for _ in range(min(i+1,budget))]
            if curr:
                self.put(-x,curr[0])
            else:
                self.put(-x)
            for j,t in enumerate(prev):
                self.put(-t,curr[j])
                if j+1<budget:
                    self.put(-x,-t,curr[j+1])
                else:
                    self.put(-x,-t)
            prev=curr


def constraints(c,h,top,bottom,*,prefix_budget=None,paid_rows=None):
    """A finite board, or a prefix ending in h free rows.

    In prefix mode the other end is unspecified. Drop every requirement
    for a slant whose continuation could extend beyond the cutoff.
    Only windows actually present in the prefix are constrained.
    """
    s=top+bottom
    q=CNF()
    inside={(x+3,y+top):(x,y) for x in range(4) for y in range(h)}
    marks={(x,y):q.var() for y in range(h+s) for x in range(10) if (x,y)not in inside}
    wanted=irreducible(targets(c,h))
    support={e:[] for e in sorted(wanted,key=lambda t:sorted(t))}
    for line in sevens(h+s):
        f=frozenset(inside[a] for a in line if a in inside)
        outer=[marks[a] for a in line if a not in inside]
        # Forbid a seven without a white stone unless its projection
        # includes a required edge. This also prevents pre-existing Black sevens.
        if not any(t<=f for t in wanted):
            q.put(*(-x for x in outer))
        if not f:
            q.put(*outer)  # an all-white filled seven is illegal
        if f in support:
            y=q.var()
            support[f].append(y)
            for x in outer:
                q.put(-y,x)
    for goal,opts in support.items():
        if prefix_budget is not None:
            ys={y for x,y in goal}
            if len(ys)>1 and len({x for x,y in goal})>1 and max(ys)+3>=h:
                continue
        q.put(*opts)
    # Paired flank columns are a distance seven apart. At least one point
    # in each pair must be black for that horizontal four to extend.
    payment=[]
    for y in range(top,top+h):
        for x in range(3):
            a,b=marks[x,y],marks[x+7,y]
            q.put(a,b)
            p=q.var()
            q.put(-a,-b,p)
            if paid_rows is None or y<top+paid_rows:
                payment.append(p)
    budget=5*s if prefix_budget is None else prefix_budget
    for y in list(range(top))+list(range(top+h,top+h+bottom)):
        before=y<top
        end=c[0] if before else c[1]
        depth=top-y if before else 1+y-top-h
        for x in range(10):
            v=marks[x,y]
            if end!='0' and depth<=3 and 3<=x<=6:
                # Vertical four: three predecessors, all black.
                q.put(v)
                budget-=1
            else:
                payment.append(v)
    require(len(marks)==6*h+10*s,'site count')
    q.at_most(payment,budget)
    return q,marks


def instance(c,h,top,bottom):
    return constraints(c,h,top,bottom)[0]

