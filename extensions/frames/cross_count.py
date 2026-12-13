"""Optional independent check of every endpoint count with python-sat.
The ordinary checker and the endpoint enumerator need no SAT package.
"""
from pysat.solvers import Solver
from growth import line as number_line
from formula import constraints
import leading
import time

def exact_sat(c,t,b,q,L):
    h=L+14
    f,m=constraints(c,h,t,0,prefix_budget=b)
    for y in range(L,h):
        for j,a in enumerate(number_line(int(q[y%7]))):
            if a!='.':f.put(m[j,t+y]*(1 if a=='X' else -1))
    ans=0
    with Solver(name='cadical195',bootstrap_with=f.rows)as s:
        while s.solve():
            a=s.get_model()
            mask=[a[v-1]for (x,y),v in m.items()if y<t+L]
            if sum(z>0 for z in mask)==3*L+b:
                extra=sum(1 for i in range(8,L) if sum(a[m[j,t+i]-1]>0 for j in (0,1,2,7,8,9))>3)
                if extra>0:
                    ys=[i for i in range(8,L) if sum(a[m[j,t+i]-1]>0 for j in (0,1,2,7,8,9))>3]
                    good=all(j-i<=14 for i,j in zip([7]+ys,ys))
                else:good=True
                ans+=int(good)
            s.add_clause([-v for v in mask])
    return ans


def compare():
    ref=leading.collect()
    total=0
    start=time.monotonic()
    for i,key in enumerate(leading.tasks(),1):
        c,t,b,q=key
        L=8+14*(b-leading.FEE[c][t])
        n=exact_sat(c+'0',t,b,q,L)
        if n!=ref[c,t,b][q]:
            raise ValueError((key,n,ref[c,t,b][q]))
        total+=n
        if i%40==0:
            print(i,total,round(time.monotonic()-start,2),flush=True)
    print('PASS independent count',i,total,flush=True)


if __name__=='__main__':
    compare()

