"""Optional proof generator. Only this file needs python-sat.
Pass a new output path. Reference files are never overwritten.
"""
import sys
from pathlib import Path
import gzip
from pysat.solvers import Solver
from geometry import lower_cases,require
from formula import instance
from growth import prefix_cnf,prefix_cases


def generate(path,head=False):
    cases,make=(prefix_cases,prefix_cnf) if head else (lower_cases,instance)
    total=0
    with path.open('xb') as raw, gzip.GzipFile(filename='',fileobj=raw,mode='wb',compresslevel=7,mtime=0) as dst:
        for i,t in enumerate(cases(),1):
            f=make(*t)
            with Solver(name='glucose4',bootstrap_with=f.rows,with_proof=True) as s:
                require(s.solve() is False,('candidate is satisfiable',t))
                proof=[l.strip() for l in s.get_proof() if l and not l.startswith('d')]
                if not proof or proof[-1]!='0':
                    proof.append('0')
                header=' '.join(map(str,(*t,len(proof))))
                dst.write((header+'\n'+'\n'.join(proof)+'\n').encode('ascii'))
                total+=len(proof)
                if i%25==0:
                    print(i,t,len(proof),total,flush=True)
    print('Generated',i,total,path.stat().st_size,flush=True)


if __name__=='__main__':
    generate(Path(sys.argv[1]),'--prefix' in sys.argv)

