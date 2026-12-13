"""Rebuild geometric constraints, validate boards and independently check proofs."""
import gzip
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from geometry import BASE,audit,require,lower_cases,make,validate
from formula import instance
from growth import validate_growth, prefix_cnf, prefix_cases


def controls(exe):
    # Refute (x or y) and its three other sign choices with a derived unit.
    ok=b'1 2 4 2\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n1 0\n0\n'
    run=lambda s:subprocess.run([exe],input=s,capture_output=True).returncode
    require(run(ok)==0,'positive control')
    for bad in (ok.replace(b'2 4 2',b'2 4 1').replace(b'\n1 0\n',b'\n'),
                ok.replace(b'-1 -2 0',b'1 -2 0'),ok[:-3],ok+b'42\n'):
        require(run(bad)!=0,'accepted a negative control')
    print('PASS positive and four negative controls',flush=True)


def replay(exe,filename,builder,generate,count):
    cases=list(generate())
    require(len(cases)==count, 'instance count')
    with gzip.open(BASE/filename,'rb') as inp:
        proc=subprocess.Popen([exe],stdin=subprocess.PIPE)
        try:
            def emit(lst):
                proc.stdin.write((' '.join(map(str,lst))+'\n').encode('ascii'))
            emit([len(cases)])
            for no,key in enumerate(cases,1):
                head=inp.readline().decode('ascii').split()
                require(len(head)==5,'bad archive header')
                c,h,top,bot,steps=head
                require((c,int(h),int(top),int(bot))==key,('out-of-sequence proof',no,key))
                f=builder(*key)
                emit([f.n,len(f.rows),int(steps)])
                for clause in f.rows:
                    emit((*clause,0))
                for j in range(int(steps)):
                    raw=inp.readline()
                    require(raw.endswith(b'0\n'),'truncated line')
                    require(raw.split().count(b'0')==1,'clause boundary')
                    proc.stdin.write(raw)
            require(inp.read(1)==b'','trailing archive data')
            proc.stdin.close()
            require(proc.wait()==0,'rejected refutation')
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait()


def main():
    audit()
    validate_growth()
    with TemporaryDirectory() as folder:
        path=Path(folder)/('rup.exe' if os.name=='nt' else 'rup')
        subprocess.run([os.environ.get('CXX','g++'),'-std=c++17','-O3',
                        BASE/'rup.cpp','-o',path],check=True)
        controls(str(path))
        replay(str(path),'lower.rup.gz',instance,lower_cases,182)
        replay(str(path),'prefix.rup.gz',prefix_cnf,prefix_cases,14)
        print('PASS both finite reductions')


if __name__=='__main__':
    main()

