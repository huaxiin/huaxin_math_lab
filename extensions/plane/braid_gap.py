"""Test every seven left outside the 34 commitments, including single-seam
play by arbitrary cross-block replies. Read the one-bridge lemma in bridge.md.
"""
import os,tempfile,subprocess,sys
from braid import check,minimal,targets,goals,Path,ROOT,basic_trials,time

def cases():
    for x in range(4):
        # The internal seven. Then the two sides of the external seven,
        # each with ONE extra blank (cell 36). Either weak failure also
        # excludes a hard guarantee of that fragment.
        a=5+(x>=2)
        for key,v in (('I',range(1,8)),('B',range(a,9)),('A',range(a-2))):
            e=sum(1<<(4*y+x)for y in v)
            if key!='I':e|=1<<36
            b=4 if key=='I' or x==0 or (x==1 and key=='B')else 1
            w=5-b
            G=minimal((*goals(),e))
            check(18 in G and (1<<b|1<<w)==18,'the prescribed reply must be forced')
            H=minimal(h&~(1<<b)for h in G if not h&(1<<w))
            yield x,key,b,w,H

def main(engine,log):
    check(engine in ('prove','flex'),'select an exact checker')
    with tempfile.TemporaryDirectory()as wd,open(log,'w',encoding='utf-8')as f:
        exe=Path(wd)/(engine+('.exe'if os.name=='nt'else ''))
        subprocess.run([os.environ.get('CXX','g++'),'-std=c++17','-O3','-march=native',str(ROOT/(engine+'.cpp')),'-o',str(exe)],check=True)
        p=subprocess.Popen([str(exe),'18','3'if engine=='prove'else '531','4'],text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
        def ask(g,cap):
            print(len(g),cap,*g,file=p.stdin,flush=True)
            r=list(map(int,p.stdout.readline().split()))
            check(len(r)==5,'solver output')
            return r
        try:
            basic_trials(ask)
            t=time.time();n=0
            for x,k,b,w,H in cases():
                r=ask(H,18000000);n+=1
                print(x,k,b,w,*r,round(time.time()-t,2),file=f,flush=True)
                check(r[0]==0,'attack unproved')
            check(n==12,'case count')
            print('PASS',engine,n,'single-gap tests',file=f)
        finally:
            p.stdin.close();check(p.wait()==0,'solver termination')
if __name__=='__main__':main(*sys.argv[1:])
