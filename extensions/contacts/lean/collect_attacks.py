"""Untrusted packer of the 196 Black traces. Lean derives the actual
required targets independently. A wrong order or producer error is fatal.
"""
import sys,json,struct
from pathlib import Path
from make24 import pack,ROOT

def compile_one(file,base):
    with file.open("rb") as f:
        def get(s):return struct.unpack(s,f.read(struct.calcsize(s)))
        n,=get('<I')
        data=pack(len(base),*reversed(base),n)
        for j in range(n):
            m,t,b,k=get('<QQBB')
            kids=get('<'+'I'*k)
            assert all(1<=i<=j for i in kids)
            data.extend(pack(m,t,b,len(kids),*(i-1 for i in kids)))
        assert not f.read()
        return data
def main(d):
    raw=json.loads((d/'positions.json').read_text())
    for tag in ['pre','cap','blind','no']:
        names=sorted(name for name in raw if name.startswith(tag))
        data=b''.join(compile_one(d/(n+'.raw'),raw[n][1]) for n in names)
        print(tag,len(names),len(data))
        (ROOT/(tag+'.dat')).write_bytes(data)
if __name__=='__main__':main(Path(sys.argv[1]))
