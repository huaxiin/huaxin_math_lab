"""Reproducible verifier, run from any directory with Python 3.10 or later."""
import argparse
import gzip
import hashlib
import os
from pathlib import Path
import zlib
import subprocess
import sys
import tempfile
import time

from join import CAPS, FIRST

ROOT = Path(__file__).resolve().parent
PY = [sys.executable, '-B', '-X', 'utf8']
OPPOSING = ((7,5,14), (7,10,10), (8,8,16), (8,12,12), (9,9,18), (9,14,14))


def run(*args, source=None):
    args = [str(x) for x in args]
    print('>', Path(args[0]).name, *args[1:], flush=True)
    if source is None:
        subprocess.run(args, cwd=ROOT, check=True)
        return
    with subprocess.Popen(
            args, cwd=ROOT, stdin=subprocess.PIPE) as proc:
        try:
            with proc.stdin as pipe:
                stream(source,pipe)
        except BrokenPipeError:
            if not proc.wait():
                raise
        if proc.wait():
            raise RuntimeError('Certificate rejected: '+source)


# The .001, .002, ... files split a single gzip member at byte boundaries.
SPLIT = {
    'cap10-12-18.gz': (ROOT.parent/'cap10',4,1361989990,
        '2cbdc9c6d01c2491c5c8019803fa808a59b1d115891453cde3abd6634ba091cb'),
    'cap11-20-22.gz': (ROOT,5,2534989031,
        '6f6ebe450f97dc5afc174cb0eff2dd334c58eca30f6d7d0ec02b077f18aa022f'),
}


def stream(name, sink=None):
    if name not in SPLIT:
        with gzip.open(ROOT/name,'rb') as f:
            for b in iter(lambda:f.read(1<<20),b''):
                sink.write(b)
        return
    folder, count, size, digest = SPLIT[name]
    dec = zlib.decompressobj(31)
    sha = hashlib.sha256()
    n = 0
    for i in range(1,count+1):
        with (folder/f'{name}.{i:03}').open('rb') as part:
            for b in iter(lambda:part.read(65536),b''):
                raw = dec.decompress(b)
                sha.update(raw)
                n += len(raw)
                if sink is not None:
                    sink.write(raw)
    if not dec.eof or dec.unused_data or dec.unconsumed_tail:
        raise ValueError('Truncated or trailing data: '+name)
    if n != size or sha.hexdigest() != digest:
        raise ValueError('Bad uncompressed certificate: '+name)
    print('PASS raw SHA-256',name,n,'bytes',flush=True)


def hashes():
    filename = ROOT/'SHA256SUMS'
    if not filename.exists():
        raise ValueError('SHA256SUMS missing')
    entries = filename.read_text(encoding='utf-8').splitlines()
    found = set()
    for entry in entries:
        value,name = entry.split('  ',1)
        if Path(name).name != name or name in found:
            raise ValueError('invalid manifest')
        h = hashlib.sha256()
        with open(ROOT/name,'rb') as f:
            for chunk in iter(lambda:f.read(1<<20),b''):
                h.update(chunk)
        if h.hexdigest() != value:
            raise ValueError('SHA256 mismatch: '+name)
        found.add(name)
    if not found:
        raise ValueError('empty SHA256SUMS')
    print('PASS SHA-256',len(found),'entries',flush=True)


def main():
    if not __debug__ or sys.version_info < (3,10):
        raise RuntimeError('Use Python 3.10+ without -O')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--lean', action='store_true', help='also check formal modules')
    p.add_argument('--hash', action='store_true', help='check SHA256SUMS before running')
    p.add_argument('--all-black',action='store_true', help='test every black move in the seam recursion')
    p.add_argument('--part',choices=('all','integrity','small','seam','caps','opponents','openings','geometry'),default='all')
    p.add_argument('--height',type=int,choices=tuple(CAPS),help='optional height filter on endpoint certificates')
    o=p.parse_args()
    t=time.monotonic()
    def wants(s):
        return o.part in ('all',s)
    def use(h):
        return o.height is None or o.height==h
    if o.hash or o.part=='integrity':
        hashes()
    if o.part=='integrity':
        for name in SPLIT:
            stream(name)
        return
    if wants('small'):
        for name in ('interface','middle','horizontal'):
            run(*PY,name+'.py')
        run(*PY,'make_port.py','--check')
    if wants('seam'):
        run(*PY,'seam_lower.py')
    if o.lean:
        os.environ.pop('ONLY_MODEL',None)
        run(*PY,'lean.py')
    with tempfile.TemporaryDirectory(prefix='strip-strategies-')as tmp:
        def build(name):
            target=Path(tmp)/(name+('.exe' if os.name=='nt' else ''))
            run(os.environ.get('CXX','g++'),'-std=c++17','-O3','-march=native',name+'.cpp','-o',target)
            return target
        if wants('seam'):
            exe=build('seam')
            run(exe,*(['--all-black'] if o.all_black else []))
        if wants('opponents'):
            exe=build('lower')
            for n,k,q in OPPOSING:
                if use(n):
                    run(exe,n,k,q,f'lower{n}-{k}-{q}.dat')
        if wants('openings') or wants('caps'):
            exe=build('replay')
            if wants('openings'):
                for n,(k,q,choices) in FIRST.items():
                    if use(n):
                        run(exe,n,k,q,*(v for pair in choices for v in pair),
                            source=f'first{n}-{k}-{q}.gz')
            if wants('caps'):
                for n,(k,q) in CAPS.items():
                    if use(n):
                        run(exe,n,k,q,source=f'cap{n}-{k}-{q}.gz')
    if wants('geometry'):
        run(*PY,'join.py')
    print('PASS selected checks',o.part, 'height filter',o.height,
          'Lean',o.lean, 'in',round(time.monotonic()-t,1),'s',flush=True)


if __name__=='__main__':
    main()

