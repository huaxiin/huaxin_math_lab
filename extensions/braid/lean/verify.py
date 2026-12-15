"""Recheck the infinite-plane theorem using the four published volumes.

Run python -B verify.py. All generated files stay in a private temporary
directory. No tactic in this project reads a search verdict from a file.
"""
from pathlib import Path
import argparse
import re
import os
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
COMMON = HERE.parents[1] / "mb-lean"
PLANE = HERE.parents[1] / "plane"
sys.path[:0] = [str(COMMON), str(PLANE)]
import native
import braid
import braid_cert


def statement(b):
    # The only proposition to be established depends on the number b.
    # In particular, no goal masks or replies are supplied by the repacker.
    return f"""module
public import Tile
meta import Tile

namespace Braid
open Contacts
private def data_{b} := (include_str "open{b}.dat").toUTF8
public theorem opening_{b} : Safe (turn targets {b} (reply {b})) := by
  apply White.check_sound (d := data_{b})
  native_decide
#print axioms opening_{b}
end Braid
"""


def join():
    ns = range(36)
    lines = ['module', *(f'public import Open{b}' for b in ns),
             '', 'namespace Braid', 'open Contacts',
             'public theorem openings : ∀ b < 36, Safe (turn targets b (reply b)) := by',
             '  intro b hb', '  have h : b ∈ [' + ','.join(map(str, ns)) + '] := by',
             '    change b ∈ List.range 36', '    exact List.mem_range.mpr hb',
             '  simp only [List.mem_cons,List.not_mem_nil,or_false] at h',
             '  rcases h with ' + '|'.join('rfl' for _ in ns)]
    lines.extend(f'  · exact opening_{b}' for b in ns)
    lines.extend(['', 'public theorem tileSafe : Safe targets := tile_of_openings openings',
                  '#print axioms tileSafe', 'end Braid', ''])
    return '\n'.join(lines)


def prepare(d, env, roots=range(36)):
    native.build(d, env, more=['Tile'], local=HERE)
    file = d / 'braid.dat'
    braid_cert.unpack(file)
    braid_cert.openings(file)
    exe = d / ('repack.exe' if os.name == 'nt' else 'repack')
    subprocess.run([os.environ.get('CXX', 'g++'), '-O3', '-std=c++17',
                    str(HERE / 'repack.cpp'), '-o', str(exe)], cwd=d, check=True)
    goals = (' '.join(map(str, braid.goals()))+'\n').encode('ascii')
    subprocess.run([str(exe), str(file), str(roots.start), str(roots.stop)], input=goals, cwd=d, check=True)


def replay(d, env, openings=range(36)):
    for b in openings:
        name = f'Open{b}'
        (d / (name+'.lean')).write_text(statement(b), encoding='utf8')
        native.compile_module(d, env, name, dyn=True, folder=d)


def combine(d, env):
    (d / 'Openings.lean').write_text(join(), encoding='utf8')
    native.compile_module(d, env, 'Openings', folder=d,
                          public=[f'Open{b}' for b in range(36)])


def structure(d, env):
    for name in ['Geometry', 'Sevens', 'Strategy']:
        native.compile_module(d, env, name, folder=HERE)


def audit(report, theorem, expected):
    # Independently check Lean's printed dependency list. The pinned
    # toolchain reports a separate native computation for each opening.
    key = "'Braid." + theorem + "' depends on axioms: ["
    if key not in report:
        raise RuntimeError('No axiom report for ' + theorem)
    fields = report.split(key, 1)[1].split(']', 1)[0].split(',')
    native_openings = []
    for field in fields:
        name = field.strip()
        if name in {'propext', 'Classical.choice', 'Quot.sound'}:
            continue
        m = re.search(r'(?:^|\.)opening_(\d+)\._native\.native_decide\.ax_\d+_\d+$', name)
        if not m:
            raise RuntimeError('Unexpected dependency of ' + theorem + ': ' + name)
        native_openings.append(int(m.group(1)))
    if sorted(native_openings) != list(expected):
        raise RuntimeError('Missing or duplicate native computations in ' + theorem)
    print('PASS', theorem, len(native_openings), 'native opening checks', flush=True)


def finish(d, env):
    structure(d, env)
    report = native.compile_module(d, env, 'Plane', folder=HERE,
                                   public=[f'Open{b}' for b in range(36)])
    for theorem in ['plane_7_8_7_7', 'additional_sevens']:
        audit(report, theorem, range(36))


def verify(d, args):
    env = native.setup(d)
    if args.core:
        for name in ['Game', 'Packet', 'Guard', 'Patch', 'White']:
            native.compile_module(d, env, name)
        native.compile_module(d, env, 'Tile', folder=HERE)
        structure(d, env)
        return 'structure only (conditional on the 36 openings)'
    if args.opening is not None:
        subset = range(args.opening, args.opening + 1)
        prepare(d, env, subset)
        replay(d, env, subset)
        return f'opening {args.opening} only'
    prepare(d, env)
    replay(d, env)
    combine(d, env)
    finish(d, env)
    return 'full Lean replay'


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    group = cli.add_mutually_exclusive_group()
    group.add_argument('--core', action='store_true',
                       help='check the conditional reduction and geometry only')
    group.add_argument('--opening', type=int, choices=range(36), metavar='N',
                       help='check a single opening numbered 0 through 35')
    cli.add_argument('--keep', type=Path, metavar='NEW_DIRECTORY',
                     help='retain inputs, generated Lean files and build products')
    args = cli.parse_args()
    t = time.monotonic()
    if args.keep:
        d = args.keep.resolve()
        d.mkdir(parents=True, exist_ok=False)
        result = verify(d, args)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            result = verify(Path(tmp).resolve(), args)
    print(f'PASS {result} ({time.monotonic()-t:.1f}s)', flush=True)


if __name__ == '__main__':
    main()
