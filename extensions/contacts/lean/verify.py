"""Rebuild Lean proofs for the eight-row contact games and the 24-row obstruction."""
from pathlib import Path
import argparse
import re
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / 'mb-lean'))
import native
import witness


def foundations(d, env):
    native.build(d, env, more=['Black', 'Targets', 'Sweep'], local=HERE)
    for name in ['Band24', 'Adverse', 'Bounds', 'Library', 'Arena', 'Site',
                 'Value', 'Pressure', 'Lower', 'Upper', 'Layout', 'Events',
                 'Cover', 'Transfer', 'Windows', 'Internal']:
        native.compile_module(d, env, name, dyn=True, folder=HERE)


def audit(report):
    for theorem in ['checked', 'fixed_windows', 'adaptive_windows',
                    'internal_choices', 'one_pair', 'loss_budget']:
        key = "'Contacts." + theorem + "' depends on axioms: ["
        if key not in report:
            raise RuntimeError('No axiom report for ' + theorem)
        raw = report.split(key, 1)[1].split(']', 1)[0]
        native = 0
        for field in raw.split(','):
            name = field.strip()
            if name in {'propext', 'Classical.choice', 'Quot.sound'}:
                continue
            if not re.search(r'\._native\.native_decide\.ax_\d+_\d+$', name):
                raise RuntimeError('Unexpected dependency of ' + theorem + ': ' + name)
            native += 1
        used = set(re.findall(r'\.wins_([A-Za-z0-9]+)\._native\.', raw))
        if used != set(witness.CASES):
            raise RuntimeError('Unexpected White library for ' + theorem)
        print('PASS', theorem, len(used), 'White proofs,', native,
              'native computations', flush=True)


def run(base, core):
    d = base / 'proof'
    env = native.setup(d)
    foundations(d, env)
    if core:
        return 'structure and Black certificates (White library still conditional)'
    import extract
    import shrink
    packets = base / 'packets'
    extract.main(packets, witness.CASES)
    shrink.compress(packets, witness.CASES)
    witness.verify(d, packets, witness.CASES, env)
    report = native.compile_module(d, env, 'Main', folder=HERE,
                                   public=['Case_'+k for k in witness.CASES])
    audit(report)
    return 'all Lean contact theorems'


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--core', action='store_true',
                     help='omit the 62 White replays and Main.lean')
    cli.add_argument('--keep', type=Path, metavar='NEW_DIRECTORY',
                     help='retain the generated proof files for inspection')
    args = cli.parse_args()
    t = time.monotonic()
    if args.keep:
        base = args.keep.resolve()
        base.mkdir(parents=True, exist_ok=False)
        result = run(base, args.core)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            result = run(Path(tmp).resolve(), args.core)
    print(f'PASS {result} ({time.monotonic()-t:.1f}s)', flush=True)


if __name__ == '__main__':
    main()
