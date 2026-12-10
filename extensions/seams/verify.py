"""Check the shared-pair bound examples and the forbidden-square interfaces."""
import argparse
from pathlib import Path
import subprocess
import sys


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the finite checks are enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--templates", action="store_true",
                        help="also replay the seven- and eight-row strategies using g++")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    checks = [
        here / "shared/check_example.py",
        here / "shared/check_three_columns.py",
        here / "shared/verify_boundary.py",
        here / "restricted/check_oriented_seams.py",
        here / "restricted/check_bridge.py",
    ]
    if args.templates:
        checks.extend([here.parent / "verify_extensions.py",
                       here.parent / "period8/verify_period8.py"])
    for path in checks:
        print(f"Running {path.relative_to(here.parent)}", flush=True)
        subprocess.run([sys.executable, "-B", str(path)], check=True)


if __name__ == "__main__":
    main()
