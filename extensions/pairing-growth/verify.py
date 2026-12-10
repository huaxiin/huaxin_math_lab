"""Recompute the finite certificates used by the growth and separation proofs."""
from pathlib import Path
import subprocess
import sys


def main():
    root = Path(__file__).resolve().parent
    checks = [
        "period/verify_cosets.py",
        "period/verify_exact.py",
        "boundary/exact76/verify_exact76.py",
        "separation/verify_four_sweeps.py",
        "separation/verify_adaptive20.py",
        "separation/verify_ranges.py",
        "prior/verify_sweep.py",
        "prior/verify_order_choice.py",
        "attack/verify_two_ends21.py",
        "attack/verify_amplification.py",
    ]
    for script in checks:
        print(script, flush=True)
        subprocess.run([sys.executable, "-E", "-B", script], cwd=root, check=True)
    print("All finite Python checks passed.")


if __name__ == "__main__":
    main()
