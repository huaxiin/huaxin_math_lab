"""Replay the finite constructions from the manuscript in a temporary directory."""
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


def main():
    source = Path(__file__).resolve().parent
    compiler = os.environ.get("CXX", "g++")
    with TemporaryDirectory(prefix="pairing-checks-") as temp:
        work = Path(temp)
        python = [sys.executable, "-B"]
        subprocess.run(python + [source / "seam_checks.py", work], cwd=work, check=True)
        for name, args in [
            ("seam_search", ["seam.dat", "strong.dat"]),
            ("period_seven", []),
            ("barriers", []),
        ]:
            binary = work / name
            subprocess.run([compiler, "-std=c++17", "-O3", source / (name + ".cpp"),
                            "-o", binary], check=True)
            subprocess.run([binary, *args], cwd=work, check=True)
        for script in ("seam_capacity.py", "module_checks.py", "excitations.py",
                       "periodic_examples.py", "ground_states.py", "spectrum.py",
                       "phase_spectrum.py", "robustness.py"):
            subprocess.run(python + [source / script], cwd=work, check=True)

        # Construction order can vary by Python version. Validate the published
        # witness by its geometric invariants and the actual chosen triples.
        import json
        from excitations import analyze

        certificate = json.loads((source / "excitation-witness.json").read_text())
        whites = set(certificate["white"])
        pairs = certificate["pairs"]
        if len(analyze(whites, pairs)) < 24:
            raise ValueError("the witness has fewer than 24 independent triples")
        pair_set = {frozenset(p) for p in pairs}
        paired = set().union(*pair_set)
        if len(certificate["triples"]) != 24:
            raise ValueError("expected 24 triples")
        lines = [frozenset(4 * ((r + d * c) % 76) + c for c in range(4))
                 for r in range(76) for d in (-1, 0, 1)]
        seen = set()
        for a, b, c in certificate["triples"]:
            triple = {a, b, c}
            if (len(triple) != 3 or triple & seen or c in whites or c in paired
                    or frozenset({a, b}) not in pair_set
                    or not any(triple <= line and not line & whites for line in lines)):
                raise ValueError("invalid or overlapping excitation triple")
            seen.update(triple)
    print("All manuscript checks passed.")


if __name__ == "__main__":
    main()
