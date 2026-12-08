"""Recompute the lower bounds on ordinary four-column tiles at heights 12, 14 and 15."""
from pathlib import Path
import os
import subprocess
from tempfile import TemporaryDirectory


def main():
    source = Path(__file__).resolve().with_name("verify_lower.cpp")
    with TemporaryDirectory() as temp:
        exe = Path(temp) / ("lower.exe" if os.name == "nt" else "lower")
        for height in (12, 14, 15):
            subprocess.run(["g++", "-std=c++17", "-O3", f"-DHEIGHT={height}",
                            str(source), "-o", str(exe)], check=True)
            subprocess.run([str(exe)], check=True)
            print(f"All {4 * height - 1} first White replies at height {height} refuted.", flush=True)


if __name__ == "__main__":
    main()
