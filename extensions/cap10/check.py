"""Check the split C10 stream, then optionally run the independent C++ reader."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import zlib

ROOT = Path(__file__).resolve().parent
BASE = ROOT.parent / "seven-defense"
COMPRESSED = "520c75056ddb2268801936c641c3f002b740b40e8f514032d79ed35b15479ce5"
RAW = "2cbdc9c6d01c2491c5c8019803fa808a59b1d115891453cde3abd6634ba091cb"
SIZE = 1361989990


def verify_stream(sink=None):
    """Check the gzip trailer as well as both hashes. No raw file is needed."""
    decoder = zlib.decompressobj(31)
    packed, plain = sha256(), sha256()
    size = 0
    for number in range(1, 5):
        path = ROOT / f"cap10-12-18.gz.{number:03}"
        with path.open("rb") as part:
            for data in iter(lambda: part.read(65536), b""):
                packed.update(data)
                chunk = decoder.decompress(data)
                plain.update(chunk)
                size += len(chunk)
                if sink is not None:
                    sink.write(chunk)
    if not decoder.eof or decoder.unused_data or decoder.unconsumed_tail:
        raise ValueError("Truncated stream or trailing data")
    if packed.hexdigest() != COMPRESSED or plain.hexdigest() != RAW or size != SIZE:
        raise ValueError("Unexpected C10 certificate")
    print("PASS compressed and raw SHA-256,", size, "uncompressed bytes", flush=True)


def check_geometry():
    sys.path.insert(0, str(BASE))
    import join
    # Use only the two unrestricted strategies in this corollary.
    join.CAPS = {9: (10, 15), 10: (12, 18)}
    join.FIRST = {}
    join.UPPER = {19: 28, 20: 30}
    join.main()


def replay():
    with TemporaryDirectory(prefix="seven-cap10-") as tmp:
        exe = Path(tmp) / ("replay.exe" if os.name == "nt" else "replay")
        subprocess.run([os.environ.get("CXX", "g++"), "-std=c++17", "-O3",
                        "-march=native", BASE / "replay.cpp", "-o", exe], check=True)
        with subprocess.Popen([exe, "10", "12", "18"], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE) as process:
            with process.stdin as pipe:
                verify_stream(pipe)
            output = process.stdout.read().decode("ascii").strip()
            if process.wait() != 0 or output != (ROOT / "replay.txt").read_text("ascii").strip():
                raise RuntimeError(f"C10 replay failed or produced unexpected counts: {output}")
            print(output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true", help="also replay all C10 branches")
    args = parser.parse_args()
    check_geometry()
    if args.replay:
        replay()
    else:
        verify_stream()
        print("No strategy replay requested. Use --replay to check the C10 game tree.")
