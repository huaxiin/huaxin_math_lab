"""Unpack and check the published (7,8,7,7) proof without a search engine."""
from hashlib import sha256
import lzma
import os
from pathlib import Path
import struct
import subprocess
import tempfile

from braid import response


ROOT = Path(__file__).resolve().parent
DIGEST = "73276854313aba207efb9cf1c3788c22adc8ca4d1298d49a975aad2b35c264ab"


def unpack(file):
    decoder = lzma.LZMADecompressor(format=lzma.FORMAT_XZ)
    digest = sha256()
    parts = sorted(ROOT.glob("braid.dat.xz.[0-9][0-9][0-9]"))
    with file.open("wb") as out:
        for i, part in enumerate(parts, 1):
            if part.name != f"braid.dat.xz.{i:03d}":
                raise ValueError(f"Missing proof part {i}")
            with part.open("rb") as src:
                while chunk := src.read(1 << 20):
                    data = decoder.decompress(chunk)
                    digest.update(data)
                    out.write(data)
    if not decoder.eof or decoder.unused_data or digest.hexdigest() != DIGEST:
        raise ValueError("Incomplete or incorrect proof. Check all braid.dat.xz parts.")
    print("PASS unpacked SHA-256", digest.hexdigest(), flush=True)


def openings(file):
    # Each root holds the move code 64*b+w and a reference to the proof.
    with file.open("rb") as src:
        src.seek(-(4+36*8), os.SEEK_END)
        if struct.unpack("<I", src.read(4)) != (36,):
            raise ValueError("Missing root table")
        moves = [divmod(code, 64) for code, _ in struct.iter_unpack("<II", src.read())]
    if sorted(moves) != [(b, response(b)) for b in range(36)]:
        raise ValueError("The proof differs from the published opening table")
    print("PASS all 36 first replies match the proof", flush=True)


def main():
    with tempfile.TemporaryDirectory() as wd:
        proof = Path(wd) / "proof.dat"
        exe = Path(wd) / ("check.exe" if os.name == "nt" else "check")
        unpack(proof)
        openings(proof)
        subprocess.run([os.environ.get("CXX", "g++"), "-std=c++17", "-O3",
                        str(ROOT / "strategy_check.cpp"), "-o", str(exe)], check=True)
        subprocess.run([str(exe), str(proof)], check=True)


if __name__ == "__main__":
    main()
