#!/usr/bin/env python3
"""Rebuild the selected Lean proofs from source using the release's C compiler."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time


class VerifyError(Exception):
    pass


def checked_output(command, cwd, env):
    result = subprocess.run(command, cwd=cwd, env=env, capture_output=True,
                            text=True, encoding="utf-8", errors="replace")
    if result.returncode:
        raise VerifyError(f"{command[0]} failed: {result.stdout}{result.stderr}".strip())
    return result.stdout.strip()


def toolchain(root, supplied):
    pin = (root / "lean-toolchain").read_text(encoding="utf-8-sig").strip()
    match = re.fullmatch(r"leanprover/lean4:v([0-9]+\.[0-9]+\.[0-9]+(?:[-+][\w.-]+)?)", pin)
    if not match:
        raise VerifyError(f"Expected a pinned leanprover/lean4 release in lean-toolchain, got {pin!r}")
    expected = match.group(1)
    env = os.environ.copy()
    env["ELAN_TOOLCHAIN"] = pin
    env.pop("LEAN_SYSROOT", None)
    env.pop("LEAN_PATH", None)
    suffix = ".exe" if os.name == "nt" else ""
    elan_home = Path(env.get("ELAN_HOME") or Path.home() / ".elan")
    requested = supplied or env.get("LEAN")
    if requested:
        candidate = shutil.which(requested) or requested
        lean = Path(candidate).expanduser().absolute()
    else:
        elan = shutil.which("elan") or elan_home / "bin" / ("elan" + suffix)
        installed = elan_home / "toolchains" / pin.replace("/", "--").replace(":", "---") / "bin" / ("lean" + suffix)
        if installed.is_file():
            lean = installed
        elif Path(elan).is_file():
            lean = Path(checked_output([elan, "which", "lean"], root, env))
        else:
            lean = Path(shutil.which("lean") or "")
    if not lean.is_file():
        raise VerifyError(f"Cannot find Lean {expected}. Install {pin} with elan or pass --lean PATH.")
    actual = checked_output([lean, "--short-version"], root, env)
    if actual != expected:
        raise VerifyError(f"Expected Lean {expected} from lean-toolchain, found {actual} at {lean}")
    prefix = Path(checked_output([lean, "--print-prefix"], root, env))
    leanc = prefix / "bin" / ("leanc" + suffix)
    if not leanc.is_file():
        raise VerifyError(f"Missing matching leanc compiler: {leanc}")
    env["PATH"] = os.pathsep.join([str(prefix / "bin"), env.get("PATH", "")])
    print(f"Lean {actual} ({lean})", flush=True)
    return lean, leanc, env


IDENT = re.compile(r"^[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*$")


def names(values):
    if not isinstance(values, list) or any(not isinstance(s, str) or not IDENT.fullmatch(s) for s in values):
        raise VerifyError(f"Invalid module or library names: {values!r}")
    return values


def stages_for(root, mode):
    stages = json.loads((root / "build.json").read_text(encoding="utf-8-sig"))["stages"]
    selected = []
    modules, libraries = set(), set()
    for stage in stages:
        modes = stage.get("modes", ["main", "depths"])
        if not isinstance(modes, list) or not modes or any(m not in ("main", "depths") for m in modes):
            raise VerifyError(f"Invalid modes in stage {stage}")
        if mode is not None and mode not in modes:
            continue
        if ("module" in stage) == ("library" in stage):
            raise VerifyError(f"Expected exactly one of module and library in {stage}")
        if "module" in stage:
            name, = names([stage["module"]])
            if name in modules or set(names(stage.get("use", []))) - libraries:
                raise VerifyError(f"Duplicate module or unavailable library in {stage}")
            modules.add(name)
        else:
            name, = names([stage["library"]])
            members = names(stage["modules"])
            if name in libraries or not members or set(members) - modules:
                raise VerifyError(f"Duplicate library or unavailable C source in {stage}")
            libraries.add(name)
        selected.append(stage)
    if not selected:
        raise VerifyError("There are no stages in the selected mode")
    return selected


BAD_PROOF = re.compile(r"\bsorryAx\b|declaration uses [^\w]*sorry\b")


def run(command, build, env):
    with subprocess.Popen(command, cwd=build, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace") as proc:
        invalid = False
        for line in proc.stdout:
            print(line, end="", flush=True)
            invalid = invalid or BAD_PROOF.search(line) is not None
        status = proc.wait()
    if status or invalid:
        reason = f"process exit {status}" if status else "found sorry in proof or axiom report"
        raise VerifyError(reason)


def verify(root, build, stages, lean, leanc, env):
    env["LEAN_PATH"] = str(build)
    cmodules = {m for stage in stages if "library" in stage for m in stage["modules"]}
    cfiles, libraries = {}, {}
    for stage in stages:
        name = stage.get("module") or stage["library"]
        start = time.monotonic()
        print(f"[{name}]", flush=True)
        if "module" in stage:
            rel = Path(*name.split("."))
            source = (root / rel).with_suffix(".lean")
            target = (build / rel).with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            command = [lean, "-j1", "-R", root, "-o", target]
            for lib in stage.get("use", []):
                command.append("--load-dynlib=" + str(libraries[lib]))
            if name in cmodules:
                cfiles[name] = target.with_suffix(".c")
                command.extend(["-c", cfiles[name]])
            command.append(source)
        else:
            extension = ".dll" if os.name == "nt" else ".dylib" if sys.platform == "darwin" else ".so"
            library = build / ("lib" + name + extension)
            libraries[name] = library
            command = [leanc, "-O3", "-dynamiclib" if sys.platform == "darwin" else "-shared"]
            if os.name != "nt":
                command.append("-fPIC")
            command.extend(cfiles[m] for m in stage["modules"])
            command.extend(["-o", library])
        run(command, build, env)
        print(f"  {time.monotonic() - start:.1f}s", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", metavar="PATH", help="path to the pinned Lean executable")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--main-only", action="store_const", const="main", dest="mode",
                       help="check the stages for the main result")
    group.add_argument("--depths", action="store_const", const="depths", dest="mode",
                       help="check the stages for the local depth results")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    stages = stages_for(root, args.mode)
    lean, leanc, env = toolchain(root, args.lean)
    with tempfile.TemporaryDirectory(prefix="seven-lean-") as temp:
        verify(root, Path(temp).resolve(), stages, lean, leanc, env)
    print(f"Verified {len(stages)} stages ({args.mode or 'all'}).")


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="backslashreplace")
    try:
        main()
    except (VerifyError, OSError, KeyError, ValueError, TypeError) as exc:
        sys.exit(f"Verification failed: {exc}")

