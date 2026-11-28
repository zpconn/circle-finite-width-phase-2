"""Compile Tier 1 modules against the pinned predecessor without changing its checkout."""

import argparse
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

FORMAL = Path(__file__).resolve().parent
PIN = "5f4f35d1f3d475c6c9fe5e600e1d44f9f3a0b895"
DEFAULT_PREDECESSOR = FORMAL.parent.parent / "white-box-undetectable-structure/release/layer-rate-bias"
TOOLCHAIN = "leanprover/lean4:v4.35.0"


def imports(path):
    text = re.sub(r"/\-.*?\-/", "", path.read_text(), flags=re.S)
    for line in text.splitlines():
        match = re.match(
            r"^\s*(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?([\w. ]+)", line.partition("--")[0]
        )
        if match:
            yield from match[1].split()


def configuration(predecessor=None, build=None):
    pred = Path(predecessor or os.environ.get("CIRCLE_PREDECESSOR", DEFAULT_PREDECESSOR)).resolve()
    head = subprocess.check_output(["git", "-C", pred, "rev-parse", "HEAD"], text=True).strip()
    if head != PIN:
        raise ValueError(f"Expected predecessor {PIN}, got {head} at {pred}")
    stage = Path(build or os.environ.get("CIRCLE_LEAN_BUILD", FORMAL / ".build")).resolve()
    out = stage / "lean"
    out.mkdir(parents=True, exist_ok=True)
    pkg = pred / "formal"
    if (pkg / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        raise ValueError("Predecessor toolchain mismatch")
    packages = json.loads((pkg / "lake-manifest.json").read_text())["packages"]
    paths = [
        out,
        pkg / ".lake/build/lib/lean",
        *[(pkg / ".lake/packages" / p["name"] / ".lake/build/lib/lean").resolve() for p in packages],
    ]
    binary = (
        Path(
            subprocess.check_output(
                ["elan", "run", TOOLCHAIN, "lean", "--print-prefix"], text=True
            ).strip()
        )
        / "bin"
    )
    env = {
        **os.environ,
        "LEAN_PATH": os.pathsep.join(map(str, paths)),
        "PATH": str(binary) + os.pathsep + os.environ["PATH"],
        "ELAN_TOOLCHAIN": TOOLCHAIN,
    }
    return pkg, stage, out, binary, env


def build_module(name, cfg, finished=None, chain=()):
    if finished is None:
        finished = {}
    if name in finished:
        return finished[name]
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name) or name in chain:
        raise ValueError(f"Invalid module or import cycle: {(*chain,name)}")
    _, stage, out, binary, env = cfg
    source = FORMAL / (name + ".lean")
    initial = source.read_bytes()
    deps = {
        dep: build_module(dep, cfg, finished, (*chain, name))
        for dep in imports(source)
        if (FORMAL / (dep + ".lean")).is_file()
    }
    fingerprint = hashlib.sha256(
        initial + json.dumps(deps, sort_keys=True).encode() + PIN.encode()
    ).hexdigest()
    lockdir = stage / "locks"
    lockdir.mkdir(exist_ok=True)
    stamp = out / (name + ".digest")
    with (lockdir / (name + ".lock")).open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        if not (
            (out / (name + ".olean")).is_file() and stamp.is_file() and stamp.read_text() == fingerprint
        ):
            with tempfile.TemporaryDirectory(dir=stage) as tmp:
                target = Path(tmp) / (name + ".olean")
                subprocess.run(
                    [binary / "lean", "-DwarningAsError=true", "-o", target, source.name],
                    env=env,
                    cwd=FORMAL,
                    check=True,
                )
                if source.read_bytes() != initial:
                    raise ValueError(f"Source changed during compilation: {name}")
                for path in Path(tmp).iterdir():
                    os.replace(path, out / path.name)
                stamp.write_text(fingerprint)
    finished[name] = fingerprint
    return fingerprint


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("modules", nargs="*")
    p.add_argument("--check", type=Path, help="typecheck a scratch Lean file without installing it")
    p.add_argument("--predecessor", type=Path)
    p.add_argument("--build-dir", type=Path)
    a = p.parse_args()
    cfg = configuration(a.predecessor, a.build_dir)
    if not a.modules and not a.check:
        p.error("supply a module or --check FILE")
    for m in a.modules:
        build_module(m.removesuffix(".lean"), cfg)
    if a.check:
        f = a.check.resolve()
        for dep in imports(f):
            if (FORMAL / (dep + ".lean")).is_file():
                build_module(dep, cfg)
        subprocess.run([cfg[3] / "lean", f.name], env=cfg[4], cwd=f.parent, check=True)
