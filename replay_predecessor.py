"""Replay the published width, refinement and control trajectories and compare all seven CSVs."""

import argparse
import csv
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

FILES = (
    "width-runs",
    "width-refinement",
    "control-runs",
    "width-summary",
    "width-trends",
    "width-local-exponents",
    "control-summary",
)
ORIGINAL_SHA = "94fc8b8b38da4870f58f848d8eaa2d6a8199f45fc8bc423f635367c11a2d92e7"


def audit(source, produced, output):
    rows = []
    for stem in FILES:
        name = stem + ".csv"
        a, b = (base / name for base in (source, produced))
        digest = hashlib.sha256(b.read_bytes()).hexdigest()
        if a.read_bytes() != b.read_bytes() or (stem == "width-runs" and digest != ORIGINAL_SHA):
            raise ValueError(f"Predecessor mismatch: {name}")
        with b.open() as stream:
            rows.append(dict(filename=name, rows=sum(1 for _ in csv.DictReader(stream)), sha256=digest))
    with output.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--release", type=Path, required=True)
    p.add_argument("--output", type=Path, default=Path("results-next/predecessor-replay.csv"))
    p.add_argument("--verify-dir", type=Path, help="check CSVs from an already completed replay")
    p.add_argument("--workers", type=int, default=8)
    args = p.parse_args()
    source = args.release.resolve() / "layer-rates"
    if args.verify_dir:
        audit(source, args.verify_dir, args.output)
        return
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        env = {
            **os.environ,
            "OPENBLAS_NUM_THREADS": "1",
            "OMP_NUM_THREADS": "1",
            "MKL_NUM_THREADS": "1",
            "MPLBACKEND": "Agg",
            "MPLCONFIGDIR": str(work / "matplotlib"),
        }

        def run(*words):
            subprocess.run([str(v) for v in words], check=True, env=env)

        library = work / "solver.so"
        run(
            "g++", "-O3", "-std=c++17", "-shared", "-fPIC", source / "grouped_solver.cpp", "-o", library
        )
        for section, stem in (
            ("width", "width-runs"),
            ("refinement", "width-refinement"),
            ("controls", "control-runs"),
        ):
            run(
                sys.executable,
                source / "width_sweep.py",
                "--library",
                library,
                "--section",
                section,
                "--workers",
                args.workers,
                "--output",
                work / (stem + ".csv"),
            )
        run(sys.executable, source / "sweep_summary.py", "--input-dir", work, "--output-dir", work)
        shutil.copyfile(source / "paired-runs.csv", work / "paired-runs.csv")
        run(sys.executable, source / "check_solver.py", "--library", library, "--data-dir", work)
        audit(source, work, args.output)


if __name__ == "__main__":
    main()
