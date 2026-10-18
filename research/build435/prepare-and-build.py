#!/usr/bin/env python3
"""Reproduce the project-local 4.35.0-rc3 verification environment.

Run after the official archive download has completed. No proof sources,
checked-in Lake settings, or system default toolchains are changed.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "research/build435"
ARCHIVE = ROOT / "toolchains/lean-4.35.0-rc3-darwin_aarch64.tar.zst"
TOOLCHAIN = ROOT / "toolchains/lean-4.35.0-rc3-darwin_aarch64"
LIBRARY = ROOT / "differential-geometry"
EXPECTED = "967fb9ca8d0c0441c4a72e5d8140208260d0ab6ccf7e7dcf0cc63c54ffbff95c"
TARGETS = [
    "DifferentialGeometry.Topology.Homology.Spheres.HomotopySphereCompactness",
    "DifferentialGeometry.Topology.Sphere.SphereSimplyConnected",
    "DifferentialGeometry.Topology.Homology.Punctures.FundamentalClass",
    "DifferentialGeometry.Topology.Manifold.GeneralPosition.ChartDiskComplement",
    "DifferentialGeometry.Topology.Schoenflies.BrownSchoenflies",
    "DifferentialGeometry.Topology.ClosedBall.OpenAnnulus",
]


def run(args, cwd, label, env=None):
    print("$", " ".join(map(str, args)), flush=True)
    with (OUT / (label + ".log")).open("w") as log:
        log.write("$ " + " ".join(map(str, args)) + "\n")
        log.flush()
        process = subprocess.Popen(args, cwd=cwd, env=env,
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                   text=True, bufsize=1)
        (OUT / (label + ".pid")).write_text(str(process.pid) + "\n")
        for line in process.stdout:
            log.write(line)
            log.flush()
            print(line, end="", flush=True)
        code = process.wait()
        (OUT / (label + ".exit")).write_text(str(code) + "\n")
        if code:
            sys.exit(code)


def main():
    if not (TOOLCHAIN / "bin/lean").is_file():
        hasher = hashlib.sha256()
        with ARCHIVE.open("rb") as archive:
            for block in iter(lambda: archive.read(8 * 1024 * 1024), b""):
                hasher.update(block)
        digest = hasher.hexdigest()
        (OUT / "toolchain-sha256.txt").write_text(digest + "  " + str(ARCHIVE) + "\n")
        if ARCHIVE.stat().st_size != 571824435 or digest != EXPECTED:
            raise SystemExit("Official Lean archive size / SHA-256 mismatch")
        run(["tar", "-xf", str(ARCHIVE),
             "-C", str(ROOT / "toolchains")], ROOT, "toolchain-extract")
    env = os.environ.copy()
    env["PATH"] = str(TOOLCHAIN / "bin") + os.pathsep + env["PATH"]
    run([str(TOOLCHAIN / "bin/lean"), "--version"], LIBRARY, "lean-version", env)
    run([str(TOOLCHAIN / "bin/lake"), "--version"], LIBRARY, "lake-version", env)
    modules = (OUT / "mathlib-roots.txt").read_text().split()
    run([str(TOOLCHAIN / "bin/lake"), "exe", "cache", "get", *modules],
        LIBRARY, "mathlib-cache-get", env)
    run([str(TOOLCHAIN / "bin/lake"), "build", *TARGETS],
        LIBRARY, "library-selected-build", env)


if __name__ == "__main__":
    main()
