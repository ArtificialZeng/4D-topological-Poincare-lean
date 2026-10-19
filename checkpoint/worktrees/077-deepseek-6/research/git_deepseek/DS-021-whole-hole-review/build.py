#!/usr/bin/env python3
"""Independent DS-021 fresh whole-source compile against the recorded joint prefix.
Compiles the four refreshed whole-hole prerequisites, DeepSeek DS016, the three
author-frozen new sources, and the independent nonvacuity consumer. Records exact
commands, exits, diagnostics, source and native-family hashes."""
import hashlib, json, os, subprocess, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parent
WT = ROOT.parents[2]
LEAN = "/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean"
PEER = Path("/Users/zeng/Lean4D-worktrees/codex/research/git_codex/original_center_ray_family_peer/evidence/objects")
JOINT = Path("/Users/zeng/Lean4D-worktrees/codex/research/git_codex/radial_family_joint_bank/fresh_gate_02/objects")
SRC = ROOT / "sources"
OBJ = ROOT / "objects"
EVID = ROOT / "evidence"

MODULES = [
    ("DifferentialGeometry.Topology.ClosedBall.RadialCompression",
     "DifferentialGeometry/Topology/ClosedBall/RadialCompression.lean",
     "REFRESHED_WHOLEHOLE_PREREQUISITE"),
    ("DifferentialGeometry.Topology.Homeomorph.CompactSupportExtension",
     "DifferentialGeometry/Topology/Homeomorph/CompactSupportExtension.lean",
     "REFRESHED_WHOLEHOLE_PREREQUISITE"),
    ("LocalOriginalBallCompression", "LocalOriginalBallCompression.lean",
     "REFRESHED_WHOLEHOLE_PREREQUISITE"),
    ("OriginalHoleFamilyCompression", "OriginalHoleFamilyCompression.lean",
     "REFRESHED_WHOLEHOLE_PREREQUISITE"),
    ("PushOffConjugation", "PushOffConjugation.lean",
     "DEEPSEEK_DS016_SOURCE_COMMIT_707d1db"),
    ("OriginalHoleCenterConfiguration", "OriginalHoleCenterConfiguration.lean",
     "AUTHOR_FROZEN_NEW3"),
    ("OriginalHoleFamilyFitting", "OriginalHoleFamilyFitting.lean",
     "AUTHOR_FROZEN_NEW3"),
    ("WholeOriginalHolesPushOff", "WholeOriginalHolesPushOff.lean",
     "AUTHOR_FROZEN_NEW3"),
    ("WholeHoleReviewConsumer", "WholeHoleReviewConsumer.lean",
     "INDEPENDENT_NONVACUITY_CONSUMER"),
]

def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def native_family(base):
    """Hashes the exact native family siblings Lean may emit for one module."""
    out = {}
    for suf in ("", ".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig"):
        q = Path(str(base) + suf) if suf else Path(base)
        if q.is_file():
            out[str(q.relative_to(ROOT))] = {"sha256": sha(q), "bytes": q.stat().st_size}
    return out

def main():
    EVID.mkdir(parents=True, exist_ok=True)
    (EVID / "logs").mkdir(exist_ok=True)
    env = os.environ.copy()
    env.pop("LEAN_SYSROOT", None); env.pop("LEAN_SRC_PATH", None)
    env["LEAN_PATH"] = ":".join([str(OBJ), str(PEER), str(JOINT)])
    version = subprocess.check_output([LEAN, "--version"], text=True, env=env).strip()
    tool_sha = sha(LEAN)
    before = {}
    for m, rel, role in MODULES:
        p = SRC / rel
        if p.exists():
            before[str(p.relative_to(ROOT))] = {"sha256": sha(p), "bytes": p.stat().st_size,
                                                "lines": len(p.read_text().splitlines()), "module": m, "role": role}
    runs = []
    for m, rel, role in MODULES:
        p = SRC / rel
        base = OBJ / m
        base.parent.mkdir(parents=True, exist_ok=True)
        cmd = [LEAN, "-DautoImplicit=false", "-DmaxHeartbeats=8000000",
               "--root=" + str(SRC), str(p), "-o", str(base) + ".olean"]
        t0 = time.time()
        pr = subprocess.run(cmd, cwd=str(SRC), env=env, text=True, capture_output=True)
        dt = time.time() - t0
        log = pr.stdout + pr.stderr
        (EVID / "logs" / (m + ".log")).write_text(log)
        rec = {"module": m, "role": role, "source": str(p.relative_to(ROOT)),
               "source_sha256": sha(p), "command": cmd, "cwd": str(SRC),
               "exit_code": pr.returncode, "seconds": round(dt, 3),
               "diagnostics": log, "diagnostics_sha256": hashlib.sha256(log.encode()).hexdigest(),
               "native_family": native_family(base)}
        runs.append(rec)
        print(f"{m}: exit={pr.returncode} secs={dt:.2f} diag={log[:200]!r}", flush=True)
        if pr.returncode != 0 or "sorry" in log or "sorryAx" in log:
            (EVID / "compile-runs.json").write_text(json.dumps(
                {"status": "COMPILE_FAILED", "tool": LEAN, "tool_sha256": tool_sha,
                 "version": version, "LEAN_PATH": env["LEAN_PATH"], "sources_before": before,
                 "runs": runs}, indent=2) + "\n")
            print("FAILED", file=sys.stderr)
            sys.exit(1)
        if sha(p) != rec["source_sha256"]:
            raise SystemExit("source changed during compile: " + str(p))
    after = {str((SRC / rel).relative_to(ROOT)): {"sha256": sha(SRC / rel), "bytes": (SRC / rel).stat().st_size}
             for _, rel, _ in MODULES}
    status = "PASS"
    for k, v in before.items():
        if after[k]["sha256"] != v["sha256"]:
            status = "SOURCE_CHANGED"
    report = {"status": status, "scope": "DS-021 independent whole-hole review",
              "tool": LEAN, "tool_sha256": tool_sha, "version": version,
              "LEAN_PATH": env["LEAN_PATH"],
              "dependency_prefix": {"peer_objects": str(PEER), "joint_objects": str(JOINT),
                                    "joint_freeze_sha256": sha(JOINT.parent / "FINAL_FREEZE.json"),
                                    "peer_freeze_sha256": sha(PEER.parent.parent / "FINAL_REVIEW_FREEZE.json")},
              "sources_before": before, "runs": runs, "sources_after": after,
              "source_hashes_stable": status == "PASS",
              "all_exit_zero": all(r["exit_code"] == 0 for r in runs),
              "zero_diagnostics": all(r["diagnostics"] == "" for r in runs)}
    (EVID / "compile-runs.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({"status": status, "runs": len(runs), "zero_diagnostics": report["zero_diagnostics"]}))
    sys.exit(0 if status == "PASS" else 1)

if __name__ == "__main__":
    main()
