"""Freeze the actual completed independent software review; no Git operations."""
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path

W = Path(__file__).resolve().parent
ROOT = W.parents[2]
read = lambda path: json.loads(Path(path).read_text())
sha = lambda path: hashlib.sha256(Path(path).read_bytes()).hexdigest()
save = lambda path, data: Path(path).write_text(json.dumps(data, indent=2) + "\n")
v = read(W / "verification.json")
assert v["status"] == "CODEX_INTERNAL_NONAUTHOR_WORKER_REUSE_REVISION2_SAFETY_PASS"
assert not (W / "FINAL_REVIEW_FREEZE.json").exists(), "No rewriting final evidence"
before = read(W / "evidence/final-review-gate/hashes-before.json")
after = read(W / "evidence/final-review-gate/hashes-after.json")
assert before == after
for path, expected in after.items():
    assert sha(path) == expected, ("Final evidence input drift", path)
old = read(W / "evidence/hidden-index-wip-probe/observations.json")
old_ff = read(W / "evidence/fast-forward-hidden-wip-probe/observations.json")
assert old["manual_wip_lost_in_any_case"] is True
assert old_ff["manual_wip_lost_in_any_case"] is False
assert all(row["source_sha256"] == v["source_sha256"] for row in [read(W / "evidence/independent-negatives-revision-2/verification.json")])
root_tests, core_tests, extra = v["root_suite_tests"], v["internal_core_suite_tests"], v["reviewer_added_test_methods"]
run_times = {row["label"]: row["seconds"] for row in v["runs"]}
neg = read(W / "evidence/independent-negatives-revision-2/verification.json")
report = f"""# ORCH-WORKER-REUSE independent software review

Revision 2 PASS. No unresolved blocker was found in the frozen revised patch.
This is an internal Codex non-author review of the new reuse patch; the reviewer
previously authored parts of the older scheduler hardening. Root acceptance and
deployment are separate. Production source/test were read and tested without
editing them.

Frozen source identities:
- core.py: `{v['source_sha256']['tools/proof_orchestrator/core.py']}`
- test_worker_reuse.py: `{v['source_sha256']['tests/test_worker_reuse.py']}`
- Author revision-2 FINAL_FREEZE: `{v['author_final_sha256']}`

The first frozen revision was independently rejected after an actual data-loss
probe: under Git 2.39.5, assume-unchanged tracked WIP was replaced by the old HEAD
blob during both replacement and deletion reuse attempts, despite failed merge
and unchanged HEAD/index. Both skip-worktree reuse cases preserved their bytes;
all four old fast-forward cases also preserved them. Raw before/after files,
commands/errors, hashes and original source copies remain under evidence/.
FINDING_HIDDEN_TRACKED_WIP.md records this precise distinction.

Revision 2 checks every changed tracked leaf, including deletions, against raw
HEAD bytes and executable mode before merge, rejecting missing/nonregular paths
and unsafe parents. The same guard protects fast-forward. No clean/smudge filter
can excuse raw differences. The retained-metadata exception remains restricted
to literal same-owner, exact-ID, scoped, hash-bound MERGED/ready submission JSON;
no broad coord exemption or proof acceptance bypass was introduced. Preview-tree,
branch/repository identity, same-slot lifetime lock, repeated durable pause and
pinned-head checks, conflict refusal and both-history postconditions remain.
SEMANTIC_REVIEW.md gives the complete source-level assessment.

Actual independent runs, all with zero skips:
- Full root suite: {root_tests} methods, exit 0,
  {run_times['independent-complete-root-suite']:.3f} seconds.
- Orchestrator core suite: {core_tests} methods, exit 0,
  {run_times['independent-orchestrator-core-suite']:.3f} seconds.
- Reviewer-added suite: {extra} methods, exit 0, {neg['seconds']:.3f} seconds.
  It includes twelve physical-preservation subcases across both merge routes,
  both hidden index flags, replacement/deletion, hidden executable mode and
  missing leaves. All reject before a native merge and preserve actual bytes,
  modes, HEAD and index. Additional probes cover dependency/receipt tampering,
  unrelated accepted history, exact task/path binding, pause during preview and
  physical scan, ignored parents/symlinks, and preserving unrelated caches.

All {v['author_frozen_artifact_count']} author frozen artifacts and
{v['tracked_hash_count']} tracked source/test/record/compiler hashes matched
before and after final suites. Python 3.9 AST checks passed. Two unsuccessful
reviewer harness/fixture attempts are preserved: missing import root before any
test ran, and a deliberately executable packet whose fixture originally changed
only index mode and was correctly refused as dirty. Only reviewer fixtures were
corrected; production bytes remained fixed. The successful 12-method run is
reused by exact hashes, not represented as another invocation.

All mutating Git/state operations were confined to disposable software fixtures
under this peer directory. Synthetic seals are not mathematical receipts. The
full suite's existing official Lean fixture is software regression coverage,
not a new mathematical gate. No actual auto/codex reconciliation, shared Git/ref
or task-state mutation, service/config/account operation, model/Claude call,
deployment or mathematical milestone occurred. Preservation assumes cooperative
scheduler/lifetime locking; no OS transaction against arbitrary external writers
is claimed. The raw-byte comparison is intentionally conservative for filtered
or otherwise transformed tracked worktrees.
"""
(W / "REPORT.md").write_text(report)
(W / "HANDOFF.md").write_text(f"""# Frozen software review handoff

Scope: ORCH-WORKER-REUSE revision 2, internal Codex non-author review.
Result: PASS for the exact sources in SOURCE_FREEZE.json; deployment and root
acceptance remain separate. See REPORT.md, SEMANTIC_REVIEW.md, verification.json
and FINAL_REVIEW_FREEZE.json. The original first revision is rejected and retained
as historical evidence; do not deploy its earlier author PASS.

Completed actual independent suites: root {root_tests}, internal core {core_tests},
reviewer {extra}; zero skips. The reviewer made no production changes. All Git
mutations were disposable fixtures. This review closes no mathematical claim.
""")
save(W / "SOURCE_FREEZE.json", {"schema": "worker-reuse-peer/source-freeze/v1",
    "sources": v["source_sha256"], "author_final": v["author_final"],
    "author_final_sha256": v["author_final_sha256"],
    "prior_frozen_revision": "INDEPENDENTLY_REJECTED_HIDDEN_WIP_DATA_LOSS",
    "reviewer_production_edits": False, "root_acceptance": "NOT_CLAIMED"})
files = {}
for path in sorted(W.rglob("*")):
    assert not path.is_symlink(), ("Unexpected review artifact symlink", str(path))
    if path.is_file() and path.name != "FINAL_REVIEW_FREEZE.json":
        files[str(path.relative_to(ROOT))] = sha(path)
freeze = {"schema": "worker-reuse-peer/final-review-freeze/v1",
    "status": v["status"], "recorded_utc": datetime.now(timezone.utc).isoformat(),
    "role": "internal Codex nonauthor software review; reviewer authored some old baseline primitives",
    "root_accepted": False, "deployed": False, "mathematical_milestone": False,
    "artifacts": files, "count": len(files), "sources": v["source_sha256"]}
save(W / "FINAL_REVIEW_FREEZE.json", freeze)
for path, expected in files.items():
    assert sha(ROOT / path) == expected, ("Artifact changed while freezing", path)
print(json.dumps({"status": v["status"], "frozen_artifacts": len(files),
    "verification_sha256": sha(W / "verification.json"),
    "report_sha256": sha(W / "REPORT.md"),
    "final_sha256": sha(W / "FINAL_REVIEW_FREEZE.json")}, indent=2), flush=True)
