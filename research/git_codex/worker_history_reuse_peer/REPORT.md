# ORCH-WORKER-REUSE independent software review

Revision 2 PASS. No unresolved blocker was found in the frozen revised patch.
This is an internal Codex non-author review of the new reuse patch; the reviewer
previously authored parts of the older scheduler hardening. Root acceptance and
deployment are separate. Production source/test were read and tested without
editing them.

Frozen source identities:
- core.py: `caedf782e201b711c62269cbac83aaec0eca615b098111900560b5fa328d790d`
- test_worker_reuse.py: `73c46b5572247fa5678414d5898875be842f6a011140543273e8af4d399222f4`
- Author revision-2 FINAL_FREEZE: `ee03a88eac058cf061589d62bfc27a948416812d71b8b924bb916b50c55059ed`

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
- Full root suite: 150 methods, exit 0,
  138.103 seconds.
- Orchestrator core suite: 22 methods, exit 0,
  0.116 seconds.
- Reviewer-added suite: 12 methods, exit 0, 21.236 seconds.
  It includes twelve physical-preservation subcases across both merge routes,
  both hidden index flags, replacement/deletion, hidden executable mode and
  missing leaves. All reject before a native merge and preserve actual bytes,
  modes, HEAD and index. Additional probes cover dependency/receipt tampering,
  unrelated accepted history, exact task/path binding, pause during preview and
  physical scan, ignored parents/symlinks, and preserving unrelated caches.

All 30 author frozen artifacts and
53 tracked source/test/record/compiler hashes matched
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
