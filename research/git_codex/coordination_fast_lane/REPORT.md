# Compiled-candidate development fast lane

2026-10-19. Scoped implementation by corridor_peer; deployment and live registry changes remain with root.

The original development bottleneck was `core.ready`: it required sealed acceptance throughout the dependency graph and was reused for registration, retry/unblocking and proof dispatch. Every submitted task was also automatically scheduled for independent review. Existing slot, directory and external-reservation protections were already present and remain necessary.

Added only these implementation files:

- `tools/proof_orchestrator/fast_lane.py`
- `tools/proof_orchestrator/tests/test_fast_lane.py`

The new module stores exact author-compiled candidate records within the existing task or external reservation. It binds candidate/base commits, scoped source hashes against committed blobs, the recorded successful command, and its small log. Direct dependencies retain their actual commit pins; historical records cannot be overwritten by a different build record. An optional `build.inherited_commits` list represents inherited baseline versions, not acceptance and not absence of Lean imports.

`development_ready` and `dependency_pins` permit downstream development without creating `VERIFIED`, `MERGED` or acceptance receipts. Missing/failed/unbound builds, reported `sorry`, disputed versions and quarantined versions block this development path. `quarantine` propagates through recorded consumers and inherited-baseline commit lists while preserving Git history, original proof records and formal states. Running consumers are marked; their scope leases are retained until explicit release.

`claim_next` supports registered tasks and explicit external READY tasks, including DeepSeek slots in `cfg.pull_workers`. It uses existing worker availability, quotas, concurrency, scope and worktree conflicts. Pull claims are real `external_reservations` leases, not invented process jobs. Submission requires the correct claim token and dependency pins. A successful claimed build releases that lease and reaches `SUBMITTED`; it grants no mathematical acceptance. Explicit release also requires the token. All mutations require the caller's existing `Engine.lock()` and normal persistence.

Root owns the separate core/CLI hooks: development-only readiness, milestone-triggered review, job dependency pins, concrete-defect quarantine, slot accounting and command wiring. This implementation did not modify core, CLI, live state, mathematical files or Git refs, and did not start models or rerun Lean.

Validation: 18 new simulated tests passed; the existing proof-orchestrator test directory then passed all 40 tests in one regression run. Tests cover external DeepSeek tasks, old Desktop worktree locks, scope conflicts, immutable pins, log drift, failure/sorry rejection, exact-version isolation and replacement, inherited baselines, pull release and the existing scheduler lock. Fixtures use temporary state and mocked read-only Git responses.

Boundary: an author-compiled record is recorded development evidence, not independent execution attestation, a semantic review or an all-owned axiom audit. Formal acceptance remains on the unchanged strict route. Root will perform deployment, real candidate registration and real worker claiming; no live deployment is asserted here.
