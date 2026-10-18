# Codex execution-slot review

Verdict: **PASS for the reviewed slot change, after the branch-binding fix.** No unresolved blocking finding was identified. This is an internal code review, not mathematical or Claude reciprocal acceptance, and it does not authorize service deployment.

The reviewer previously contributed baseline orchestrator hardening. The new slot implementation was written by root; this review checks that change and its interaction with the existing launch/lease paths. No target code, test, configuration, branch, or service was modified by the reviewer. All review artifacts are in this directory. No Git command, real model invocation, GUI, or authentication change was performed.

## Locked final inputs

| File | SHA-256 |
|---|---|
| `tools/proof_orchestrator/core.py` | `aaffd6d543d91ddd2ed23935869c369f9e491dd7ea0a6feb04af9604f986ee75` |
| `tests/test_worker_slots.py` | `66c51deb5b53256366e05c7bf9be611fe1501cb85550cab57d696dce789c4a32` |
| `tests/test_worker_recovery.py` | `ac8cc0ac21a0397146865d6186f770c2774ec7e956fef9f2db48b9f8a4df27ce` |

`FINAL_SOURCE_SNAPSHOT.json` also fixes the read-only `workers.py` and `tools/orchestrate.py` context. `SOURCE_SNAPSHOT.json` preserves the first, superseded input hashes. The author subsequently restored the default three-argument `prepare_worktree` call, added branch binding, and distinguished transient local CLI probe errors from authentication failure. The first 20-test run is preserved in `pass-001/`. The pre-freeze hash check caught a subsequent author change adding status-only slot display; it correctly refused to freeze stale hashes. That display change was read, then all 20 tests reran against the final hashes above, unchanged before and after execution.

## Checks and resolved finding

1. `core.py:178–197`: secondary slots can override only worktree and branch. They inherit the primary Codex model, environment and permissions, and remain agent `codex`. Duplicate/invalid slot identifiers are rejected.
2. `core.py:383–423`: preflight requires distinct resolved worker paths, the same Git common directory and configured branch. Free-slot allocation treats a legacy lease without `worker_slot` as occupying the primary slot. Daily-call limits remain keyed by the engineer role, not the slot.
3. `core.py:491–526`: launch rejects a duplicate task lease, concurrent overlapping proof scope and excess global concurrency. The scheduler persists the role, slot, branch, directory, starting commit and candidate before spawning. The ordinary CLI dispatch holds the existing scheduler lock. The durable pause checks remain in the launch path.
4. `core.py:734–780`: the runner matches its active persisted lease, validates the selected slot/directory and new lease's branch, and takes a slot-specific lifetime lock. It rechecks state after acquiring that lock. `workers.py:85–131` separately validates actual linked-worktree metadata and the configured branch before constructing a Codex proof command. Review/diagnostic commands remain read-only; review acceptance still requires the opposite engineer role in `complete_jobs`, never a `codex-2` reviewer identity.
5. **Resolved branch issue:** the first inspected lease stored slot/cwd but no branch. Reconfiguring the same slot's branch and checkout while that lease survived could make its runner use the new configuration. Reported to root during review; root added `worker_branch` at lease creation, active-lease equality and configuration comparison. The independent negative probe now rejects this restart. Historical leases lacking that field retain backward compatibility; their historical branch cannot be reconstructed from an absent field. They must be drained before reconfiguring their worktree/branch.
6. `core.py:757–764`: `cli_help_failed`, `cli_probe_failed` and `auth_status_timeout` produce `local_probe_error`, not authentication loss. This follows the bounded retry path without starting a model; genuine authentication failure still pauses the role. The help-failure regression test passes.

## Actual execution evidence

`run_review.py` ran and recorded these completed commands:

- 8 final `test_worker_slots.py` tests: PASS.
- 4 final `test_worker_recovery.py` tests: PASS.
- 8 independently written `probe_slots.py` tests: PASS.

Total: **20 tests passed**, no skips. Logs and exit codes are recorded in `verification.json` and the three `.log` files. The independent probes use real `fcntl.flock` with independent file descriptors and the real proof-command/profile builder against synthetic linked-worktree metadata. They cover same-slot exclusion, primary/secondary independence, missing-slot legacy execution, disk/state slot mismatch, actual branch mismatch, configured branch retargeting, removed-slot restart and state mutation at the lock boundary. Capability probing and model process execution are mocked; no Git command is required to construct the synthetic metadata.

This review did not rerun the full project suite, launch simultaneous subscription workers, exercise OS process death/reboot, or validate any new Lean theorem. Root owns the full-suite result and deployment. A missing completion receipt keeps its lease occupied and requires the existing explicit process-identity recovery; a timeout does not silently release the worktree. The Python source review and tests support the stated slot guarantees under the existing trusted local configuration and runtime-state assumptions.
