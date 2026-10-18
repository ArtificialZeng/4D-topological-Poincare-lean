# Worker recovery / isolated assembly followup review

**PASS on the final locked bytes.** No unresolved blocking finding was identified in the two changes. Root authored these deltas; the reviewer previously contributed some baseline core/validation hardening, so this is a review of the new deltas and their boundary interactions, not a claim of wholly independent authorship for the entire orchestrator. No production source, Git reference, service, worker process, or authentication state was modified by this review. No real model was invoked. Synthetic Git writes and synthetic child-process tests were confined to disposable fixtures.

Final SHA-256:

- `tools/proof_orchestrator/core.py`: `873d04f53f02f6663405e0bcc6cd8dfdaf7ebff55dd622dadf973eb09807e632`.
- `tools/proof_orchestrator/validation.py`: `6cba646cca7a3bda3946f261fc43fa2ba56d2a930393c8f9e22b9c71406b4c2c`.

All source/context/test hashes were unchanged across the recorded run. `FINAL_SOURCE_SNAPSHOT.json` fixes all seven inputs. This report is internal code-review evidence; it is not root acceptance, deployment authorization, a model entitlement probe or mathematical theorem acceptance.

## Lease/PID change

`launch` writes the durable lease before spawning, then publishes the runner PID. The previous full active/current equality could reject a legitimate PID addition between `run_job`'s two reads. Final `core.py:743–759` excludes **only `pid`** from both comparisons. The first read compares every other on-disk lease field to the persisted active record; the second compares every other active/current field after the slot lifetime lock. Slot/cwd/branch/output-path checks and expiry/completion/transport guards remain in place.

During source inspection, the reviewer identified that the original first-read field list omitted deadline/created/recovery metadata. Root fixed it before the final test run by using the same whole-record-without-PID equality there. The review did not execute an old-version exploit or change production code. The final negative probes now show rejection before any capability/model execution when any one of13 non-PID fields differs at the first read, including a persisted expired deadline paired with a future disk deadline. The same13 mutations at the lock boundary are rejected. Conversely, new and legacy missing-slot leases start normally when PID alone appears/changes across both reads. These are26 negative mutation subcases and2 PID compatibility subcases.

## Identical newly-added contract exception

Final `validation.py:613–689` first binds exact candidate/base commits, checks ancestry and a clean integration worktree, then creates a detached isolated probe. A path is omitted from the patch only if it is under `coord/tasks/`, ends in `.md`, did not exist at base, is a plain nonexecutable `100644` blob in the candidate, and has the **same full tree entry** at integration HEAD. The exception records the exact path/blob. It cannot omit a changed existing contract, differently-valued contract, executable/symlink entry, another directory's Markdown, or any Lean source. At least one unapplied path and a nonempty patch must remain.

Remaining paths are selected literally, applied with `--check --index` and then `--index` only inside the detached fixture worktree. The assembled commit is an unreferenced `commit-tree` child of the captured integration HEAD. Integration is not advanced by the probe. Candidate proof validation remains upstream; the probe itself is not an acceptance receipt.

Independent fixture tests confirm that eligible identical contract metadata does not hide a real Lean conflict, a modified contract is not omitted even if HEAD already matches its new bytes, executable contracts and sibling-directory Markdown do not use the exception, and identical metadata alone is refused as having no unapplied content. Existing tests additionally check identical added Lean source is never omitted and conflicting integration HEAD/index/files remain intact.

## Mandatory assembled gate

`core.py:669–680` still runs `run_lean_gate` on the exact assembled commit, with a new task copy and the captured integration HEAD as base. It checks the persisted bound union receipt, then rechecks clean/unchanged integration before the separate fast-forward. No branch of the metadata exception skips these steps. Independent control-flow probes verify that a successful assembly probe followed by either a failed union gate or an unbound PASS union dictionary leaves the task BLOCKED and issues no merge. Existing validation tests verify that a candidate receipt cannot be reused as the assembled receipt.

## Actual tests and limits

`run_review.py` completed all recorded commands:

- Worker/recovery/slot suite:31 tests PASS.
- Validation suite:27 tests PASS, including the available pinned Lean smoke test.
- Independent probes:9 tests PASS, including the mutation/PID/union subcases described above.

**67 tests passed, zero skips.** Python3.9 AST parsing also passed for all seven target/context/test inputs and the independent probes. Exact commands, timings, logs, hashes and exit codes are in `verification.json` and `workers.log`, `validation.log`, `independent.log`. Fake Lean is used by fixture security tests; only the expressly named existing smoke test uses the pinned real Lean toolchain. None of this upgrades a mathematical proof receipt.

Live scheduler recovery, real subscription-model execution and production merging/deployment were not performed. Existing trusted-local-config/control-store assumptions and the separate accepted-candidate/assembled-kernel gates remain required. A synthetic helper returning PASS cannot authorize integration without those actual boundaries.
