# Proposed bounded repair to the successor wait

**READ_ONLY_TESTS_PASS; PROPOSAL_NOT_INSTALLED.** The existing Engine already supplies level-based READY selection and exclusive claims. No duplicate scheduler, queue or daemon is needed. The minimal proposed change is to check the exact coordinator-designated successor in shared state before baselining the existing Git watcher, recheck after baselining, and recheck after either a Git wake or the existing bounded timeout.

No persisted watcher script was located in the narrow project paths checked. Root reports an actual author-owned background Git watch command in the observed UI history, but no script path is known. Ephemeral history, home and tmp directories were not searched. Consequently this is a demonstrated ordering risk with a proposed protocol repair, **not a claim that a particular inspected watcher implementation is defective**. Root will choose any integration; nothing was activated here.

## What the existing system already provides

- [fast_lane.claim_next](/Users/zeng/Lean4D-worktrees/integration/tools/proof_orchestrator/fast_lane.py:311) immediately reads registered READY/BLOCKED-with-unblock candidates, checks approved development prerequisites and dispatch policy, protects task/scope/slot/worktree exclusivity and creates a real claim in the existing state. It does not wait for a Git delta. Its dependency resolver at lines 116–177 checks exact author-compiled versions and recursive holds; no new verifier is proposed.
- [Engine.task_dispatch_allowed](/Users/zeng/Lean4D-worktrees/integration/tools/proof_orchestrator/core.py:456) rejects active obligation/scope/task reservations. [proof_queue.py](/Users/zeng/Lean4D-worktrees/integration/tools/proof_queue.py:32) uses the same Engine lock and state; there is one authoritative queue.
- Existing `claim_next` has no exact-task/packet argument. Therefore calling it indiscriminately does not establish that a particular designated successor was claimed. Also, its inspected automatic Claude worktree is `auto-claude`, rather than the active original-session `claude` worktree. This report does not repurpose that slot or launch a model CLI.
- `Engine.__init__` calls Git and prepares a runtime directory; `proof_queue.py` saves even after its status branch. The read-only test deliberately imports neither Engine nor the queue CLI and calls neither of them.

The earlier policy already allows fixed author-compiled dependencies without a routine review wait. This proposal preserves that distinction; it does not upgrade SUBMITTED proofs to accepted mathematics.

## The precise missed-event risk

If a successor is already READY when the author finishes, baselining Git first and then only waiting for *later* commits can absorb the dispatch into the baseline. A future commit may never arrive. Reading shared state first detects that prequeued task immediately. A second read after baselining handles an update during baseline acquisition. The existing bounded timeout handles registration after the last Git notification. Git provides wake-up hints; shared state provides task facts.

Use [PROTOCOL.md](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/claude_successor_watch_repair/PROTOCOL.md) as the minimal author continuation instruction. There is no need for a second monitoring system.

## Exact-task advisory helper and limits

[exact_successor_check.py](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/claude_successor_watch_repair/exact_successor_check.py) reads the shared JSON file directly. It requires an explicit exact task ID and full packet SHA and matches both against the unique canonical shared-state record. These arguments constrain a coordinator's designated query; the helper cannot infer the intended successor from the state if no designation exists. It never falls back to another historical READY task or treats the stale human CURRENT_DISPATCH table as current authority.

It rejects current-packet mismatches, unapproved/missing contracts, short source pins, missing exact task-dependency pins, active claims/jobs/overlapping scopes and explicit development holds. Existing CLAIMED/IN_PROGRESS returns `ALREADY_ACTIVE`, preserving the current author. SUBMITTED predecessor review status does not create an engineer-wide lock. Wildcard scopes are conservatively reduced to their enclosing static directory; final overlap/readiness checks remain with the Engine.

`READY_RECHECK_EXISTING_CLAIM` is only an advisory fact that the designated record is already READY with pinned input identities. It explicitly reports `dependency_build_validity_checked=false` and requires the existing atomic claim/resolver checks. It neither establishes source/blob membership nor revalidates builds, acquires a lease, resolves an ambiguous registry, changes a pause flag or starts work. A concurrent state change is reported as `STATE_CHANGED_RETRY`. This avoids turning a read-only hint into an activation certificate.

## Actual safe tests and current state

Twelve deterministic tests passed, including prequeued READY without a new Git event, historical READY not substituted, stale dispatch rejection, existing author preservation, overlapping writer/lease/job exclusion, full dependency pins, ambiguous records, holds, and review-pending predecessor continuation. Every synthetic test also checks that its input state is unchanged and no claim/activation/model-call is reported.

The live test read the existing Engine state once and checked only the exact `CL-NATIVE-PBALL-NONZERO` task with packet `27acf6192655939a079b8d7f24de08bf0b8d48a5`. Result: **ALREADY_ACTIVE**, with actual ACK `de91412179cd8b42060dfbfa6d2561ec9a7b0d1a` present in shared state. This corroborates an already registered current author; it does not infer current UI execution or new proof progress. The correct action is to preserve that author, not start a watcher or a duplicate writer.

The shared-state SHA before and after this bounded test was identical: `ca4c948bc6bf94622e9b6a45992c5f5de5eb30ae6436b3fd2cc4f1e7cdc6d4e1`, as of `2026-10-21T13:36:16.762594+00:00`. This is a historical observation, not a promise that the coordinator's live state stays frozen. [TEST_RECEIPT.json](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/claude_successor_watch_repair/TEST_RECEIPT.json) and [TEST_LOG.txt](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/claude_successor_watch_repair/TEST_LOG.txt) preserve the actual results.

Only this new proposal directory was written. No existing runtime/tool/state/UI or mathematical source was edited; no Engine construction, Git command, model/worker CLI, service installation, automation, permission change or bogus activation occurred. This is administrative ordering work only; it advances no mathematical theorem. The original theorem remains incomplete.
