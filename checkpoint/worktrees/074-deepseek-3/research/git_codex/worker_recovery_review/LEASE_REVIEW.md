# Worker recovery: shared leases versus the legacy Claude routine

Read-only review, 2026-10-18 (process snapshot about 04:41 UTC). No authentication
probe, model request, GUI/session operation, permission change, Git write, worker
launch/stop, or modification to another worktree was performed. The only new
file is this report. CLI authentication recovery belongs to root.

## Conclusion

The shared scheduler prevents duplicate **cooperating** CLI/Desktop claims.
The existing Claude routine instruction is a separate logical queue and does
not participate in that lease. Restoring CLI access alone therefore does not
establish duplicate-free operation across both protocols. Publishing the
existing opt-out marker can suppress later cooperative legacy runs; it cannot
prove that an earlier run has stopped.

## What the shared protocol actually guarantees

- Both configs resolve `root` to the integration worktree. `Engine.runtime`
  resolves to the same repository common Git directory's `proof-orchestrator`;
  scheduler.lock is shared, and state is reloaded after locking. See
  [core.py](/Users/zeng/Lean4D-worktrees/integration/tools/proof_orchestrator/core.py:174)
  and [lock](/Users/zeng/Lean4D-worktrees/integration/tools/proof_orchestrator/core.py:253).
  The codex worktree's older committed state file is not a second live registry
  under those configs. At the read snapshot integration was paused, jobs empty;
  its copied codex state said enabled, which must not be used as live status.
- [desktop-claim](/Users/zeng/Lean4D-worktrees/integration/tools/orchestrate.py:85)
  runs under that scheduler lock. It checks the worker busy table, total
  concurrency, durable pause, daily quota, dependency readiness, and overlapping
  proof paths; it persists one job and a random lease token before returning.
  CLI [launch](/Users/zeng/Lean4D-worktrees/integration/tools/proof_orchestrator/core.py:438)
  uses the same jobs table and persists its job before spawning. Two normal
  concurrent claims cannot both acquire the Claude slot.
- [desktop-complete](/Users/zeng/Lean4D-worktrees/integration/tools/orchestrate.py:114)
  requires the current job/token and delegates semantic/result processing to
  the shared core. A completed/deleted lease cannot be replayed as a new claim.
- CLI [run_job](/Users/zeng/Lean4D-worktrees/integration/tools/proof_orchestrator/core.py:674)
  additionally holds `claude.lock` over the child lifetime. Desktop pull itself
  does **not** hold that OS lock. Its protection is the durable job row.
- An overdue missing result is reported but the job is retained
  ([complete_jobs](/Users/zeng/Lean4D-worktrees/integration/tools/proof_orchestrator/core.py:489)).
  This safely avoids blindly reassigning potentially running work. It can stall
  until a real recovery decision. A Desktop run is not forcibly timed out by
  this protocol; its deadline is not a confirmed process termination.

## The separate Claude queue is real as an instruction file

The actual local file exists:
[SKILL.md](/Users/zeng/.claude/scheduled-tasks/poincare4d-claude-worker/SKILL.md),
SHA256 `d8badeba941170637f96c2aa40b3ad9155839b07f8aa190137cb2ec1f484c037`.
The corresponding branch declaration is
`agent/claude:coord/orchestration/CLAUDE_WORKER.md`, introduced in commit
`2859900bf5d4b387d04a714fff90378dccb310d5`.

That instruction uses `agent/claude` (not `auto/claude`), merges integration,
looks for missing CX review files, and picks CL tasks from Markdown statuses
`proposed/active/development`. It never calls desktop-claim/complete, never
acquires the shared worker lock, and never creates a shared job row. Its guards
are a recent interactive timestamp and a `claude-cli-active` marker. The
orchestrator source contains no reader/writer for either legacy guard name.
Thus shared jobs cannot exclude this routine and it can duplicate the same
logical task/review, even though the two physical worktrees are different.

This establishes an independent **instruction/selection protocol**. It does
not establish that the app currently has the routine enabled, its exact live
schedule, or that a run is now executing. No Desktop/session inspection was
performed. No independent authoritative `coord/queue.json` was found in the
examined branch paths; the competing queue here is the prose scanning itself.

## Exact existing marker semantics and current observation

STEP 0(b) of the actual instruction checks, before its merge/review/proof write
steps:

1. `/Users/zeng/Lean4D-worktrees/claude/coord/orchestrator/claude-cli-active`, or
2. whether the **integration branch** has `coord/orchestrator/claude-cli-active`.

The second wording is not an explicit absolute filesystem check. An uncommitted
file only in integration's working directory may be invisible to a routine
using a Git-ref lookup; a committed marker in integration makes the stated
branch condition true. Creating such a marker is root's decision, not an action
performed by this audit. It does not alter the manual Claude session, routine
configuration, or permissions.

At the snapshot neither marker existed. The interactive guard file contained
`2026-10-18T03:52:47Z`, age about 48.19 minutes, inside its 120-minute window.
A new run obeying STEP 0(a) should already skip. The timestamp is not a held OS
lock or proof of liveness.

Read-only `ps` executable names and `lsof -d cwd` found no matching Claude/Node/
Python process whose cwd was the manual Claude worktree. Two Claude CLI children
(PIDs 12234 and 64354) had cwd in the legacy project root, not the Claude tree.
No arguments, prompts, environment, credentials or session content were read.
This snapshot neither identifies their role nor proves there is no legacy
routine: a host can use another cwd and launch short-lived per-tool children.
No process was signalled.

## Concrete defects and minimal repairs

1. **Unshared legacy selection.** For immediate recovery, publish the existing
   integration marker and keep automated work in auto/claude with new task
   scopes disjoint from CL-003/004/005/manual work. Do not label this an atomic
   lease integration. The durable fix, by the routine owner, is to replace
   independent task selection with the shared pull/complete protocol (one
   registry and nonce-bound claim), or explicitly retire that competing
   automatic selection. Preserve its work and manual session.
2. **One-time check race.** A legacy run may have passed STEP 0 before marker
   publication; it never rechecks. Marker publication also is not atomic with
   its original checks. Therefore do not infer an active-run drain or release
   its scope merely from marker existence. Shared claims and any future legacy
   wrapper must use the same atomic claim; stale leases should remain fenced
   until their holder is confirmed done. Never solve this by automatic expiry
   and duplicate reassignment.
3. **Entry-point drift.** Core/workers/validation files match between the two
   checked trees, but `tools/orchestrate.py` differs. Integration adds
   `job['start_head']`; the codex copy's desktop-claim does not. Core requires
   start_head for proof completion, so invoking the stale codex entry point can
   fail after an otherwise genuine Desktop proof. Recovery should use the
   documented absolute integration entry point, and later align the duplicate
   software copy through the normal Git process. No file was patched here.
4. **Desktop lifecycle is cooperative.** Unlike CLI run_job, Desktop has no
   enforced child wall timeout or lifetime-lock holder. Keep its durable row
   until a valid completion or an explicit fenced recovery; a deadline by
   itself is insufficient. If Desktop fallback is retained, test a simultaneous
   CLI/desktop claim, duplicate completion, crash/overdue lease, and recovery
   with a still-running holder. Existing tests exercise core lifecycle but no
   desktop-claim/complete race test was found in the scanned suites.

5. **Runner entry is not lease-fenced.** `run_job` reads retained job.json and
   takes only the agent lifetime lock; it does not verify that this job is still
   the active job row, reject an existing result, or reject desktop-pull jobs.
   Normal tick never intentionally uses it for Desktop, but manually retrying
   `run-job <desktop-job-id>` could start a CLI child alongside the Desktop
   holder, which holds no agent OS lock. Retained CLI logs incidentally prevent
   many completed-job replays; that is not an explicit lease invariant. Add an
   active-job/transport/result check before any capability/model work, and
   reject direct CLI execution of a Desktop lease. This is a source-level
   defect, not an executed concurrent-model experiment.

These repairs concern execution coordination only. A lease or successful
handoff is not mathematical acceptance; peer/kernel/dependency gates remain
separate. This report did not execute a recovery test or claim a restored
OAuth/proxy/model capability.

## Read snapshot hashes

- Both core.py: `1484f27a3dd558e94d74faef4ca519e358220fb66254fa17dcac433d891d5902`.
- Both workers.py: `8b7123c7dbe5397dda0434c3b65940ae7b343d9e655361ba6cb5d5db63dbca17`.
- Both validation.py: `aeed7fab7e2551f5140d6b33cc1c65092d1d3a435548e33a9271b58f4c437899`.
- Integration tools/orchestrate.py: `73b0d39cff6791cadc762baf92bb768ebbd8788b0d36f0cf346f457c30dbf9ef`.
- Codex tools/orchestrate.py: `c8de55f3f4a9f3f3cf8b10418a804994ac0803f7a712879f7fadcef9c61d8942`.
- Both configs: `f72c2e67926d3196da7deefd9bb75d124b9d4196c19e524523b997e01855c84c`.

State, process and marker observations are point-in-time, not frozen live-state
claims. Other owners may legitimately advance them after this read-only audit.
