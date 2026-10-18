# Bounded orchestrator source audit — 2026-10-18

Scope: the integration worktree's `docs/ORCHESTRATOR.md`, `tools/orchestrate.py`,
`tools/proof_orchestrator/{core,validation,workers}.py`, and their four test files.
This is a Codex internal source audit, not Claude reciprocal review or human approval.
The reviewer wrote the worker adapter earlier; its review here is not independent authorship review.
No model, Claude session, authentication command, launchd operation or Git command was run for this
audit. Tests were read, not rerun. Two minimal reproductions used in-memory task/environment data;
no real credential values were read or printed. No mathematical source was changed.

## Three material defects at this snapshot

1. **Registration could import trusted states.** `core.Engine.add_task` accepted every member of
   `STATES`, including `MERGED` and `PEER_REVIEWED`, and only checked prerequisites for `READY`.
   A minimal actual `Engine.__new__`/`add_task` reproduction registered a `MERGED` task without any
   kernel receipt; `ready` then accepted it as a dependency. This is an administrative registration
   boundary defect, not evidence of a forged live milestone. Restrict registration to unaccepted
   states and reject imported review/validation/merge certificates; trusted historical migration
   must have a separate checked path.
2. **The independent compiler inherited API credentials.** `validation._env` stripped `GIT_*`, but
   retained API/provider variables, unlike the worker environment. A synthetic mapping containing
   dummy `OPENAI_API_KEY` and `ANTHROPIC_AUTH_TOKEN` retained both after the same filter. Candidate
   Lean metaprogram I/O consequently received coordinator credentials. No actual leak or billing
   was observed. Strip these variables at the verifier subprocess boundary too. Environment
   stripping alone is not an OS credential sandbox; the documented local trust boundary remains.
3. **A pause arriving during a gate could permit another launch.** A busy `pause` command first
   wrote `pause-request`, then failed to take the scheduler lock. The owning tick checked that file
   only at entry, could finish a long gate with `enabled=True`, and then dispatch another model job.
   The external claim path also checked only the old state. Recheck durable stop intent at every
   claim/launch boundary; already leased jobs may drain.

These findings were sent to root/proper_joint_review for repair. This report freezes the observed
version; a subsequent repair requires its own test/receipt and is not presumed here.

## Implemented, with explicit limits

- The ordinary execution path dispatches submissions to the other owner and binds review to the
  immutable candidate SHA. Independent fresh candidate and assembled-union gates precede merge.
  Sources, reader, tools, logs, native owned declarations (including private/generated), safety
  flags and transitive standard axioms are checked. Inherited historical dependencies are not a
  fresh rebuild or complete L3 closure. Registration defect 1 was a separate bypass of this path.
- Scheduler and worker lifetime locks limit concurrency to two jobs and one per engineer. Proof
  write-scope conflicts are excluded. Dirty/diverged worktrees are preserved or diagnosed, without
  reset/clean. Persisted leases precede spawning in this snapshot. A dead worker without a receipt
  can retain a lease pending diagnosis; this conservative stop is not automatic recovery.
- Worker CLI environments strip API/provider variables, use explicit models/restricted permissions,
  and pause on auth/model/quota/permission failures. Subscription authentication does not itself
  prove model access. Output is bounded and drained/flushed, with process-group wall-time limits.
  These are invocation/time limits, not a universal token-cost bound.
- Idle ticks perform no model call. Automatic next work exists only for registered, approved,
  prerequisite-ready tasks, with bounded retries/diagnostics. The snapshot had zero active jobs,
  Codex AVAILABLE and Claude PAUSED; CL-001 was MERGED, CX-001 SUBMITTED, and the remaining precise
  prerequisite/CL-002 placeholders BLOCKED. Merging CL-001 therefore did not manufacture an approved
  CL-002 contract or import an arbitrary branch commit as a proof. Formal Git-submission intake was
  missing and is assigned as a separate implementation task.
- The release record distinguishes the actual CL-001 peer/candidate/union cycle from full dual-agent
  autonomy, human expert semantic confirmation and the original theorem, all explicitly false.
  Optional macOS notifications are OS alerts, not Claude GUI/session control. This audit operated
  neither. No claim of the full original theorem or universally available Claude CLI is warranted.

## Snapshot hashes

All paths below are relative to `/Users/zeng/Lean4D-worktrees/integration`.

| File | SHA256 |
|---|---|
| docs/ORCHESTRATOR.md | 7ebd513e166e6b3f54b3a26ece916bbd4d5fc06aa5f23495a4fe157b24e89608 |
| tools/orchestrate.py | 46a338e35e711718b1fc63034234914373878be654b3e261ce7724cdf22144b6 |
| tools/proof_orchestrator/core.py | fc34dc2157013891709160b7a7d1ef1280c1e09d0eb3ddfb159b45d77c197c0f |
| tools/proof_orchestrator/validation.py | abcd3c9acfe00ae09f95b7a0a1785aee45cff0194cddadb43daea1df02432588 |
| tools/proof_orchestrator/workers.py | 91916626520627525c8590f9a439ad2fbd105dc9968795e41e2e4ce8ccdcab2a |
| tools/proof_orchestrator/tests/test_core.py | c43fa0d5e03d264e4ddaa4d94c2bc95d404ba619f7f73b6f9423e21fe8a51ec1 |
| tools/proof_orchestrator/tests/test_scheduler.py | 96f115d217a5e98f35a8e54c9ddbd41c7a6d01497cb5b56f9fb147462fd82d37 |
| tests/test_validation.py | a56c40dff07eeb4c9b9c47404964029fc4cc687d342a9f2f01d557606a6638f8 |
| tests/test_workers.py | 195343ae279c2a3083c8946858d10e2b318e467e3979e95afb033a2cd3eedcb4 |

Conclusion: substantive bounded execution and candidate/union proof gates exist. The three concrete
boundary defects above and absent formal intake prevented an unqualified system acceptance at this
snapshot. Fixing them does not prove the outstanding mathematics or create new approved tasks.
