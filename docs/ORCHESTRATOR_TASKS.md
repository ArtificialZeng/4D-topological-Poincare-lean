# Bounded orchestrator seed: submitted proofs, reciprocal review and blocked deep work

This document accompanies `coord/orchestrator/bootstrap-tasks.json`. It is a
**read-only audit and dispatch seed**, not an execution log or acceptance receipt.
No model was invoked, CLI process controlled, mathematical file changed, or Git
commit/merge performed in preparing it. Initial agent configuration is Codex
`AVAILABLE`, Claude `PAUSED`; the seed must not itself resume Claude.

## Exact Git snapshot

- Integration: `d9ef0c2c` at the snapshot (full SHA is in JSON).
- Codex branch: `bbfe65ced05a29ee2921cd4da4e39e3f58995d55`, CX-001 proof and author evidence.
- Claude proof: `6da36b666904073a4e7e09ded612c1d8c6348b4f`, CL-001 proof and author evidence.
- Claude branch/handoff: `1736a6e3f917cb65d58632799f9a83fcb367e141`; this separate handoff correctly references the preceding proof commit and discloses the equivalent reference pasting theorem.
- Claude route draft `3f35bff01a61c61fdedce62a71ce7e1e2d1b4f2d` is planning material, not a verified proof DAG. Do not automatically import its percentages or “closed” labels.

The JSON records each submitted `candidate_sha` and its **actual parent** as
`base_sha`, source SHA256 and exact Lean statement. Unsubmitted tasks have
`candidate_sha=null` and an exact observed base snapshot; the base is not a
proof claim. `sources` are actual repository-relative paths, with the owning
worktree separately recorded. Historical integration task text can be stale:
CX-001 still says planned/null, while its later exact proof commit is author
checked; CL-001's author state is updated on Claude's handoff branch. Neither
case supplies peer verification.

## Implementation tasks, not separate review tasks

| Task body | Owner | Initial state | What can happen next |
|---|---|---|---|
| CX-001 | codex | `SUBMITTED`, approved spec | Automatic **Claude** review of the exact candidate may begin; pending historical prerequisites forbid merge. Claude is initially paused. |
| CL-001 | claude | `SUBMITTED`, approved spec, no task dependencies | Automatic **Codex** review of the exact proof and separate1736a6e3 handoff may begin. |
| Four `PRE-CX001-*` refs | codex | `BLOCKED` | Lock migrated candidate/receipt and exact acceptance scope for initial patch, seam, two-stage and time-pasting. A preserved source or author/development claim is not VERIFIED. |
| CX-101 | codex | `BLOCKED`, approved exact spec | Wait until CX-001 and the explicitly listed pending prerequisite task refs are VERIFIED. Do not dispatch merely because the theorem statement is already precise. |
| CL-002 | claude | `BLOCKED`, `spec_approved=false` | Claude chooses and commits an exact deep §8/design producer contract, actual objects/consumer, premises and bounded path. |

There are **no independent READY review task records**. `SUBMITTED` on a proof
body is what requests review by the opposite owner. Review artifacts have their
own bounded reviewer paths in that task. A successful author build never sets
`VERIFIED`. A review result may be recorded before all prerequisites are
verified, but it does not authorize merge with BLOCKED dependencies. One writer
per worktree and reciprocal review priority are recorded in policy; this file
does not implement or launch a scheduling loop.

CL-002 is deliberately not READY. The latest1736a6e3 handoff proposes a **§6
pair-recognition assembly** from a proper pair map/Euclidean complements and
sphere hypotheses. It does not give full Lean binders for an actual §8 alpha
producer. The route draft's D8 entry is also broad. Do not silently call the
§6 proposal actual §8 shrinking, substitute beta's sphere hypotheses for alpha,
or impose the separate unconfirmed CL-101 retained-pair reservation as Claude's
chosen route. Exact statement and bounded ownership remain Claude's choice.

## What the two author receipts actually establish

**CX-001:** actual worktree source is77 lines, SHA256
`eb4b2ad71d3dda85d061ae8673f80d21ab1fd99dcf25ce67031b914ed6934b54`.
The author target compiled fresh, zero diagnostics, all10 owned constants
(1 public and9 private/generated) passed std3 and strict own safety. The same
original h and original time are preserved on one common attaching neighborhood;
epsilon=1 is handled separately and epsilon<1 uses genuine regular time pasting.
The source object came from the Codex worktree, not a legacy source fallback.
However, TwoStage/Seam are frozen development dependencies, and sample patch/
time-pasting are author checked but still lack the required peer dispositions
in this snapshot. This is not a general germ/B/S2/Poincare proof. The original
shared driver's mislabeled start-commit field was read at end; its committed
supplement records start93a156ca, endc5a1bb06 and the exact executed driver.
Original evidence remains unchanged.

**CL-001:** actual Mathlib-only source is295 lines, SHA256
`60d172cbba8e1a028118a38a173aa337da78c39b39b634b5359c2172f58629f1`.
Author fresh1/all25 passed with zero target diagnostics and std3/safety. Both
locally finite CLOSED covers and forward/inverse compatibility remain inputs;
there is a real half-line slab witness. The author correctly discloses that
`DifferentialGeometry.Topology.Homeomorph.liftClosedCover` already has an
equivalent reference result. Review the new file and possible Mathlib-only
reuse; do not count it as new actual shrinking, product structures or HC.

The JSON pins the exact receipts/hashes and detailed reviewer focus. Both
independent reviews are **NOT_RUN** here. Reviewers must compile byte-identical
candidate sources in fresh reviewer outputs with no author target-object
fallback, inspect exact statement/consumer scope, audit every owned constant,
and commit their independent verdict/evidence. Full-cache rebuild is not
required; reuse must be accurately recorded.

## Fixed environment and cache limits

Official Lean4.35.0 at `coord/LOCAL_ENVIRONMENT.json`, Lean commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; pinned Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The original readonly cache root is
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182`.
The DG path dependency is based on `fd2f07fba4c6c102ba626c59153ad98da8f0d442`
plus20 preserved compatibility modifications; a bare source checkout does not
contain the nested upstream repositories, installed compiler or cached binaries.
See `docs/LOCAL_BUILD.md` and `coord/audit/` for reconstruction provenance.

The accepted historical canonical860/19970 default Lake build is not a default
build of either new worktree. Both new results are scoped author checks, not
full worktree Lake builds. CL-001's scoped driver explicitly provides **no full
dependency-cache hash lock**. CX-001 records8 critical reused pairs and6850
reader-loader modules including audit-only Lean, not a fresh old-library proof
rebuild or complete native-cache rehash. Its JSON `environment` selects the
actual custom readonly dependency environment and documents provisional inputs.
Use the current shared driver with its exact SHA locked at review launch;
never run an old absolute-path script that would compile the legacy target
instead of the reviewer's candidate source.

## Whole-changed-Lean validator boundary

The source inventory is the actual `git diff-tree` result, not only each main
mathematical source. CL-001 lists its main source first, then the committed
`coord/milestones/CL-001/20261018T031447Z/AllOwned.lean` reader. CX-001 lists
the main source, both preserved AllOwned readers and LoaderAndSignature. The
author fresh1 receipts did not freshly compile each reader as a library module;
this new whole-changed-Lean review requirement is explicitly NOT_RUN here.

CX-001 has a genuine flat-validator collision: its031058Z and031152Z readers
are both named `AllOwned.lean`. They have identical SHA256
`21824886ad0d30c16f65b47a66672859d50be320eb5b929939e3960a69853871`.
The seed lists both and records the blocker; it does not silently drop one or
rename historical proof files. The coordinator must choose separate empty
helper output prefixes or an explicit byte-identical deduplication policy
before expecting the current flat validator to pass. The SUBMITTED candidate
remains available for semantic review, while validation/merge is still guarded.

CX-001's custom environment is a **repository-relative** candidate file path.
Author allowed paths are actual touched directories, not hyphen-ended pseudo
prefixes. The formal handoff draft is separate coordination output and is not
pretended to be part of the already-existing proof commit's touched scope.

CL-002's nonempty `theorem_statement` is explicitly a **missing-spec marker**,
not invented Lean mathematics: the current registrar requires a nonempty
string. `exact_lean_statement=null`, `spec_approved=false` and BLOCKED prevent
dispatch. Initial agent availability in the seed is configuration metadata;
this audit did not initialize controller state or probe/resume either worker.
