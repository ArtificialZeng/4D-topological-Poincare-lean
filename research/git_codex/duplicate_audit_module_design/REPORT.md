# Same-name milestone audit readers: bounded validator repair

AUTHOR IMPLEMENTED / final36 regression PASS. This is software validation,
not a new mathematical proof, peer acceptance, CX-001 verification or merge.
Only the Codex worktree's `tools/proof_orchestrator/validation.py` and
`tests/test_validation.py` were edited. Integration/Claude/mathematical sources,
existing receipts, task state and caches were not modified or deployed.

## Observed original blocker

The integration CX-001 state records an actual committed Claude semantic PASS
for candidate `bbfe65ced05a29ee2921cd4da4e39e3f58995d55`. Its source inventory
also contains two distinct committed milestone paths:

- `coord/milestones/CX-001/20261018T031058Z/AllOwned.lean`
- `coord/milestones/CX-001/20261018T031152Z/AllOwned.lean`

Their observed current source bytes are identical:783bytes,
SHA256 `21824886ad0d30c16f65b47a66672859d50be320eb5b929939e3960a69853871`.
The original validator rejected the duplicate flat stem before compiling it.
A plain removal of the uniqueness guard would be unsound engineering: the
second object and log overwrite the first, one native module cannot establish
both physical compilations, and `_anchored_receipt` binds both source rows to
one flat object. Source-role labels are not a safe exception mechanism.

The preserved baseline files here are exact copies of integration's inspected
versions: validation SHA `6cba646cca7a3bda3946f261fc43fa2ba56d2a930393c8f9e22b9c71406b4c2c`,
tests SHA `03d51ee2cd17a0403f708b94b2f13dbf31764c313445a68f9ba03b9f6c64ee35`.
No invocation of the actual CX-001 gate or its review was performed by this task.
Existing prerequisite acceptance blockers are separate from this naming repair.

## Smallest safe layout implemented

The production diff is90 added lines/14 removed, with no generic refactor.
`_source_plan` is shared by execution and receipt replay. It computes the plan
from ordered sources and the exact candidate Git blobs, not author flags:

1. All original source paths remain unique, tracked regular files and in the
   actual task scope. Every source is still a real `.lean` file and obeys the
   original legal/nonreserved flat-module rule. Every source blob is SHA-bound.
2. A repeated module is permitted ONLY when BOTH the first path and every
   repeated path are below `coord/milestones/<exact task id>/`, and their
   complete candidate blob bytes are identical. Cross-task, nonmilestone,
   different-byte or reserved-name collisions remain rejected. No caller's
   `audit_only`, `source_roles`, claimed zero count or exemption field is used.
3. The first occurrence goes to the normal `objects/<module>.olean`. Every
   subsequent physical source is actually compiled to an ordinal-isolated
   `duplicate-objects/NNNN/<module>.olean`. Its unique compile log is also
   ordinal-qualified. Neither source is renamed or omitted.
4. EVERY member of a collision group, including the first occurrence, undergoes
   a separate native all-owned audit with its own physical object prefix first.
   The reader enumerates the real defining module with exporting disabled,
   including private/generated constants. Native safety/std3 checks are kept,
   and the actual owned declaration list MUST be empty. One private, generated,
   public, unsafe or axiom-bearing declaration rejects the exception. The
   audit's actual loader must select that copy's exact newly compiled object.
5. A duplicate object's prefix is never put on the normal mathematical
   `LEAN_PATH`. The final ordinary all-owned audit imports each distinct module
   once, requires its first object's exact path, and explicitly rejects any
   `duplicate-objects` path in the normal mathematical loader. The global
   ordinary audit still requires nonempty genuine owned declaration evidence;
   permitting zero for the isolated readers does not relax that gate.

The proof source is therefore audited exactly as before; the two readers are
both compiled and both independently shown to add no declarations. This is
not byte-based skipping or a claim that two arbitrary same-name modules may
be interchanged. A broader namespace migration is unnecessary for this narrow
case. Renaming preserved readers or dropping one source is unnecessary and
would alter the reviewed candidate or source-coverage obligation.

## Receipt replay, failure behavior and compatibility

`run_lean_gate` stores the deterministic source plan, all physical compile
runs/commands/log hashes, both main and isolated compiled artifact families,
and each per-copy native reader/log/command/zero exit. All are hash-bound in
the existing authoritative control-store receipt. The original shared whole-
gate deadline, pinned compiler, safe child environment and retained failed
worktree behavior remain in force.

`_anchored_receipt` reconstructs the same plan from exact candidate blobs. It
rechecks per-source full compile command (including original source path and
actual output), log path/hash, zero exit and fresh object. It reconstitutes
each trusted complete native reader, reparses every separate zero-owned raw
log, requires actual empty owners plus exact physical loader, and verifies
normal loader exclusion. Relabelled flags cannot replace those raw checks.
The sources list still contains EVERY original source and remains bound to
the whole changed-Lean inventory in `validate_candidate`.

For old noncollision v1 receipts, optional new fields default only to the
uniquely reconstructed old layout and empty zero-audit list. The old normal
object/log names and compile command are unchanged. A regression specifically
removes both new fields from an ordinary legitimate receipt and verifies it.
An old duplicate receipt without actual per-copy evidence cannot pass.

All errors retain FAIL status and available artifacts. A second-copy compile
failure is tested after the first has really succeeded; the first object is
retained and the second failing run is not silently omitted. No code here
changes review status, dependency readiness, acceptance, milestones or Git
integration. This is still the existing local workflow trust boundary, not
an OS sandbox for arbitrary Lean elaborator effects or cryptographic proof
that a log was generated by an unmodified machine.

## Actual author checks

The original27 validation tests passed before extending tests. A35-test suite
then passed with the implemented patch; it includes the actual official
Lean4.35.0 fixture, rather than treating the fake tool as kernel evidence.
The final frozen production/test version's complete36-test run passed in
63.367seconds (session84800, exit0, no skipped cases). Its full output is
`author-final-suite.log`. Python3.9 syntax is independently parsed without generating
bytecode.

The real Lean fixture uses a disposable same-repository fixture with one real
`True` theorem and two byte-identical readers importing that theorem. It
actually compiles all3 sources, runs the two isolated native zero-owned audits,
then runs the ordinary all-owned audit and authoritative receipt validation.
The observed compiler is official4.35.0 commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc;
compile exit codes are0/0/0, both native zero audits exit0, and the mathematical
owned count is1. Temporary fixture worktrees are cleaned by unittest; the log
prints precise source hashes/version/results and is not advertised as a
persistently usable mathematical acceptance receipt.

Negative coverage includes different bytes; wrong task; a nonmilestone group
member; private/generated owners; a first copy that owns declarations; a
second-only compile failure; forged/missing duplicate object, log, command,
compile run or zero-audit record; forged zero logs containing a private owner;
a zero audit loading the first object's fallback; bool-False disguised as exit0;
and an alias entering the normal mathematical loader. Existing exact-SHA,
whole-source-coverage, cache-fallback, symlink/path, review, artifact-tamper,
union-gate and dirty-integration tests remain included.

No paid model, Claude, GUI, actual project Git write or old mathematical
library rebuild was invoked. Git plumbing/worktree writes in unittest are
restricted to its disposable temporary fixture repositories.

## Required disposition

The modified Codex files and final test/log hashes are frozen for independent
software review. Integration is not changed. Root must explicitly accept and
deploy this patch, then rerun the actual candidate/union gates and separately
honor all prerequisite/review receipts. This task alone does not mark CX-001,
CX101, B/S2 or the original theorem as accepted.
