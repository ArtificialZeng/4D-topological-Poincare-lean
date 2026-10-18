# Audit alias patch: bounded nonauthor safety read

Final disposition: Codex internal nonauthor safety PASS for the exact frozen patch; the independent36-test suite and two reviewer-added negative tests passed, followed by an official-Lean fixture using the exact existing783-byte reader bodies. This reviewer previously authored the baseline validation primitives and some existing tests. The alias implementation and its new regression tests were authored by a different worker; this review did not edit them. Only this new review directory is written.

The inspected baseline is the author's preserved before-copy, independently compared with the current integration file using filesystem reads/diff, not project Git operations. The task is software safety; it closes no mathematical milestone and supplies no reciprocal Claude review.

## Collision eligibility and source completeness

`_source_plan` reconstructs every source row from the exact candidate Git blob and exact task id. It still rejects malformed/reserved module names and duplicate physical source paths. A logical module may repeat only if both its first path and each subsequent path lie below the literal `coord/milestones/<task>/` prefix and every complete blob is byte-identical. This tests actual bytes, not a caller's role label. The ordinary gate still checks the declared scopes, protected paths and regular tracked paths, and requires every changed Lean file in the source inventory. Receipt validation repeats that exact changed-source coverage obligation, so deduplicating module names does not permit omitting a physical copy.

## No physical compile/log overwrite

The first occurrence retains `objects/<stem>.olean` and its old log path. Every repeat has an ordinal-specific `duplicate-objects/NNNN/<stem>.olean` and compile log. All source rows remain in the compilation loop. The ordinal log names contain hyphens, which are forbidden in ordinary module stems, preventing a different normal stem from colliding with these names. Each row's complete original source path, output path, compiler arguments, log name and digest are reconstructed on replay. Original candidate bytes are checked before compilation and again after native auditing. The old exact-SHA and detached same-repository worktree boundary remains active.

## Native zero-owned means all private/generated declarations

After compiling each member of a repeated-name group, including the primary copy, execution creates a separate trusted complete native reader and selects that exact compiled object's prefix first. The reader disables exporting and enumerates every constant by its actual defining module, rejects owned axioms/unsafe/partial/implemented-by and nonstandard axioms, and returns the complete private/generated/public census. This exception requires the census empty. Repeated mathematics containing even a safe private theorem must therefore fail. `allow_empty=True` is used only for these isolated readers; the ordinary mathematical audit still requires nonempty actual owned evidence.

The duplicate prefix is never added to the normal mathematical LEAN_PATH. Normal import/audit targets are unique in first-occurrence order, load only primary objects and explicitly reject any duplicate-prefix path. Both per-copy native loaders are separately checked against their exact physical objects; a later copy cannot silently load the first copy instead.

## Receipt closure and compatibility

Replay reconstructs the source plan from immutable blobs, checks every per-copy zero record/reader/raw log, and requires exact native emptiness and loader selection. It also checks the trusted whole native reader, all ordinary owned evidence, every actual compile run, every distinct object's hashed artifact, and source inventory. Extra caller flags do not create exceptions. Missing runs, zero records, object artifacts, copied command/log fields or loader substitutions should fail even after a test reseals the outer JSON hash.

The new plan field defaults only to the uniquely recomputed layout for an old receipt, and the new zero-record field defaults empty. Thus old noncollision receipts retain their original paths/commands; old collision receipts lacking per-copy evidence cannot acquire a PASS. The shared whole-gate deadline, environment allowlist, cache fallback exclusion, resource budget, candidate/review binding and separate assembled-union gate are not relaxed. The patch does not merge, dispatch, change task acceptance or rewrite a prior receipt.

No initial blocking defect was found. These are local workflow checks; they do not turn arbitrary Lean elaboration into an OS sandbox or make a control-store hash a cryptographic execution attestation. Those pre-existing trust limits are explicitly retained. The immutable source hashes, actual independent results and preserved recorder-failure attempt are bound in `verification.json` and `FINAL_REVIEW_FREEZE.json`.
