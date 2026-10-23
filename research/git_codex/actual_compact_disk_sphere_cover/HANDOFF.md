# Compact disk sphere cover handoff

Task: CX-ACTUAL-COMPACT-DISK-SPHERE-COVER  
Author: Codex / relative_three_stage_next  
Recorded: 2026-10-23T06:16:09.156701+00:00  
Proof commit: `7da1e88217f6811f677440fe03a5eb5d3f21fa10`  
Branch/worktree: agent/codex-desk, /Users/zeng/Lean4D-worktrees/codex-desk.

## Proved and directly consumable

Import `CompactDiskSphereCoverCore`; call
`Poincare4D.ActualCompactDiskSphereCover.compactDiskSphereCoverTarget_holds`.
For any compact K:Set Complex, including empty K, it constructs R>0 and the genuine
smooth map q(p)=R • CompressionSphere.sxy(p) on the original canonical CellBoundary3,
with K contained in range q. No successful coverage/map premise is assumed.
The helper `sphere_projection_covers_closedBall` explicitly produces the sphere point
(Re z, Im z, sqrt(1-norm(z)^2)); compact boundedness supplies the positive scale.
Literal raw: `actual_compact_disk_sphere_cover`, import `CompactDiskSphereCoverRaw`.
Use this scope's environment/environment.json search paths and objects directory.

## Actual validation

Official Lean 4.35.0: Target001 / Core002 / Raw001 / Audit001 all exit 0, zero warnings.
ALL 4 / PRIVATE 0 / GENERATED 0; exact raw, frozen/Main elaborated type equality,
transitive std3-only axioms and owned safety checks PASS. Source/receipt/object binding
was checked by environment/verify.py and recorded in VERIFICATION.json. Core001's
polynomial equality error is preserved and excluded from acceptance. No dependency
rebuild, whole-library check or independent semantic acceptance is claimed.

## Downstream and limits

Root has reported actual compilation of CompactCrossDiskBridge using this supplier;
that consumer and its finite-sheet general-position extension belong to root.
For globally smooth e:Complex->X, e composed with q is a smooth sphere map covering
e''K. Neither q nor e composed with q is claimed to be immersive or embedded.
No original geometric disjointness, Whitney embedding, DET, infinite Casson standardness,
handle cancellation or complete Poincare theorem is proved by this package.

## Attribution and repository discipline

CompressionSphere.sxy is an existing Claude coordinate definition; its global canonical
smoothness is an existing Codex theorem. Exact supplier source pins are in SOURCE_PINS.json.
The missing coverage and scaling proof is Codex author work. Only the 32 paths in the
proof manifest were staged for the proof; this handoff is a separate single-file commit.
No foreign scope, running author, Git history or remote was modified.
