# Actual capped local correction

- Task: `CX-ACTUAL-CAPPED-LOCAL-CORRECTION`.
- Author: Codex `/root/boundary_consumer_packet`.
- Proof SHA: `fb4ca9ce899531272407bdbae1b119308fc6c69c`.
- Scope: `research/git_codex/actual_capped_local_correction/`.
- Status: AUTHOR_VERIFIED.

Both original bottom and original top half-box families now produce actual
jointly C∞ corrections on the unchanged capped `W × ℝ`, using the native Icc
atlas. The correction is the actual end profile minus
`g-c+ε*(1-2*s)` on the original open box core, and zero outside. Its support
lies in the same original compact parameter-kernel image, uniformly for all
real parameters. At time one it vanishes everywhere.

Inputs retained: actual BottomFamily/TopFamily, actual native C∞ baseline `g`,
`T2Space P`, and the explicit original kernel bounds
`0≤R₀<R₁`, `R₁<handleRadius D`, `R₁²<e`.
The core-to-old-box producer supplies every application of B/T.value. No
normal-form premise is assumed on the larger native chart neighborhood.

Import `TopCorrection`; namespace `Poincare4D.ActualCappedLocalCorrection`.
For each of `bottomCorrection` / `topCorrection`, the actual consumer APIs are
`_on_core`, `_off_kernel`, `_one`, `_joint_smoothOn`, `_joint_smooth`,
`_tsupport_subset`, `_hasCompactSupport`. These can be consumed immediately by
the existing finite joint-patch engine; no new source choice or support
identification is required.

Validation: two mathematical modules and all-owned Audit compiled with
official Lean 4.35.0, exit 0 and zero warnings. All 20 owned declarations,
including generated/private ones, pass the standard-three-axiom allowlist and
unsafe/partial/implementedBy/axiom rejection. Exact source hashes and commands
are in the committed verification/receipts. No old producer was recompiled.

Provenance: OriginalEndBoxCore `18be2aa1`, OriginalEndKernels `25a12196`, native
adapters `1bd225fd`/`5bd9d4f6`, physical family `14a2801c`, support extension
`1e7a00d2`. Existing geometry and smooth-profile proofs are reused.

Remaining: actual finite joint assembly, its global noncriticality and local
relative homeomorphism control, whole-upper comparison, proper HC product,
and original Poincaré theorem. This handoff proves the actual local correction
producers, and does not assert those later conclusions.
