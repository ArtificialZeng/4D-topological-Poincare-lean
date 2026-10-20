# DS104 — Mixed-coordinate derivative injectivity

## Deliverable

`MixedCoordinateDerivative.lean`, namespace `Poincare4D.MixedCoordinateDerivative`, proves
the requested normed-space lemma:

```lean
theorem mixed_fderiv_injective (α : ℝ→E) (β : ℝ→F) (z : ℝ×ℝ)
    (hα : DifferentiableAt ℝ α z.1) (hβ : DifferentiableAt ℝ β z.2)
    (hαv : fderiv ℝ α z.1 (1:ℝ)≠0)
    (hβv : fderiv ℝ β z.2 (1:ℝ)≠0) :
    Injective (fderiv ℝ (fun w : ℝ×ℝ => (β w.2,α w.1)) z)
```

Only the required import `Mathlib.Analysis.Calculus.FDeriv.Prod` is used. The proof uses
actual normed `fderiv`/`HasFDerivAt`, not manifold `MFDeriv`.

## Proof

* `hβ.hasFDerivAt.comp z hasFDerivAt_snd` differentiates `w ↦ β w.2` as
  `A.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)`, where `A = fderiv ℝ β z.2`.
* `hα.hasFDerivAt.comp z hasFDerivAt_fst` differentiates `w ↦ α w.1` as
  `B.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)`, where `B = fderiv ℝ α z.1`.
* `HasFDerivAt.prodMk` gives the actual product derivative
  `(A.comp snd).prod (B.comp fst)` of `w ↦ (β w.2, α w.1)`; `hg.fderiv` records
  equality with `fderiv ℝ ... z`.
* For a real-source CLM `C`, `C r = r • C 1` follows from `map_smul` and the
  real scalar action. If two derivative images agree, each coordinate equality
  yields `(r - s) • C 1 = 0`; the premise `C 1 ≠ 0` and `smul_eq_zero` give
  `r = s`, and `Prod.ext` finishes.

On the final compile the source was clean; during development the compiler
identified the product lemma name (`HasFDerivAt.prodMk`, not `.prod`) and an
argument-order issue in the final `Prod.ext` application. Both were corrected
in the submitted source. Intermediate build artifacts were removed; the
receipts listed below are the actual final successful compilations.

## Audit

`Audit.lean` enumerates every declaration owned by module
`MixedCoordinateDerivative`, including `constNames` and generated
`extraConstNames`, and rejects own axioms, unsafe or partial definitions,
opaque declarations, `implementedBy` attachments, `sorryAx`, and any axiom
outside `{propext, Classical.choice, Quot.sound}`.

Actual result: **1 owned declaration** (`mixed_fderiv_injective`), axioms
exactly `[propext, Classical.choice, Quot.sound]`, no `sorryAx`. Exit code 0.

## Final build receipts

* `build/MixedCoordinateDerivative-001.json` / `.log` — exit 0,
  `source_stable: true`, empty log.
* `build/Audit-001.json` / `.log` — exit 0, `source_stable: true`, audit
  output confirms one safe declaration and the three standard axioms.

The exact compiler argv, cwd, finished_at timestamps, source-before/after
SHA-256 values, log paths, log SHA-256 values, environment SHA-256, and olean
SHA-256 values are recorded in those receipt JSON files and copied into
`verification.json` and `READY_FOR_COMMIT.json`.

## Environment

The exact official Lean 4.35 compiler from the existing DS102 environment is
used. `environment.json` is derived from the DS102 environment by prepending
only the DS104 `objects` directory to `LEAN_PATH`, retaining all 382 inherited
search-path entries, and setting the DS104 cwd/purpose. The parent environment
hash is recorded in the file.

## Scope limits

This is a small producer lemma only. It does **not** prove DS103, the actual
manifold immersion theorem, or the existence of its chart-coordinate
velocities; those belong to Codex's separate active scope and are not read or
verified here. It makes no global Whitney disk, framing, DET, move,
cancellation, product, or Poincaré claim. `E`/`F` may be zero-dimensional only
when the nonzero-velocity premises have no witness; the generic actual `E2`/`E2`
consumer supplies true nonzero velocities. Root integration and semantic
acceptance are not claimed by this author handoff.
