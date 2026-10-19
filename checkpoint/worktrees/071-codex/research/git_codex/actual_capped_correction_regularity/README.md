# Actual capped bottom/top correction regularity

This package completes the inherited local regularity draft on the same original
`CappedCylinder U`, native `Euclidean4 × Icc` charted space, `BottomFamily` /
`TopFamily`, and compactly supported correction definitions from `fb4ca9ce`.
It changes no earlier source or model and supplies no assumed regularity of the
corrected function.

## Proved interfaces

Namespace `Poincare4D.ActualCappedCorrectionRegularity` has ten public theorems,
five for each of `bottom` and `top`:

- `*_corrected_on_core`: on the original open box core, the corrected function is
  exactly the existing end profile plus `fᵢ p - ε*(1-2*s)`.
- `*_corrected_eventually_uniform`: one open spatial neighborhood has that equality
  simultaneously for every real time parameter.
- `*_corrected_mfderiv`: the actual native-Icc manifold derivative of the corrected
  function is exactly the end-profile derivative.
- `*_corrected_noncritical`: for `0 < δ`, `40*δ < R₁²-R₀²` and `s ∈ [0,1]`, there are
  no critical points on that original core. The inequalities are the existing
  profile regularity conditions, not a noncriticality assumption.
- `*_corrected_moving_sublevel`: the moving level `fᵢ p - ε*(1-2*s)` is the zero
  sublevel of the actual end profile. A time-independent critical level is not
  silently substituted.

No extra `Boundaryless`, ambient smoothness, global noncriticality, or replacement
atlas hypothesis is introduced. The model-specific regularity theorem already
proved in `CappedEndRounding` supplies the derivative nonvanishing.

## Reproduction and provenance

Run `python3 compile.py BottomCorrectionRegularity TopCorrectionRegularity Audit`
with the frozen object-bank paths recorded in `environment.json`. The runner uses
only the official Lean 4.35.0 binary and writes new numbered receipts; it does not
rebuild old dependencies. `Audit.lean` checks every declaration actually owned by
the two new source modules, including compiler-generated declarations, and rejects
nonstandard axioms, axiomatic/unsafe/partial declarations, or implemented-by code.
Only `propext`, `Classical.choice`, `Quot.sound` are allowed.

The inherited drafts are preserved verbatim under
`attempts/inherited-wip-20261020/`, with SHA-256 manifest. All failed compile logs
remain in `build/`. The source repair is a real Lean 4.35 dependent-tangent-space
elaboration repair: linear maps are compared on vectors, and the canonical real
codomain is unfolded explicitly. The local elaborator transparency option is
confined to the two derivative proofs and has no effect on kernel checking.

## Remaining consumer obligations

The finite whole-three-stratum correction assembly belongs to the separate root
`actual_three_stratum_joint_patch` package. That consumer must prove that all other
corrections vanish near a selected original core before applying these local
results. Global crossing, 2/3-handle cancellation, proper product, DET and Poincare
are not claimed by this package.
