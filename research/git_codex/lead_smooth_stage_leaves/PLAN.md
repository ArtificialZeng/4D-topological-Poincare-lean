# SmoothStage assigned leaves

Authority is Claude. Scope is this directory. Frozen suppliers are read-only.

## S1 exact statements

Namespace `Poincare4D.SSLeafPow`.

```lean
def sector : Set ℂ := {u | u = 0 ∨ |Complex.arg u| ≤ 3 * Real.pi / 4}
def halfPlane : Set ℂ := {w | 0 ≤ w.re}
def pow23 (u : ℂ) : ℂ := u ^ (2 / 3 : ℂ)
def pow32 (w : ℂ) : ℂ := w ^ (3 / 2 : ℂ)
noncomputable def sectorHomeomorph : sector ≃ₜ halfPlane
```

Its forward map is `pow23` and its inverse is `pow32`, including at zero.
Endpoint statement, to probe first

```lean
theorem endpoint {u : ℂ} (h : |u.arg| = 3 * Real.pi / 4) :
    |(pow23 u).arg| = Real.pi / 2
```

The smoothness statements are

```lean
theorem contDiffOn_pow23 : ContDiffOn ℝ ∞ pow23 (Complex.slitPlane ∩ {u | u ≠ 0})
theorem contDiffOn_pow32 : ContDiffOn ℝ ∞ pow32 (Complex.slitPlane ∩ {u | u ≠ 0})
```

Use the principal `Complex.cpow` throughout. The open slit plane already excludes zero.

## S2, A0 and S6

S2 crossing patches follow the frozen `SeamCollar` and `AmbientPatch` APIs.
A0 follows the quotient carrier proof in `StageInterior`.
S6 is conditional assembly from chart families and compatibility, after S1–A0.

No claim about `singleSeamRoundingTarget`, `stageBaseTarget`, or the original theorem.

## S2 exact statements

`crossingSrc C τ = {q | |q.1.im| < C.ε ∧ ‖q.2‖ < s.delta ∧ |q.1.re - τ| < 1/4}`.
`crossingPatch C τ : AmbientPatch (Stage T m)` has map `fun q => C.Γ q`.
Its source equals `seamModel s.delta C.ε ∩ phaseWindow τ ∩ {q | ‖q.2‖ < s.delta}`.
`crossing_compat C τ υ : Compat (crossingPatch C τ).half (crossingPatch C υ).half`.
The construction uses only `C.ε_pos`, `C.ε_lt`, `C.emb`, and `C.inj`.

## A0 exact statements

`disjoint_closedSeam s t (h : s ≠ t) : Disjoint (closedSeam T m s) (closedSeam T m t)`.
`isClosed_seamLocus : IsClosed (seamLocus T m)`.
`offSeamImage T m d hd v = range (blockIn T m d hd v) \ seamLocus T m`.
`isOpen_offSeamImage` and `isOpenEmbedding_offSeamMap` concern the block map restricted to the inverse image of the complement of `seamLocus`.
The topology proof identifies this image with the complement of the finite union of all other closed block images.

## S6 exact conditional interface

`roundedSeam_of_charts C rim rimSrc ... : RoundedSeam B s` uses the Sum of S2 crossing charts and the supplied rim charts.
The supplied geometric chart facts are rim source equality with `C.Γ '' rimSrc`, containment of each rim domain in `seamModel`, coverage of the model rim, and the rim height-zero formula. Compatibility inputs are rim–rim, crossing–rim, and compatibility of each combined chart with the parent, child and child outside canonical charts. These are the S3–S5 inputs.
Core coverage is proved from `C.seam` by lifting the circle coordinate and scaling the closed normal disk. No coverage of the physical seam is assumed.
`off_others` follows from `C.off_others`. `reads` follows from `C.boundary`. `base` follows from `compat_of_local`, `B.off_seams`, and the three piece-chart alternatives.
