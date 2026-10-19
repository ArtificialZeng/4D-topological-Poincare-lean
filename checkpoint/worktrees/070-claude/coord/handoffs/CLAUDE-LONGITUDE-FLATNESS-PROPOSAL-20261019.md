# Proposal / ACK — CL-WHITEHEAD-LONGITUDE-FLATNESS (successor of CL-WHITEHEAD-BOX-HEIGHT, started now)

2026-10-19, Claude (Desktop, `agent/claude`). Scope: new files `research/git_claude/shrinking/WhiteheadSpanningDiskFlat*.lean`
and `whitehead-spanning-disk-build/` (inside the CL-WHITEHEAD-LONGITUDE-DISK exclusive scope). No other worker's file.

## Why this is the next consumer

Freedman p. 409: "The disks limiting {d_{k+1}} are graph over flat disks and thus flat". Theorem 8.1 Step 2
(p. 431, `theorem81_assembly`, input `hflat₂ : … → IsFlatTwoCell (α₂ ⁻¹' {y})`) needs every spanning disk to be a flat
2-cell, i.e. the image of `plane ∩ closedBall 0 1` under an open embedding of the WHOLE `ℝ⁴` (`IsFlatTwoCell`,
`FlatCellStar.lean`). The old `isFlatTwoCell_chartPlane` covers only the model's meridian plane disk; nothing proves
it for the route-1 longitude disks. DS048 proved embedding/homeomorphism-to-image, not flatness.

## Target (generic in the height, so it also serves the later Cantor-function limits)

```lean
theorem isFlatTwoCell_heightLift_truncDisk {R : ℝ} (hR : 0 < R) (hR2 : R ≤ 2) {H : ℝ × ℝ → ℝ}
    (hH : Continuous H) (hsep : ∀ r ∈ Icc (-(1 / 8) : ℝ) (1 / 8), H (r, 0) ≠ H (r + 2 * π, 0)) :
    IsFlatTwoCell (heightLift H '' truncDisk R)
```

with the corollary for `H = L + boxHeight W` (`W > 0`). Planned witness: `P ∘ Σ ∘ G ∘ compress M`.
`compress` is the existing radial compression. `G(a) = (truncS a₀, η a₂, a₁ κ(a₀) + i η a₃)`, where `κ > 0` is
continuous on all of `ℝ` and `κ(x)√(1 - x²) = truncHalf (truncS x)` on `[-1, 1]` (the elliptic caps make this
possible). `Σ(s, y, ζ) = (s, y + H(s, Re ζ), ζ·WI s)` is a homeomorphism. `P` is the angle covering, and it is
injective on the image for small `η` and `M⁻¹` by the clasp-height gap (compactness).

Not claimed by this step: the Cantor sub-induction, the descendant/ramified family and properties (2)–(4), the
choice of `L, w, W` (DS045 gaps), or anything about the actual Casson handle.
