# DS-011 trumpet — concrete construction design (no proof claimed)

Follow-up to `DS-011-MODEL-LAYER-FEASIBILITY-NOTE.md`.  This note fixes a concrete, checkable
construction for the trumpet part, so an implementation attempt does not have to rediscover the map.

## Setting

```lean
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Model := ℝ × E3
def Umodel (r : ℝ → ℝ) : Set Model := {p | -2 < p.1 ∧ ‖p.2‖ < 2 * r p.1}
```
with `r` continuous on `(-2, ∞)` and strictly positive there.

## The construction

Axially use the explicit homeomorphism `φ : (-2, ∞) ≃ₜ ℝ`, `φ s = Real.log (s + 2)`, inverse
`φ⁻¹ t = Real.exp t - 2`.  In the fibre, use the standard ball-to-space radial homeomorphism
`ψ : {w // ‖w‖ < 1} ≃ₜ E3`, `ψ w = w / (1 - ‖w‖)`, inverse `ψ⁻¹ u = u / (1 + ‖u‖)` (so
`‖ψ⁻¹ u‖ = ‖u‖ / (1 + ‖u‖) < 1`).  Then

```
trumpet r hr hpos (s, v) = (Real.log (s + 2), (v / (2 * r s)) / (1 - ‖v / (2 * r s)‖))
trumpet⁻¹ (t, u)         = (Real.exp t - 2, 2 * r (Real.exp t - 2) * (u / (1 + ‖u‖)))
```

## Obligations for an actual proof

1. **Domain/codomain**: `s > -2` gives `s + 2 > 0`, so `log (s + 2)` is defined; `hpos s hs` gives
   `2 * r s > 0`, and `‖v / (2 * r s)‖ < 1` follows from `‖v‖ < 2 * r s`, so the radial factor is
   defined and `1 - ‖…‖ > 0`.
2. **Continuity** of `trumpet` and its displayed inverse: products, division by the strictly positive
   continuous `1 - ‖…‖`, `Real.continuous_log` composed with `s + 2`, `Real.continuous_exp`, and the
   norm (Lipschitz) on `E3`.
3. **Round trips**: `ψ (ψ⁻¹ u) = u` and `ψ⁻¹ (ψ w) = w` are rational identities in `‖·‖`
   (`field_simp` after `‖u‖ ≥ 0` and `1 + ‖u‖ ≠ 0`, respectively), and `φ (φ⁻¹ t) = t`,
   `φ⁻¹ (φ s) = s` follow from `Real.log_exp` and `Real.exp_log (by linarith)`.
4. **The requested lemmas**: `trumpet_preimage` reduces to `0 ≤ log (s + 2) ↔ s ≥ -1` (i.e. the
   half-space `{p | -1 ≤ p.1}` in the model coordinates), and `trumpet_zero` evaluates to
   `(0, 0)`-fibre data; both are direct evaluations once 1–3 are available.

## Status

Design only; no source, no compile, no claim.  The remaining risk is bookkeeping in step 3 (norms
and positivity side conditions), which is routine `field_simp`/`linarith` work rather than a
mathematical obstacle.
