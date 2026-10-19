# DS-071 COMPLETE — physical uniform rounding input on the original native charts

**Scope**: `research/git_deepseek/DS-071-actual-end-rounding-scales/ActualEndRoundingScales.lean`,
namespace `Poincare4D.ActualEndRoundingScalesContract`, importing the fixed compilable contract C
`209358d3` (`ActualEndRoundingScalesContract`).  Packet: integration `7c2f2734`.  DS070 (`01fe14ae`) was
received and not touched.

## Actual compiler result (official Lean 4.35)

```
python3 …/DS-071-actual-end-rounding-scales/compile.py ActualEndRoundingScales
→ ActualEndRoundingScales EXIT 0
→ build/ActualEndRoundingScales-001.json: exit_code 0,
  source_sha256 = 0ac59600d7536cd1d98852c851be4c305079edd26d73e25d7c55a41284da5688
```

## Delivered terminals (both on `[propext, Classical.choice, Quot.sound]` only)

1. **Checkpoint 1 — radius-only refinement.**
```lean
def smallChart (D : MorseChart n k hk c I g) (ρ : ℝ) (hρ : 0 < ρ) (hρR : ρ ≤ D.R)
    (hρS : ρ ≤ D.smoothRadius) : MorseChart n k hk c I g
theorem exists_small_refinement (D : MorseChart n k hk c I g) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ D', D'.χ = D.χ ∧ D'.p = D.p ∧ D'.smoothRadius = D.smoothRadius ∧
      D'.R ≤ D.R ∧ (roundingChart D').R ≤ c₀
```
`smallChart` only changes the numerical radius (`R := ρ`, `ε := ρ²/4`) and restricts the original
`normalForm_on`/`closedBall_subset_source` to the smaller ball; the point `p`, coordinate map `χ`,
smoothness radius, ambient space and function are literally the original ones.  Taking
`ρ = min D.R (min D.smoothRadius (8 c₀))` gives `(roundingChart D').R = min ρ D.smoothRadius / 8 ≤ c₀`.

2. **Checkpoint 2 — the exact `PhysicalUniformRoundingInput`.**
```lean
theorem physical_uniform_rounding_input : PhysicalUniformRoundingInput
```
For an arbitrary finite (possibly empty) heterogeneous family of original native charts (mixed `n`, `H`,
`X`, `I`, `g`; no nonemptiness, distinctness or index hypothesis), with per-member positive physical
extent `e i` and any `a > 0`:
* each member is refined to `Dsmall i` (checkpoint 1) with prescribed radius
  `cfun i = min (√(e i)/2) (handleRadius (D i)/2)`, and the returned chart is
  `D' i = roundingChart (Dsmall i)`, retaining `χ`, `p`, `smoothRadius` and satisfying `(D' i).R ≤ (D i).R`;
* one common `b > 0`, `b ≤ a` is chosen as the finite minimum of `a`, the ball constraint
  `(D' i).R²/16` and the original `handleHeight (D i)` (the empty family takes `a/2`);
* `exists_roundingData_with_scales (Dsmall i)` is applied pointwise with that `b` (its long numeric
  proof is not redone), yielding `q i : RoundingData (D' i) a` with
  `ε = b/4`, `r = √b/2`, `δ = b/20`, `θ = b/20`, `τ = b/200`, and the three ORIGINAL bounds
  `(q i).R₂ < handleRadius (D i)`, `(q i).R₂² < e i`, `(q i).ε < handleHeight (D i)/2`.

## Boundary fixed with the consumer

The proved adapter `PhysicalCutAdapter.cutData_at_rounding_cut` uses `d.δ = q.ε`: the common crossing cut
is `ε = b/4`, while the auxiliary rounding thickness `δ = b/20` is a different object and is never
substituted for it.  This module does not prove the full cone patch, smooth global gluing, handle
crossing, cancellation, DET or the original Poincaré theorem, and it starts no unclaimed module.
