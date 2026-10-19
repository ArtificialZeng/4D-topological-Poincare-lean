# DS-067 COMPLETE — ordered bands for all three actual critical strata

**Scope**: `research/git_deepseek/DS-067-all-strata-ordered-bands/AllStrataOrderedBands.lean`,
namespace `Poincare4D.HCAllStrataOrderedBandsContract`, importing the fixed contract
`AllStrataOrderedBandsContract` (spec `1b3ac6b9`) and the completed DS064 module
`AllStrataCriticalValues`.  Task packet: integration `24db91cb`.  DS064 (`69df5697`) was reused, not
reproved.

## Actual compiler result (official Lean 4.35)

```
python3 …/DS-067-all-strata-ordered-bands/compile.py AllStrataOrderedBands
→ AllStrataOrderedBands EXIT 0
→ build/AllStrataOrderedBands-001.json: exit_code 0,
  source_sha256 = 4f7f23e2f3a6fe18d8ebc15f5d280d5995c1a0481f5873959c7709f0d069acdd
```

## Delivered terminals (both on `[propext, Classical.choice, Quot.sound]` only)

1. **Checkpoint 1 — common strict ordering.**
```lean
theorem ordered_values_checkpoint (F : JointFamily U g f₀ f₁ u v N) :
    OrderedValuesCheckpoint F
```
`n := (allCriticalValues F).card`, `c := (allCriticalValues F).orderEmbOfFin rfl`; strict monotonicity is
the order embedding's, and `Finset.range_orderEmbOfFin` identifies the range with the very same finite
set of the three original strata.  The empty set gives `n = 0`, and multiple critical points/strata
sharing a value remain represented by that single value.

2. **Checkpoint 2 — uniform ordered bands.**
```lean
theorem ordered_bands_checkpoint (F : JointFamily U g f₀ f₁ u v N) :
    OrderedBandsCheckpoint F
```
Given only the existing `RegularEndpoints`, the proof produces the same enumeration plus one `δ > 0`:
* each `c i` is strictly inside `(u,v)`: DS064 `common_band_checkpoint` gives a local `ε i > 0` whose
  closed band lies in `Ioo u v`, and `c i` lies in its own band;
* `δ` is the minimum of the finite family `ε i / 4`, `(c i - u)/4`, `(v - c i)/4` and
  `(c j - c i)/4` over `i < j` (with the genuinely empty case taking `δ = 1`), hence `δ > 0` and below
  every bound; all bands lie in `Ioo u v` and `c i + δ < c j - δ` for `i < j`;
* for `t ∈ Icc u v` outside every open band, each of the three original maps is regular at `t`: a
  critical point with value `t` in the slab would put `t` in `allCriticalValues F` by DS064
  `exact_membership_checkpoint`, hence `t = c i` for some `i`, and `δ > 0` would place `t` inside the
  `i`-th open band — contradiction.

No nonemptiness, `u < v`, distinct-critical-point-values, globally end-regular interior band or geometric
crossing hypothesis is added; no generic finiteness or end half-cell geometry is redone.

## Downstream and boundaries

This is the finite scheduling datum consumed by the actual common-cut end-critical half-handle producer
and the subsequent same-`W` recursion through all critical values (root/Codex own the half-handle,
common end cuts, collars/rounding and regular flow).  The module claims none of those crossings and does
not prove the bare proper product, S2, DET or the original Poincaré theorem.
