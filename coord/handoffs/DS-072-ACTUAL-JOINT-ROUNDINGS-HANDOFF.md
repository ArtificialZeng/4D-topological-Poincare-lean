# DS-072 COMPLETE — one actual three-stratum rounding/cut assembly

**Scope**: `research/git_deepseek/DS-072-actual-joint-roundings/ActualJointRoundings.lean`, namespace
`Poincare4D.ActualJointRoundingContract`, importing the fixed compilable contract C `8be2aa1`
(`ActualJointRoundingContract`).  Packet: integration `223fed72`.  DS071 (`582163aa`) is the predecessor
and its producer is reused, not reproved.

## Actual compiler result (official Lean 4.35)

```
python3 …/DS-072-actual-joint-roundings/compile.py ActualJointRoundings
→ ActualJointRoundings EXIT 0
→ build/ActualJointRoundings-001.json: exit_code 0,
  source_sha256 = 3eb738277218f2ac044966f945ee072c2711fe8380027dd84cc94937160cb274
```

## Delivered terminal (standard three axioms only)

```lean
theorem joint_roundings_input : @JointRoundingsInput P _ _ U g f₀ f₁ u v N
```
`#print axioms` → `[propext, Classical.choice, Quot.sound]`.

## Checkpoint 1 — one DS071 instantiation over the actual critical fiber

The heterogeneous original family is exposed by `jointN`/`jointK`/`jointK_le`/`jointC`/`jointH`/`jointX`
/`jointHtop`/`jointXtop`/`jointChtop`/`jointI`/`jointg`/`jointD`/`jointExt`/`jointE` on
`Index F c = InteriorAt c ⊕ (BottomAt c ⊕ TopAt c)` (5D interior on `CappedCylinder U`, 4D bottom on `P`,
4D top on `U`; original extents `1`, `F.bottom.e`, `F.top.e`).  `physical_uniform_rounding_input` is
applied **once**, giving the actual refined `DI`/`DB`/`DT` with literal original `χ`/`p`/`smoothRadius`
and `R ≤` the original radius, their `RoundingData`, ONE common `b > 0` with `b ≤ η`, all five fixed
ratios, and DS071's original physical-support/original-height bounds
(`R₂ < handleRadius`, `R₂² < e`, `ε < handleHeight/2`).  Empty strata and an empty fiber are covered by
the same single call.

## Checkpoint 2 — the original `CutFamily` at exactly `δ = b/4`

`oldHeight_joint`/`oldRadius_joint`/`jointExt_oldExtent` identify the original `oldHeight`/`oldRadius`/
`oldExtent` with the family data, so the cut keeps **all original `E`/`R`/`e` fields**.  For each
`i : Index F c`, `exists_cutData` is called on the ORIGINAL chart with thickness `b/4` and clearance
`min η (qᵢ.R₀²/64)` (`qᵢ.R₀² > 0` from `q.big` and `q.ε_pos`), producing `d.δ = b/4` and
`d.R²*d.s² + d.e*d.s < min η (qᵢ.R₀²/64)`.  Hence `cut.δ = b/4` (the SAME `ε = b/4` as the rounding
data, not the independently chosen `δ` of `exists_cutFamily`), `cut.δ_small` follows from `b ≤ η`, and
the `band_bound` follows from the sharper per-index bounds.

## Consumer boundary

This closes the mismatch between the common rounder `ε = b/4` and the original `CutFamily`'s `δ`, and
supplies the strict local energy bound `< min η (qᵢ.R₀²/64)` below `η` used by the current HC author's
radial-collar consumer (`PhysicalCutAdapter.cutData_at_rounding_cut`).  The auxiliary rounding
`δ = b/20` is never substituted for the cut.  The module does not prove whole-upper comparison, handle
cancellation, Casson/DET or the Poincaré theorem.
