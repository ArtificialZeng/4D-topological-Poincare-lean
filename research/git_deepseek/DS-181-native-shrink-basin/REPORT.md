# DS181 actual proof handoff — native finite-shrink basin equivalence

Mathematical author: DeepSeek.  Exact module `NativeShrinkBasin`, namespace
`Poincare4D.NativeRelativeCriticalSwap.ShrinkBasin`.  No imported mathematical
source was edited.

## Exact result

`native_mem_basin_iff_of_shrink` has exactly the scaffold target type:

```lean
theorem native_mem_basin_iff_of_shrink :
    nativeShrinkBasinTarget (P := P) (U := U) (g := g) (a := a)
      (b := b) (crit := crit)
```

i.e. the unchanged `nativeShrinkBasinTarget` of `source/NativeShrinkBasin.lean`
(actual `D E : GradientLikeStrip fiveModel g a b crit`, actual
`F : RelativeGradientFlow D`, `FE : RelativeGradientFlow E`, same old charts /
indices / `rm`, support of `E.V = D.V` away from the union of the OLD CLOSED
`D`-half-balls, the numeric `ε r'` inequalities, strict index-height increase,
the actual-flow index-one arm harm hypothesis, and the conclusion

```lean
(D.chart q hq).χ y ∈ F.indexZeroBasin p hp ↔
  (D.chart q hq).χ y ∈ FE.indexZeroBasin p hp
```

for `hp hq`, `k p = 0`, `k q = 1`, and `y` on the original left model sphere
of `q` at `ε`).  No premise was strengthened, no Boundaryless instance is used,
and no cancellation conclusion is claimed.

## Proof correspondence (reference `Isolate.lean:993-1129`)

All old generic helpers absent from the native imports are proved locally:

- `f_mem_Icc_of_morseNorm_le` / `f_mem_Icc_of_mem_image_le`: chart height
  bound from `MorseNormalChart.hnorm`, `morseNormalForm_split`,
  `morseNorm_sq_eq_negPart_add_posPart`, and squared-norm nonnegativity.
- `flow_mem_modelBall_of_index_zero`: index-zero `negPart = 0` by `ext i; omega`,
  then the actual `F.flow_mem_of_negPart_eq_zero`, then `image_mono` to the
  original `rm`-ball.  This replaces the old Boundaryless
  `flow_mem_modelBall_of_index_zero`.
- `g_le_of_mem_modelBall_index_zero`: the same normal form with
  `negPart = 0` and `sq_nonneg ‖posPart‖`; no
  `morseNormalForm_index_zero` helper is used.
- `exists_first_time`: compactness of `Icc 0 t ∩ γ ⁻¹' K` and `exists_isLeast`.
- `arm_halfBall_aux`: the native `F.f_flow_le`, the old chart sphere level
  (`f_chart_of_mem_leftModelSphere`, with `2ε ≤ R²` derived from
  `8ε < rm² ≤ R²`), the local half-ball height bound, index one vs. nonzero
  index split, and the supplied actual-flow harm hypothesis.

The main proof compares `F` and `FE` up to the first entrance into the SAME OLD
`PairTubeControl.halfBalls D` using the native
`relative_flow_eq_of_agree` on its open complement.  If the first old half-ball
is `p`, the point is already in the corresponding `p` model ball.  Otherwise an
index-zero first ball is ruled out by forward `rm`-model-ball invariance plus
strict disjointness of distinct old chart balls, and a nonzero-index first ball
is ruled out by `arm_halfBall_aux`.  The reverse direction swaps `F` and `FE`
and uses the same old `K`; the shrunken `E` half-balls are never substituted for
the old ones.

## Actual verification

- Main: `build/NativeShrinkBasin-005` — official Lean 4.35.0, exit 0, olean
  produced; only unused-section-variable warnings, no error/sorry/admit.
- Audit: `build/Audit-001` — exit 0; all-owned scan `COUNT 16` in module
  `NativeShrinkBasin`, dependency set exactly
  `propext`, `Classical.choice`, `Quot.sound`; no owned axiom, unsafe, partial,
  or implementedBy declaration.  Exact `#check`s and
  `#print axioms native_mem_basin_iff_of_shrink` are in the audit log.
- `source/` contains exactly the compiled `NativeShrinkBasin.lean` and
  `Audit.lean`.

The previous failed `Probe.lean` bytes are preserved unchanged (sha256
`e4b8dcbdb246adf1510ce9a5510a43d308c417088932d5b2bf7f2c7d5fa2112f`) at
`build/Probe-before-guidance1.lean.txt`, together with the preserved failed
receipt/log `build/Probe-001.json` and `build/Probe-001.log`.  It is no longer
in the compiled source set.

## Scope

This supplies the actual D-to-E finite-shrink `indexZeroBasin` equivalence for
the original native `p/q` pair; it does not prove the consumer's good-pair
assembly, cancellation, or the original theorem.
