# Actual finite chart readings and sign invariance

Namespace `Poincare4D.FiniteChartSignInvariance`. The four proof sources and eleven frozen raw dependencies are recorded exactly in `source-freeze.json`; none of the canonical or dependency sources is edited.

## Genuine coordinate inverse, not a supplied germ

`ActualChartRead.lean` constructs `chartRangeHomeomorph` from the actual open embedding `chartMap`. `coordinateRead` is its genuine inverse coordinate on the actual range and zero outside that range. This harmless total extension avoids a nonempty-chart or global inverse assumption. `coordinateRead_chartMap` proves the actual readout formula.

`coordinateRead_transition` obtains the coordinate equation from the already proved complete overlap formula. For a genuine surface map `u`, continuity at its parameter and the openness of both chart ranges prove that `u` stays in the overlap on a neighborhood. Consequently `eventually_coordinateRead_transition` proves

```text
coordinateRead j ∘ u =ᶠ[𝓝 x] transition i j ∘ coordinateRead i ∘ u.
```

This equality is a conclusion, never a hypothesis. `hasFDerivAt_coordinateRead_transition` uses actual eventual equality and the chain rule to transfer a derivative of the first read to the real second inverse read. For two actual surfaces meeting at the point, `derivativeFrame_coordinateRead_transition` and `actual_coordinateRead_frame_invariance` prove exact ordered-frame transport, equality of determinants, and equality of native integer `SignType.sign` values. This closes the distinction between a formal transition composite and a genuine inverse coordinate reading.

## Actual finite field and core consumers

`ActualZeroRead.lean` extends the actual source-disk parameter maps to the whole plane by `diskPoint`; the extension equals the original parameter on the disk and is continuous at every interior point. Its behavior outside the source disk is not differentiated or given geometric meaning. `fieldSurface` and `coreSurface` are compositions with the actual `fieldPush` and `coreDisk`.

Boundary nonvanishing and nonzero whole-hole values prove each normal zero lies in the genuine outside open region. The existing full zero-neighborhood formulas then prove `zero_coordinate_germs` for the actual inverse readings. Thus `zero_read_sign_eq_count` derives, in every containing physical chart, the same native determinant sign as the actual count parameter. No desired coordinate germ is passed in.

`ActualCrossRead.lean` uses the actual translated source parameters `center a + z`. Their norms are proved strictly inside the source disk. Whole-hole constancy supplies the actual pushed sheet's affine expression on a whole open ball. The actual opposite core sheet has its own full open-ball expression at `planeTwist (sign a.1) w`. `crossing_surface_values` proves the two actual maps meet at the actual crossing point, and `crossing_coordinate_germs` proves both true inverse readouts. `crossing_read_sign_eq_count` applies the generic genuine-read transport, preserving precisely the native determinant sign of the actual ordered crossing frame.

## Any containing physical chart at every intersection

`ChartReadCount.lean` defines the actual two surface maps and their parameter values for every `FiniteSignedCount.Index n f`. `readFrame` differentiates the actual inverse readings of those maps. `readFrame_sign_eq_pointSign` treats zeros and crossings using the proved actual germs.

`exists_containing_chart` derives a containing physical chart for every parameter: outside at a normal zero and local at a crossing. No cover or chart-existence input is added. `signedCount_eq_chartRead_sum` allows any containing physical chart choice at each actual point and proves the resulting native-sign sum equals the previously defined actual signed count. Injectivity and exact image classification of that prior count ensure one parameter per geometric point.

With finitely many zeros, `chartRead_sum_eq_normalIndex` gives

```text
∑ᶠ p, sign(det(actual inverse-coordinate read frame at p))
  = ComplexNormalIndex.normalIndex (outerRadius n) f
      + 2 * ∑ k : Fin n, (if sign k then -1 else 1).
```

There is no `n > 0`, nonempty zero set, or nonempty intersection hypothesis. The `n = 0` and empty-index cases remain valid. Differentiability at each zero is needed for its actual derivative readout; nonzero zero determinants are not needed for sign transport itself, which also retains the native zero sign of a degenerate frame. Applying a topological degree or regular-intersection interpretation still requires the corresponding regularity hypotheses from those separate theorems.

## Verification and scope

The batch has **39** public declarations (9/11/10/9), and all four complete sources first compiled with official Lean 4.35.0 and empty diagnostics. `python3 research/finite_chart_sign_invariance/verify.py` freshly rebuilds all eleven raw dependencies and all four new sources into this batch's own objects, audits every public declaration, scans forbidden tokens/unresolved imports, and tracks actual recursive import headers, configurations, manifests and checkers before/after. The authoritative result is `evidence/verification.json`; this is the author gate, distinct from independent review.

The result concerns the complete **intrinsic-interior physical atlas** already proved for the actual finite quotient. It does not assert differentiability or oriented compatibility of arbitrary compact half-space charts at boundary/corner points, invariance under changing the immersed maps or arbitrary ambient perturbations, preferred/zero framing, or an infinite Casson-handle standardness result.
