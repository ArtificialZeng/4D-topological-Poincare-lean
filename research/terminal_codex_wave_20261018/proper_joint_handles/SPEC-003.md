# Resume 003: native regular-slab transverse field

## Exact existing supplier and consumer

`Poincare4D.ProperJointHandles.exists_actual_joint_slab_handles` supplies one unchanged actual U/W/g/f₀/f₁ and original controlled exhaustion, with smooth functions, compact sublevels, and actual open product neighborhoods NB/NT. Native W is `ProperCobordism.CappedCylinder (U : Set P)` with `CappedBoundary.cappedChartedSpace U`. `CappedBoundary.boundary_eq_ends` identifies its entire boundary with the two genuine ends.

For real a<b, the new geometric hypothesis is genuine regularity of all three actual restrictions at EVERY point with value in [a,b], together with compactness of the actual original slab. No regular flow, transverse field, slab product, or nonempty level witness is input as a substitute for this data. Empty strata/levels will not be silently introduced; the actual preimages remain unchanged.

The native reference `DifferentialGeometry.Topology.exists_regular_band_homeomorph` in `Topology/Morse/Strip/RegularBand.lean` constructs `(g ⁻¹' {a}) × Icc a b ≃ₜ (g ⁻¹' Icc a b)` with the full g-level formula. Its field/completeness pipeline is boundaryless. `Morse.levelSetCollarHomeomorph` in `RegularLevel/NoCriticalValues.lean` likewise genuinely covers the whole slab but requires a boundaryless compact-support flow producer. Neither can currently be instantiated on W. `RegularLevel/VectorField.lean` supplies end-local normalized fields on the boundaryless P and U; its partition-of-unity algebra can apply to native W once genuine boundary-tangent local fields are constructed. This is the first missing input attacked here.

## Intended nonvacuous producer

With P a smooth Hausdorff sigma-compact four-manifold, U open, the native J=(𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1) on W, and actual g/f₀/f₁ as above, construct

```
∃ V : (z : W) → TangentSpace J z,
  ContMDiff J J.tangent ∞ (fun z => ⟨z,V z⟩) ∧
  IsCompact (tsupport V) ∧
  (∀ z, g z ∈ Icc a b → dg_z(V z) = -1) ∧
  (∀ z, -1 ≤ dg_z(V z) ∧ dg_z(V z) ≤ 0) ∧
  (∀ z ∈ range bottom ∪ range top, dheight_z(V z) = 0)
```

The geometric local construction at the ends is horizontal lifting of actual smooth end unit-speed fields through the native product/open-subtype atlas; the original identities g=f₀+t and g=f₁+1-t prove normalization and tangency. Interior fields use genuine interior charts, never a boundaryless atlas on W. Smooth partition of unity gives a compact-support field and preserves the linear normalization/tangency equations.

## Scope and remaining exact gap

If proved, this field supplies the missing geometric input to a boundary-preserving ODE/completeness theorem and then the level-preserving entire-slab product. That ODE theorem is not a current consequence of merely having a smooth compactly supported field on a manifold with boundary. Its need is recorded immediately in resume-003/progress.json. A local attachment homeomorphism to lower-sublevel union one handle is not the full slab. Completed old source/evidence files are read-only; all new proof, compilation and audit files remain in this assigned directory under distinct names or resume-003/.
