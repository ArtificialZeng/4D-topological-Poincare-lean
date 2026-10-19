# CX-ACTUAL-REGULAR-MIDDLE-LEVEL — exact first ambient producer

Owner: Codex. Exclusive scope: `research/git_codex/actual_regular_middle_level/`.
Status: AUTHOR_VERIFIED after actual official-4.35 source compilation and all66-owned standard-axiom gate. Specification below was pinned and sent to root before proof. No architecture or completion percentage changed.

## Real consumer and audit boundary

The 2026-10-20 Whitney audit labels the missing actual four-dimensional level atlas **W02**; W03 is the subsequent actual algebraic intersection interface. This module supplies the interior-only four-dimensional ambient needed before W03 can even be instantiated. The original W is always `ProperCobordism.CappedCylinder U`; it is not replaced by an abstract working four-manifold, a Euclidean product factor, or a boundaryless atlas on all W.

The first exact underlying point set, with its inherited subspace topology, is:

```lean
abbrev InteriorLevel (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ) (c : ℝ) :=
  {w : CappedCylinder (U : Set P) //
    g w = c ∧ NativeComparisonTransport.nativeModel.IsInteriorPoint w}
```

With `[TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]`, the desired POINTWISE producer is:

```lean
theorem exists_actual_interior_level_chart
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (c : ℝ) (w : InteriorLevel U g c)
    (hreg : ¬IsCriticalPointAt nativeModel g w.val) :
    ∃ e : OpenPartialHomeomorph (InteriorLevel U g c) Euclidean4,
      w ∈ e.source
```

There is no desired chart, submersion, flow, product, fundamental-group or dual-sphere certificate input. The actual project definition is `IsCriticalPointAt I g w := mfderiv I 𝓘(ℝ,ℝ) g w = 0`.

A GLOBAL atlas may assume precisely that every point of this literal interior level is regular:

```lean
(hreg : ∀ w : InteriorLevel U g c,
  ¬IsCriticalPointAt nativeModel g w.val)
```

Then construct a `ChartedSpace Euclidean4 (InteriorLevel U g c)` and its compatible `IsManifold 𝓘(ℝ,Euclidean4) ∞` structure, or first use the explicitly equivalent four-dimensional `MorseModel 4` model and prove the Euclidean4 local charts. Smooth inclusion back into original W must use this same atlas.

## Reuse route (no new implicit-function theorem)

1. `DifferentialGeometry.Manifold.intrinsicInterior` is the actual open native interior; the reference `interiorChartedSpace`/`interiorIsManifold` change the model ONLY on that open subset. `MFDeriv.Interior` proves the derivative agrees with the original native derivative there.
2. Reference `RegularLevel.Coordinates.exists_product_coordinates_of_contMDiffOn` is the actual derivative/IFT local normal-form producer; `RegularLevel.Collar.LevelAtlas.levelChartedSpace` and `levelIsManifold` provide its genuine regular-level atlas. Their boundaryless condition is discharged on the actual open interior, never asserted on all W.
3. The output is transported through the literal subtype homeomorphism; Euclidean4 and `MorseModel 4` are continuously linearly equivalent.
4. Pointwise construction uses a real local derivative neighborhood or the pointwise IFT, not an invented global noncriticality assumption. A nonvacuous resident test will use P=Euclidean4, U=univ and the actual height level 1/2, including a proved original nonzero derivative.

## Remaining cases intentionally not claimed

The entire level `{w // g w = c}` may meet bottom(P) or top(U). A level with boundary needs its actual halfspace atlas and end-transversality, separately from the interior-only result. This work does not prove connectedness, π₁-goodness, dual spheres, immersion/transversality of Whitney disks, complement group control, DET or handle cancellation.

## Sources / validation

Mathematics: the regular-level (submersion/implicit-function) theorem. Exact existing formal sources: `DifferentialGeometry/Topology/Manifold/InteriorAtlas.lean`, `MFDeriv/Interior.lean`, `RegularLevel/Coordinates.lean`, `RegularLevel/Collar/LevelAtlas.lean`; actual native W and boundary from `Poincare4D/Freedman/Proper/CappedBoundary.lean`.

Validation: official pinned Lean 4.35.0 source compilation, all-owned standard-three-axiom audit, actual toy resident. Reuse frozen dependencies; no whole-library rebuild. Coordinate the shared C index before proof+handoff commits.
