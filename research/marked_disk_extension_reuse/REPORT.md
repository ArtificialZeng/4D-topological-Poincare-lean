# Reuse audit: extending a fully marked boundary disk

Read-only audit by `cell_stretching`, 2026-10-17 local time. No mathematical source, canonical source, reference source, configuration, or generated object was changed for this investigation. Source reading is distinguished below from an independently compiled import.

## Best directly relevant interface

The strongest nearby topological helper is **not** merely the disk-image move:

```lean
-- DifferentialGeometry/Topology/Homeomorph/PlanarExtension.lean:91–96
OpenPartialHomeomorph.exists_homeomorph_eqOn_closedBall
  (e : OpenPartialHomeomorph Plane Plane)
  (x : Plane) {r : ℝ} (hr : 0 < r)
  (hs : closedBall x r ⊆ e.source) :
  ∃ F : Plane ≃ₜ Plane, EqOn F e (closedBall x r)
```

Here `Plane` is the actual real two-dimensional plane used by the planar Jordan library. The theorem preserves the **entire closed-disk function**, not just its range or boundary. Its proof first extends the frontier parametrization using planar Schoenflies, then constructs the discrepancy homeomorphism of the whole compact disk. Because that discrepancy fixes its frontier, `extendById` corrects the original extension on the whole disk. This addresses precisely the otherwise missing normal-disk parameter agreement.

The more general preceding theorem, lines 33–75, is
`OpenPartialHomeomorph.exists_homeomorph_eqOn_of_isJordanCurve_frontier`: for a compact planar set `K`, a Jordan frontier, nonempty interior, and `K ⊆ e.source`, it gives a global planar homeomorphism agreeing with `e` on all of `K`.

At the time of this audit, `PlanarExtension.olean` was absent from the actual reference generated-object directory. This audit read the complete source but did **not** compile it or certify its dependency closure. `supported_avoidance` is separately assigned that build/probe. No unresolved compatibility claim is hidden here.

## Why JordanDiskMove alone does not preserve the marking

`DifferentialGeometry/Topology/Homeomorph/JordanDiskMove.lean:80–86` proves

```lean
Homeomorph.exists_image_closed_region_eqOn_compl
  (hC : IsJordanCurve C) (hD : IsJordanCurve D)
  (hU : IsOpen U) (hc : IsPreconnected U)
  (hCU : closure (inside C) ⊆ U)
  (hDU : closure (inside D) ⊆ U) :
  ∃ e : Plane ≃ₜ Plane,
    e '' closure (inside C) = closure (inside D) ∧ EqOn e id Uᶜ
```

This supplies useful support control in a connected open region. It does **not** state `∀w, e (endDisk w) = standardDisk w`. A disk-image equality leaves an arbitrary disk self-homeomorphism in its parameterization. Reusing it therefore requires a separate actual parameter correction. Its object was also absent; no fresh build was performed by this reviewer.

## Shortest promising marked reuse chain

1. Consume the actual lateral two-dimensional chart under construction by `geometry_replacement`. It must be an actual open partial homeomorphism of the co-core boundary, with the entire allowed closed disk in its source and pointwise equality with the existing `tubeCutDisk` marking. A center formula or an image equality is insufficient.
2. Choose an actual point of that boundary sphere outside the marked disk. Compose the lateral chart with genuine punctured-sphere planar coordinates omitting that point. This yields an `e : OpenPartialHomeomorph Plane Plane` with the closed-disk source inclusion required above.
3. Apply `exists_homeomorph_eqOn_closedBall`. The resulting planar `F` retains every disk parameter. Extend it to a two-sphere homeomorphism by one-point compactification and conjugate back to the two actual sphere models.
4. Apply the already available radial/Alexander extension to obtain a three-ball homeomorphism with the **same pointwise boundary formula**. Conjugate with the actual co-core ball parameterization. The intended final equation remains `J (tubeCutDisk w) = chosenStandardFace w` for every original closed-disk parameter `w`.
5. Only after those exact equations have been established, use the existing adjunction/homeomorphism machinery to compare the actual joining quotient with a concrete standard two-ball/dumbbell model. This audit has not constructed that standard union model or its homeomorphism to a ball.

The relevant existing compactification helpers are:

- Mathlib `Topology/Compactification/OnePoint/Basic.lean:627–635`, `Homeomorph.onePointCongr (F : X ≃ₜ Y) : OnePoint X ≃ₜ OnePoint Y`. It genuinely extends the given map; it is not an arbitrary isomorphism of compactifications.
- Mathlib `Topology/Compactification/OnePoint/Sphere.lean:25–30`, `onePointHyperplaneHomeoUnitSphere (hv : ‖v‖ = 1) : OnePoint (ℝ ∙ v)ᗮ ≃ₜ sphere (0:E) 1`, constructed from actual inverse stereographic coordinates.
- The same file, lines 34–47, `onePointEquivSphereOfFinrankEq (h : finrank ℝ V + 1 = Fintype.card ι)`. It supplies a sphere homeomorphism but chooses a linear identification internally. For marked comparison it is essential to use that **same** identification when defining the planar partial map and when conjugating its compactified extension.

The compactified-sphere assembly in steps 2–3 is a **remaining proof obligation**, not a theorem found already packaged in the reviewed sources. It needs the actual omitted point, full source inclusion after changing charts, and pointwise finite-coordinate formulas. In particular, one must not choose an unrelated abstract plane-to-sphere homeomorphism at the end and infer agreement from equal image sets.

## Already compiled ball-boundary extension

The reference `DifferentialGeometry/Topology/Homeomorph/SphereExtension.lean:69–79` provides

```lean
closedBallHomeomorphExtension
  (f : sphere (0:E) 1 ≃ₜ sphere (0:F) 1) :
  closedBall (0:E) 1 ≃ₜ closedBall (0:F) 1

closedBallHomeomorphExtension_apply_sphere f x :
  closedBallHomeomorphExtension f ⟨x, sphere_subset_closedBall x.property⟩ =
    ⟨f x, sphere_subset_closedBall (f x).property⟩
```

The radial extension is a proved actual homeomorphism and preserves all prescribed sphere values. Its generated object exists and this module is already used in the verified canonical closure. Canonical `Poincare4D/CellBoundaryExtension.lean:65–111` already conjugates this construction to arbitrary **given actual** closed-ball parameterizations: `extendBoundaryHomeomorph`, `extendBoundaryHomeomorph_apply_boundary`, and `exists_cell_homeomorph_extending_boundary` retain both forward and inverse pointwise boundary equations. That canonical object also exists. These interfaces need a homeomorphism of the **whole boundary sphere**, so they do not by themselves solve the single marked disk extension.

## Existing ball-gluing result has genuine PL hypotheses

`DifferentialGeometry/Topology/PiecewiseLinear/BallGluing.lean:53–68` contains

```lean
isPLBall_union_of_inter_isPLBall_two
  (h₁ : IsPLBall 3 C₁) (h₂ : IsPLBall 3 C₂)
  (hD : IsPLBall 2 (C₁ ∩ C₂))
  (hD₁ : C₁ ∩ C₂ ⊆ frontier C₁)
  (hD₂ : C₁ ∩ C₂ ⊆ frontier C₂) :
  IsPLBall 3 (C₁ ∪ C₂)
```

The preceding theorem at lines 16–21 uses finite simplicial complexes and the corresponding boundary complexes. `PiecewiseLinear/SphericalDiskExtension.lean:65–84` supplies a fully marked disk extension, but requires finite PL three-balls, a PL boundary two-ball, and an `IsPLHomeomorphOn` of the marked disk.

These are authentic gluing/parameter-preserving results, but current arbitrary gauge homeomorphisms and trigonometric lateral charts have **not** been shown to be PL. Thus neither result is directly instantiable with the actual current feet merely because they are topological three-balls. Their generated objects were absent. The smooth `Handle/BallPairExtension` and `BallTwoDiskExtension` alternatives similarly require genuine smooth partial diffeomorphisms and side/orientation contracts; they cannot be fed the current topological charts without additional proofs.

The scoped search therefore found a strong fully marked **planar extension** and a ready **whole-sphere-to-ball extension**, with a small but real punctured-sphere assembly between them. It did not find an already compiled, assumption-free topological theorem that turns the present actual joining quotient into a three-ball solely from the current range equalities. No new Lean proof was added and no gluing, framing, or original four-dimensional theorem is claimed complete by this audit.
