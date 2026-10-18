# Dumbbell image boundary and Brown collar: interface audit

Read-only audit, 2026-10-17. No Lean, reference, canonical, or configuration source was changed; no compilation was run for this task. The accepted main baseline supplied by root is canonical 461 / 7845 queries. The newer `cocore_standard_attachment` sources were read as candidate consumers, not independently certified by this report.

## Conclusion

The actual closed embedding `CutDumbbell.sphereBall : closedBall (0 : E3) 1 → S3` is sufficient, mathematically, to derive its ambient interior and frontier:

```lean
e '' {x : closedBall (0 : E3) 1 | (x : E3) ∈ ball 0 1}
  = interior (Set.range e)
e '' {x : closedBall (0 : E3) 1 | (x : E3) ∈ sphere 0 1}
  = frontier (Set.range e)
```

These are the correctly typed statements for a map defined only on the closed ball. They are not yet proved for the new dumbbell in the files inspected. There is a short existing invariance-of-domain interface for the first equality; compactness and injectivity then give the second. Neither equality gives an exterior collar or local flatness. Brown's existing terminal theorem requires an actual two-sided height collar, so the remaining geometric obligation cannot be discharged just by calling the new closed-ball homeomorphism a standard ambient ball.

## 1. Actual input and the shortest interior comparison

`research/cocore_standard_attachment/DumbbellBall.lean:114–125` defines the actual `sphereBall`, proves `isClosedEmbedding_sphereBall`, and identifies its range with the original `sphereInclusion`. Its formulas at lines 127–139 retain the original whole tube and both whole feet. Thus the object to which the following argument applies is the actual union in the same `S3`, not an abstract replacement space.

The most economical existing lemma is in

`stable435/differential-geometry/DifferentialGeometry/External/ClassificationOfSurfaces/Topology/InvarianceOfDomain.lean:744`:

```lean
mem_interior_range_of_eq_of_mem_interior_range_of_isInteriorPoint
    (I : ModelWithCorners 𝕜 E H) [HasInvarianceOfDomain E]
    {X : Type*} [TopologicalSpace X]
    {f g : X → M} (hf : Topology.IsEmbedding f)
    (hg : Topology.IsEmbedding g) {x : X}
    (hx : f x ∈ interior (Set.range f))
    (hxi : I.IsInteriorPoint (f x)) :
    g x ∈ interior (Set.range g)
```

The surrounding section supplies `[ChartedSpace H M]` and the usual model-space instances. Despite its long name, the theorem has no `f x = g x` hypothesis: the displayed statement is the entire additional data. Its proof actually constructs a local map using `hf.toHomeomorph.symm`, proves it continuous and injective, and invokes invariance of domain. It is not an interior-preservation assumption.

For the present `M = S3`, use its boundaryless `E3` model and `BoundarylessManifold.isInteriorPoint`. Take `X = closedBall (0 : E3) 1`; let `g` be the new `sphereBall` and `f` the restriction of one already constructed `CocoreBallNeighborhood.ambientChart negative b : E3 → S3`. The latter is a genuine entire-space open embedding (`Poincare4D/CocoreBallNeighborhood.lean:25`) and its whole closed-ball range is the actual foot (line 54). The already proved `preimage_interior_foot` at line 76 says precisely that its corresponding point is in the foot's ambient interior iff its parameter is in `ball 0 1`. Apply the comparison lemma in both directions. This yields, for every `x : closedBall 0 1`,

```lean
sphereBall negative x ∈ interior (Set.range (sphereBall negative))
  ↔ (x : E3) ∈ ball 0 1
```

Every point of `interior (range e)` is in `range e`, so this pointwise equivalence immediately gives the first set equality above. This avoids implementing another local inverse/chart proof in the new consumer. Alternatively, the wrappers `isOpen_image_of_continuousOn_injOn` and `isOpenMap_of_continuous_injective` in `Topology/InvarianceOfDomainManifold.lean:44,78` support the usual two applications of invariance of domain, one to the ball interior and one to the inverse on the ambient interior of the image.

### Build-status qualification

Both the comparison lemma and those wrappers were fully read, but at audit time their normal official generated `.olean` files were absent. In particular, the external invariance-of-domain module, `Topology/FixedPoint/Brouwer`, and `Topology/InvarianceOfDomainManifold` must be built and checked before treating this route as verified reuse on stable 4.35. The Brouwer wrapper supplies a proved `BrouwerFixedPoint` instance, not an extra mathematical assumption; nevertheless its compilation has not been established here. The report's `read_only_evidence.json` records the exact observed cache status and source hashes.

## 2. Frontier follows without a collar

The image `D = range e` is compact because its source is the actual finite-dimensional closed ball, and is closed because `S3` is Hausdorff. Injectivity and `closedBall_sdiff_ball` identify the image of the source sphere with `D \ image(openBall)`. With the interior equality established, `IsClosed.frontier_eq` gives `frontier D`.

This final set calculation is already implemented for each individual actual foot in canonical `Poincare4D/CocoreBallNeighborhood.lean:105–108` (`image_sphere`). Its whole-space `image_openBall` proof is at lines 83–101. That file is a useful exact pattern, but it relies on an actual ambient open embedding extending the complete foot. A general `sphereBall` has no such extension in its present contract; one cannot reuse its proof by merely replacing the function name.

Do not confuse interiors in the source closed-ball subtype or in `range e` with the ambient interior in `S3`. In particular, `e` is a homeomorphism onto its range, but `Homeomorph.image_interior` applied to that homeomorphism concerns the range's subspace topology. It would not prove the equality required here.

## 3. Brown's exact actual input

The already built reference terminal is
`Topology/Schoenflies/BrownSchoenflies.lean:182–191`, namespace `DifferentialGeometry.Topology`:

```lean
exists_side_disks_of_height_collar
    (eX : X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
    (t : X → ℝ) (ht : Continuous t)
    (Φ : (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × SuspensionInterval) ≃ₜ
      {x : X // t x ∈ Icc (-1 : ℝ) 1})
    (hΦ : ∀ p, t (Φ p).val = (p.2 : ℝ)) :
    (∃ e : Disk (m + 1) → X, IsClosedEmbedding e ∧
      range e = {x | t x ≤ 0} ∧ e '' diskSphere (m + 1) = {x | t x = 0}) ∧
    (∃ e : Disk (m + 1) → X, IsClosedEmbedding e ∧
      range e = {x | 0 ≤ t x} ∧ e '' diskSphere (m + 1) = {x | t x = 0})
```

Ambient assumptions are `[MetricSpace X] [CompactSpace X]`. For the present `S3`, specialize **`m = 2`**, so the cross section is `S2` and the resulting sides are `Disk 3`. To recover the actual dumbbell and its complementary closed side, the application also needs the proved identifications

```lean
{x | t x ≤ 0} = D
{x | t x = 0} = frontier D
```

Then the other side is `{x | 0 ≤ t x} = (interior D)ᶜ`. This last equality is not an input to Brown: it follows from the two actual level-set identities and continuity/sign decomposition.

`CollaredSphereMap.lean:9–18` derives the sphere-collapse map from these actual height-collar data. Its fiber classification is proved; there is no hidden theorem extracting `Φ` from an arbitrary closed-ball embedding. `Schoenflies/CollarRescale.lean:26–45` only rescales an already proved positive-width height collar; it does not construct one.

## 4. Shortest geometric bridge, and what remains

There are two useful routes, in increasing strength of the new construction.

1. Construct a real exterior half collar, agreeing with the **whole** source-boundary parameterization of `sphereBall`, with image on the exterior side. The given ball parameterization already supplies the interior radial half collar. Glue the two along the exact `S2` marking; prove continuity, injectivity, and an actual ambient-open product neighbourhood. Invariance of domain can prove openness for the resulting continuous injective map from `S2 × (-η,η)` to `S3`. A compact smaller band, with the actual side classification, then permits the continuous global height to be pasted with constants outside the band. This is a real construction obligation; the common collar map, complete boundary marking, exterior-side property, and band inverse must be proved from the tube/foot seam coordinates.
2. If it is easier to construct a whole ambient chart `φ : E3 → S3` with `IsOpenEmbedding φ` and `φ '' closedBall 0 1 = D`, canonical `FlatCellHeightCollar.exists_flatCell_height_collar` (`:255–264`) already constructs `t`, the full closed-band homeomorphism, the height identity, and both exact level sets. Its formula is `φ ((1+s/2) • z)` (`:237`). This route is verified for actual flat charts; the required extension of the new whole dumbbell has **not** been established by its ball homeomorphism.

The individual feet have whole ambient charts (`CocoreBallNeighborhood`), and the tube has actual product coordinates. These do not yet give one compatible exterior collar across the two attaching seams. The supported agent's new seam-coordinate construction addresses precisely that missing geometric comparison. A one-sided collar lying wholly inside `D`, obtainable by radial coordinates, does not address it.

The half-space wrapper `Topology/HalfSpaceInvarianceOfDomain.lean:132–138` is not a way to infer boundary compatibility: its hypothesis already is `∀ x ∈ U, (f x).2.val = 0 ↔ x.2.val = 0`. Likewise the smooth two-sided collar utilities read in `Manifold/SphereCollarCoordinates.lean` start with a genuine `SmoothTwoSidedCollar`; smoothness and such a collar cannot be inferred from the current topological gauge/Alexander constructions.

## Scope and next smallest deliverable

The immediate short formal consumer is the pointwise interior equivalence and the two displayed image equalities for the actual `sphereBall`, after the scoped invariance-of-domain dependency is genuinely built. It will identify the exact boundary to which seam charts must apply. It will not prove that this boundary is locally flat, bicollared, unknotted, or that its complementary side is a ball. For Brown, the next substantive construction is the exterior collar across the actual tube/feet seams, with full boundary marking; the arbitrary embedded-ball contract alone is insufficient.

This audit neither proves the complete 4D theorem nor changes the existing status of the parent Kirby comparison or Casson-handle standardness.
