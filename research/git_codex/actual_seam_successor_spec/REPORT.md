# Exact next consumer: one marked atlas across the proved outside arcs

Read-only next-task specification, not another review or proof. Author seam proof: `beaac312e25981b114444a268d0c7ffe3d12c01e`; final report: `9d66c12bd40070b09e2190de46f23f56dcdf2c3f`. Preserve all frozen existing target/source bytes. The same author can add new modules to `research/git_claude/actual_three_stage_smooth_atlas/`.

**Dispatch:** construct the actual smooth atlas on the explicit open union below, retaining the original marked `innerOpenPoint`. This is a genuine enlargement of CP4 across every already proved outside-arc seam and into all depth-two child interiors. It does not close `seamAtlasTarget`, which additionally requires the entire local arc and both path junctions.

## Exact original footprint; no successful W or atlas input

Use the concrete proved `seamChart T w` and its existing `seamEps`, not a newly unrelated existential chart. Write a new definition, with existing namespace/open declarations, of the following literal set:

```lean
def outsideSeamSet (T : LevelTree) (v : Vertex T 1) :
    Set (ThreeStageLowSpineComplement T) :=
  depthOneSet T v ∪
    {x | ∃ w : Vertex T 2, (T.children 1 w).1 = v ∧
      (x.val ∈ blockIn T 2 w '' blockInterior (T.sign 2 w) ∨
       x.val ∈ Set.range (seamChart T w))}
```

This is the prescribed output space, not a hypothesis. If coercions require explicit subtype annotations, preserve this set exactly. The report's code is a specification and has not been compiled; the author must freeze the actual elaborated target before proving it.

New raw target, directly reusing the marked-chart type from the frozen seam target:

```lean
def outsideSeamAtlasTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (v : Vertex T 1),
    IsOpen (outsideSeamSet T v) ∧
    ∃ A : ChartedSpace (EuclideanHalfSpace 4) (outsideSeamSet T v),
      @IsManifold ℝ _ _ _ _ _ _ (𝓡∂ 4) ∞ (outsideSeamSet T v) _ A ∧
      (∀ x : outsideSeamSet T v,
        @ModelWithCorners.IsInteriorPoint ℝ _ _ _ _ _ _ (𝓡∂ 4) _ _ A x) ∧
      ∀ j : Fin (T.kinkCount 1 v),
        ∃ c : @PartialDiffeomorph ℝ _ Ambient _ _
            (EuclideanSpace ℝ (Fin 4)) _ _ Ambient _
            (EuclideanHalfSpace 4) _ 𝓘(ℝ, Ambient) (𝓡∂ 4)
            Ambient _ _ (outsideSeamSet T v) _ A ∞,
          annulus (collarWidth / 2) ⊆ c.source ∧
          ∀ (p : Ambient) (hp : p ∈ annulus (collarWidth / 2)),
            (((c.toPartialEquiv p : outsideSeamSet T v) :
                ThreeStageLowSpineComplement T) : BlockUnion T) =
              innerOpenPoint T v j (annulusMark p hp)
```

The construction must also export the actual atlas compatibility producers: each original CP3 chart restricted to this footprint and every concrete `seamChart T w` is a partial diffeomorphism into this **same A**, with its exact original forward value. In particular, package a seam partial diffeomorphism with source exactly `seamSrc (seamDelta T w) seamEps`, whose underlying quotient value is `seamChart T w` at every source point. Do not satisfy the marked-chart theorem by an unrelated smooth structure whose compatibility with the newly added charts is unproved.

The final expanded consumer should visibly quantify only T/hT/v and expose this exact footprint and original marked chart. No `SmoothFamily`, pre-existing smooth W, full-longitude nullity, or successful transition package may remain an input.

## Minimal proof leaves and exact existing suppliers

1. **Depth-two block openness is already immediately available.** `SeamQuotient.lean:327`, `isOpen_seam_blockUnion T w A B`, permits `A = ∅`. For any open `B ⊆ blockInterior (T.sign 2 w)`, its boundary side condition is the first disjunct; the parent condition is empty. Simplify the image union to obtain `IsOpen (blockIn T 2 w '' B)`. This uses the new actual quotient theorem and must not trigger a second broad quotient-openness project. With `DistinguishedTorus.isEmbedding_blockIn`, get the actual open embedding for restricted CP3 charts, as in `MarkedAtlas.lean:75–89`. Prefix/off-spine inclusion is `ThreeStageMeridian.depth2_mem` (also used in `SeamChart.lean:616`).

2. **The exact union is open and covered by actual charts.** Reuse `isOpen_depthOneSet` (`MarkedAtlas:66`), the preceding child-interior corollary, and `isOpenEmbedding_seamChart` (`SeamChart:599`). Pull back along the original complement inclusion. `seamChart_mem` (`:616`) supplies the actual codomain. Restrict parent CP3 charts off the closed spine exactly as `wSrc/wMap` do in `MarkedAtlas:92–179`; child interiors are supplied by the original depth-two blocks. Add one concrete seam chart for each child w. Filter empty source charts as CP4 already does; no nonempty premise may be silently assumed.

3. **Required local-overlap atlas producer.** Existing `BlockAtlas.SmoothFamily.trans` (`BlockAtlas.lean:98–105`) requires a globally `ContDiff ℝ ∞ τ`. This is stronger than the actual new seam inverse supply: the parent Q is only `ContDiffOn` its actual image, and the child's inverse uses the slit-plane argument. **Do not assert either Q globally smooth.** Add a local-overlap variant of the chart-family constructor, or build the charted space directly with `isManifold_of_contDiffOn`. For maps `map i : src i → M`, the genuine transition domain is

   ```lean
   {p : Ambient | ∃ hp : p ∈ src i,
       map i ⟨p, hp⟩ ∈ Set.range (map j)}
   ```

   Require/prove `ContDiffOn ℝ ∞ τ` only there, with `map i p = map j q → q.val = τ p`. Ordered pairs supply both directions. Reuse the existing `ambChart`, model conversion, and `transition_eq` arguments; generalize their necessary topology separately if their current types demand `SmoothFamily`. Actual overlap membership must be carried into the chain rule through the log/exp model conversion. No global extension lemma is needed.

4. **Literal seam/block transitions.** `SeamChart.lean:641,657` identifies the two open halves with the original outside charts via `parentCoord` and `childCoord`. Their smoothness and smooth local inverses are already the last clauses of `outsideArcSeamChart_holds` (`:710`, exact target `SeamTarget:134–163`). For CP2 disk-chart overlaps, use `KinkCharts.diskChart_eq_outsideChart` (`:406`) and `diskChart_outsideChart` (`:400`) to prove equality of the actual coordinates, then restrict these proved local coordinate maps. Do not replace an outside-image overlap by an unproved identity. A seam point with normal coordinate zero lies on the original block boundary, so it is absent from block-interior charts; use this to separate the two open half cases.

5. **Seam/seam and different-block overlaps.** Prove the actual overlap cases using original quotient/region separation and original attaching-tube disjointness. Same seam chart has identity transition by its injectivity. Distinct child seams have no overlap if the inherited disjointness hypotheses/theorems indeed cover the full chosen collars: show this from actual maps. In a parent-half equality, normalize the nonzero radial normal coordinate back to `normalRadius` to recover an equality of the original attaching-tube points before applying separation. Do not infer disjoint collars from disjoint seam cores alone. If the fixed common `seamEps` gives an overlap, prove its true local transition, or use a covering restriction of the original seam charts retaining the exact union; do not change the footprint silently.

6. **One atlas and unchanged mark.** Use the local-overlap result with the actual chart family, then reproduce the existing `markFwd/markInv` and `gMap_markFwd` calculation (`MarkedAtlas:219–284,360`) in the included parent chart. The source annulus stays `collarWidth/2`, all original angle/radial parameters are pointwise unchanged, and the same `innerOpenPoint T v j` is returned. Export exact seam/chart maps into this atlas, and compile an expanded raw consumer and owned std3/safety gate.

## Why this is the correct next consumer and what remains

The existing frozen `seamAtlasTarget` (`SeamTarget.lean:166–188`) needs depth-one interiors, all depth-two interiors, **all** interior corrected seam points, and the marked chart. This task supplies the first two and the proved outside-arc portion of the third in one compatible atlas. It closes the genuine compatibility/assembly gap around the newly sealed seam chart; it does not manufacture an irrelevant abstract atlas.

The immediate subsequent geometric producer remains **local-arc and junction smoothing**: the original attaching tube includes the PL clamp, concave-corner lateral homeomorphism and both Path.trans junctions. The outside chart covers only `1/2 < τ < 1`; neither endpoint nor the entire other arc follows by closure. Retain the same quotient and exact corrected marks. A proof must construct genuine new collar charts and smooth transitions on their overlaps, not assume the original piecewise formula is smooth or simply glue the old CP3 atlases.

The original `immersedCap_holds` consumer needs a working smooth interior containing the **whole actual null homotopy**. Its longitude traverses both arcs and passes through the depth-two blocks. Thus this partial atlas alone supplies no cap nullity, algebraic dual, embedded disk, DET or standardness. The full main target additionally requires depth-0 seams and physical boundary/corner charts. Those remain distinct obligations.

Acceptance for this continuation: raw target frozen and proved, actual chart compatibility plus the exact marked consumer proved, existing source bytes preserved, official Lean compilation and owned-declaration axiom/safety receipt. No existing proof was recompiled or mathematically reviewed in preparing this dispatch specification.
