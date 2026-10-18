# Actual index-two original embedding to bounded relative family

This is a new four-source batch, separate from the frozen and root-independently accepted `TwoSideDoubling` / `RelativeTwoSideTorus` batch. None of those two sources or their records was edited. This batch is authored by geometry_replacement; its author fresh gate is not claimed as a nonauthor independent review.

## Original geometric input

Namespace `EdwardsKirbyMultiHandle`:

```
Spatial2 := Fin 2 → ℝ
Source2 := (Side × Side) × closedBall (0 : Spatial2) 4
Space2 := (Side × Side) × Spatial2
sideBoundary b := |b.1|=1 ∨ |b.2|=1
Emb2 := {e : C(Source2,Space2) //
  Injective e ∧
  (∀p, sideBoundary (e p).1 ↔ sideBoundary p.1) ∧
  (∀p, sideBoundary p.1 → e p=inclusion2 p)}
```

The actual topology is unchanged and the parameter topology is the original compact-open subtype topology. Compact source and Hausdorff target give `isClosedEmbedding_embedding2` for every original input. Nothing requires either side coordinate to be preserved at interior points: e can mix the two side coordinates and the two free spatial coordinates. This matches the paper's k=2,n=2 standard cube; p65 explicitly sets Bⁿ=[−1,1]ⁿ. `inclusionEmbedding2` is an actual element, with no separate nonemptiness field.

The parameter is the **uncollared** original Emb2. No collar deformation or presumed final cylinder/homeomorphism/extension is an input of this batch.

## Construction actually consumed

1. `IndexTwoModel.lean` transports the accepted actual planar alpha through the explicit sup-norm linear isometry `(x,y) ↦ ![x,y]`. It proves injectivity, openness, radius4 bounds, and literal central radius3 agreement. Product with the whole real side square remains an actual open embedding; no corner-manifold charts or desired open-image condition are supplied. The same source defines the real original spatial-error open neighborhood, containing inclusion, with error<1/4 on **every** point of Source2.
2. `IndexTwoConjugatedFamily.lean` constructs the inverse of the actual alpha-product image homeomorphism. An actual compact-open neighborhood makes the original entire alpha-cylinder image lie in that open range. Further actual compact-open conditions give height error≤1/100 and send the closed central radius2 handle into free-spatial norm<3. `indexTwoConjugatedFamily` is the original map conjugated by this actual image inverse. Its exact formula, fibre injectivity, full union-of-four-sides fixation and boundary-membership equivalence are proved from the original Emb2 fields.
3. `IndexTwoTorusFamily.lean` feeds that **constructed** cylinder family to the independently accepted `relativeTwoSideCylinderTorusHomeomorph`. It yields an actual homeomorphism of SidePair×T², with joint forward/inverse continuity, fixation of the entire attaching-boundary times T², original inclusion identity, and the actual covered equation on the whole closed radius2 handle. The only periodized family input left explicit in the older two-source theorem has therefore been removed here.
4. `IndexTwoBoundedLift.lean` takes the native (-1,1) small-chart representative of the two free spatial displacements. Both side outputs remain actual real coordinates from the torus homeomorphism. The inverse uses that same torus inverse and subtracts the same small displacement; exact covering identities prove two inverse laws. Compactness produces a genuine uniform small-lift neighborhood. The real side square is never quotiented or treated as an external parameter.

## Exact downstream API

`indexTwoLiftParameters` is open in `indexTwoEmbeddingNeighborhood`, which is itself open in the original Emb2 and contains `inclusionEmbedding2`.

```
indexTwoLiftOriginal : C(indexTwoLiftParameters, Emb2)
isOpenEmbedding_indexTwoLiftOriginal
indexTwoLiftOriginal_inclusion
indexTwoLiftOriginal_spatial_error p x :
  ‖((indexTwoLiftOriginal p).1 x).2-x.2.val‖ < 1/4

indexTwoBoundedLift p : Space2 ≃ₜ Space2
continuous_indexTwoBoundedLift
continuous_indexTwoBoundedLift_symm
indexTwoBoundedLift_spatial_bound p x :
  ‖(indexTwoBoundedLift p x).2-x.2‖ ≤ 1
indexTwoBoundedLift_dist_bound p x :
  dist (indexTwoBoundedLift p x) x ≤ 2
indexTwoBoundedLift_fixes_sides p x (hx : sideBoundary x.1)
indexTwoBoundedLift_symm_fixes_sides p x hx
indexTwoBoundedLift_inclusion
indexTwoBoundedLift_central p q :
  indexTwoBoundedLift p (inclusion2 (indexTwoCubeTwoInFour q)) =
    (indexTwoLiftOriginal p).1 (indexTwoCubeTwoInFour q)
```

The last equation holds on the entire closed radius2 free-spatial handle, including both side boundaries and all corners. The covered equality alone is not used as literal equality: the independent original whole-source error<1/4 identifies the unique real small representative in both free coordinates. The distance≤2 bound includes **both moving side coordinates**; it does not incorrectly bound either of them by the small free-spatial error.

## Actual E4 bridge

`indexTwoCoordinates : ((ℝ×ℝ)×Spatial2) ≃ₗᵢ[ℝ] (Fin 4 → ℝ)` is an explicitly constructed full linear isometry, not a finrank-only or desired isometry parameter. Its formula is

```
((b0,b1),z) ↦ ![b0,b1,z0,z1].
```

`indexTwoCarrier = {x | |x 0|≤1 ∧ |x 1|≤1}`. `indexTwoBlockHomeomorph : Space2 ≃ₜ indexTwoCarrier` is the explicit restriction of that formula, with coordinatewise inverse, and `isometry_indexTwoBlockHomeomorph` proves the actual subtype metric isometry. `indexTwoBlockHomeomorph_apply` and `_boundary` give the full formula and exact union-boundary equation. These are the same actual carrier/boundary as the terminal-owned I={0,1} finite-set presentation. This batch does not import the still independently developed terminal source or assume a homeomorphism to it: the one remaining presentation identification is the literal finite-set membership simplification. No change of radius, normal parameter or topology is involved.

## Scope still outstanding

The same-space bounded relative family is now produced from the original Emb2 open neighborhood, with no cylinder, open-image, onto, lift, inverse, extension or central-agreement certificate as input. This is the needed geometric prerequisite; it is **not** yet the final E–K Ψ. A subsequent consumer must identify the terminal finite-set Block presentation, use its actual identity extension/full-E4 radial/Alexander operator, and prove the original whole source-boundary values survive the `A⁻¹ ∘ e` deformation. Source spatial norm4 and the actual <1/4 original error provide its outer-support margin. It must also shrink the true original parameter neighborhood by compact time to stay in a prescribed open Q. These operations are not replaced here by assumptions or a declaration of the desired deformation. Index3 remains separate.

## Evidence and role

The four exact source hashes and order are in `INDEX_TWO_SOURCE_FREEZE.json`. `index-two-environment.json` and `index-two-evidence/verify.py` use a fresh empty target overlay and accepted multi2 root peer / earlier peer prefixes, never any of these four author development objects. Native complete declaration collection includes private and generated constants. Actual import headers, loader selections, source/object/control hashes and exact reused peer matches are recorded under `index-two-evidence/`. Author FINAL PASS75610 DONE0: fresh4 all complete sources zero diagnostics; all226 compiled declarations (including private/generated) use only propext/Classical.choice/Quot.sound,77 public. Per module totals65/61/31/69 and public29/22/8/18. Actual5566 headers,5562 older objects reused,57630 hashes fixed before/after. All four target objects were actually loaded from the empty fresh overlay. The additional `prior-peer-provenance-match.json` matches every old research object/source against its accepted peer actual-loader and frozen source SHA. The earlier two-source report is an immutable historical checkpoint; its then-remaining raw Emb2 producer is implemented by this new batch.
