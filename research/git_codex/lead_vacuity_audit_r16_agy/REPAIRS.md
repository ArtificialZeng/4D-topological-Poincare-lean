# Minimal Consumer-Preserving Repairs for Every Empty Frozen Input (`REPAIRS.md`)

1. **`R2.Row3Geometry Q`** (and `MovedCores E`, `Row3WhitneyDual R E`, `Row3AlgebraicDualOutput R E`; empty by `B4X.row3Geometry_isEmpty_of_lowNonterminal` + `VAARow3Consumers`):
   - *Cause:* `torus_immersion` + `torus_regular = univ` forces boundary rim points of `distinguishedTorus Q 2 1` into open 4D `charts.regular` of `Handle Q`, contradicting invariance of domain.
   - *Repair:* Replace `distinguishedTorus Q 2 1` in `Row3Geometry` by its inward-pushed torus along `row3InwardStripMap` inside `interior (Stage Q 2)` (isotopic to `distinguishedTorus` in `Complement Q`), or restrict `torus_regular` to the interior off the rim.
   - *Consumer & inhabitant:* `R4DAssembly.theorem41Strong_of` and `Row3WhitneyDual.toOutput` only use finite transverse intersections and moved spines inside `Complement Q`; inhabited via inward-pushed tori + `r2_row3OutputTarget_holds` + `globalDiskTransversality_holds`.

2. **`R2.ImmersedCleanCollar S I`**, **`Row4Design.PortCollar S' I' Q p`**, **`Row4Design.CollarChain G w`** (empty by `VAACollars.immersedCleanCollar_isEmpty_of_lowNonterminal`, `portCollar_isEmpty_of_lowNonterminal`, `collarChain_isEmpty`):
   - *Cause:* Identical rim-chart obstruction at depth 3 (`distinguishedTorus Q 3 3` forced into `charts.regular` of `OrientedCharts FourSpace (Handle Q)`).
   - *Repair:* In `ImmersedCleanCollar` and `PortCollar`, replace `distinguishedTorus Q 3 3` in `torus_immersion` by its inward push inside `interior (Stage Q 3) ∩ closedCollar I` (isotopic to `distinguishedTorus` inside the collar), keeping `other_torus`/`incidence` on the pushed torus.
   - *Consumer & inhabitant:* `cleanCollarTarget_of`, `cleanCollarStrong_of`, `collarChain_zero`, `collarChainTarget_of`, `theorem43Strong_of` never inspect `torus_regular`; inhabited once annuli intersect the interior-pushed torus transversely away from the depth-3 rim.

3. **`Row4Design.SubTower G a`** (empty on canonical towers by `B7A.not_nonempty_subTower_unaryCanonicalTower`, `B7A.not_subTowerTarget`):
   - *Cause:* Ambient `smooth : SmoothEmbedding4 into` with exact image `range into = branchSet Q m a` hits the two-face rim-rank obstruction in `rimChart C 0 0`.
   - *Repair:* Delete `SubTower.smooth` (adopt `Row4Design.TopologicalSubTower` / `R4AStatements` / `R4XStatements`), keeping `tower.smoothStage`, `embedding`, `range_eq`, `spine_eq`, `root_eq`.
   - *Consumer & inhabitant:* `theorem42Strong_of` and `theorem44Strong_of` never read `SubTower.smooth`; inhabited by `B7TopologicalSubTower`.

4. **`Row4Design.Graft G P J`** (unconditionally empty by `not_nonempty_graft_of_root_seam` + `VAAGraftUnconditional.graft_isEmpty`):
   - *Cause:* Rigid `upper_eq` forces depth-0 seam rim points of `(P a).into '' range (rootMark _)` into `range whole.into.into ∩ physicalBoundary Q (m+1)`, violating `boundary_meet`.
   - *Repair:* Replace rigid `upper_eq` with collar-compressed child embeddings `collar a` sending each child's `rootMark` off `physicalBoundary Q (m+1)` (as in `R4AStatements.Graft` / `R4XStatements.Graft`).
   - *Consumer & inhabitant:* `theorem42Strong_of` and `theorem44Strong_of` only extract `W.whole` and pass `W` to `graftPi1Target`/`addendumSevenTarget`; inhabited on actual towers by `B7Theorem42Actual.actualPlacement`.

5. **`Row4Design.RestrictedTower G`** (and `TriangularStage G G₃` on canonical towers; empty by `VAARestrictedTower.restrictedTower_linearCanonicalTower_isEmpty`, `not_restrictTowerTarget`):
   - *Cause:* `smooth : SmoothEmbedding4 (stageMap Q (Nat.le_succ m))` maps the `180°` parent half-plane at top-level seam `s.d = m` into a `120°` convex wedge in `rimChart C 0 0`, making `mfderiv` non-injective.
   - *Repair:* Delete `RestrictedTower.smooth` (keeping `tower : GeometricTower Q m` and `spines_eq`, optionally adding interior smoothness off depth-`m` seams).
   - *Consumer & inhabitant:* `RestrictedTower.pin` and `theorem43Strong_of` never read `G₃.smooth`; immediately inhabited by `smoothStageTarget_holds_nov18 Q m` + restricted `G.spines`.

6. **`H1.Handle.HandleSiteR2 X N mode` on `.mixed s`** (empty by `I3C.mixed_handleSiteR2_impossible`):
   - *Cause:* Global `ContMDiff` on boundaryless `Disk k` forces `haHeight` derivative `= 0` on `sideSet U s`, contradicting `face_transverse`.
   - *Repair:* Restrict `HandleSiteR2.smooth` to `ContMDiffOn 𝓘(ℝ, Disk k) nativeModel ∞ core (coreDom placement k)`.
   - *Consumer & inhabitant:* `H1HandleReduceR2` and `HNFCFinal` only evaluate `core` on `coreDom`; inhabited by half-disk cores transverse to `V_s`.

7. **`H1.Handle.stagesMeetFrontier R` on arbitrary unanchored `R`** (false by `H1FC.not_stagesMeetFrontier_of_topStrictlyAboveFour`):
   - *Cause:* Arbitrary `OriginalRealization U` allows `top_function > level 4`.
   - *Repair:* Do not edit `OriginalRealization`; bind `R' := anchoredOriginalRealization R` once at `OwnRealizationBlockCharts` / `exists_anchored_h1Target_of_i3_i4_i5`.
   - *Consumer & inhabitant:* `H1FC.h1Target_of_i3_i4_i5` proves `H1Target R'` on the same `U`; inhabited by `H1F.exists_anchoredOriginalRealization`.

8. **Universal `B2S.B2S1` (`MorseState D`), `B2S.B2S2`, `B2S.B2S7`** (refuted by `exists_not_b2s1`, `exists_admissible_not_b2s2_R2`, `not_b2s7_of_protected_crossing`, `universal_b2s7_iff_no_crossing`):
   - *Cause:* Arbitrary `BoundaryData Z` permits non-Morseable collars and critical points/crossings in `closure D.N` (frozen by `Changes`), and `B2S2` cannot reorder across connecting orbits.
   - *Repair:* Restrict `D` to `B2S.AdmissibleInput Z D`, add `Disjoint (Crit S) (closure D.N)` to `MorseState D`, restrict `B2S7` by `B2CCrossingClearance`, and replace universal `B2S2` in `b2_of_leaves` by `B2COrderUnderClearWindows`.
   - *Consumer & inhabitant:* `B2SReduce.b2_of_leaves` only invokes these on actual carved slabs with clear collars; inhabited on product slabs (`B2CProductSeedR2`).

9. **Two-sided `GPL` `CompressionNormalTube`** (empty by `row3NormalTube_isEmpty`):
   - *Cause:* Depth-1 rim-chart obstruction in `Complement Q`.
   - *Repair:* Replace by the one-sided inward strip `row3InwardStripMap` (already inhabited in `GPLRow3ResidentFace`), matching repair #1.
