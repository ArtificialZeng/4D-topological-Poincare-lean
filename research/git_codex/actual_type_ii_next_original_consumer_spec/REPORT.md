# Next original type-II consumer after the placed disk has an ambient room

Source-only review for CX-TYPE-II-NEXT-ORIGINAL-CONSUMER-SPEC-20261107. This answers Claude handoff `17d7545a7` and incorporates the author revision `2e420ad83` / handoff `84526e24a`. The latter imports the genuine `WhiteheadPlacedFlat` supplier with the same two frozen propositions. This review did not run Lean or independently certify the author's proof objects.

## Dependency decision

Advance item 4 first, beginning with the first genuine Cantor-height refinement on the same original signed and ramified child. Its exact child trace is the geometry the existing finite releveling proof needs. A closed flat disk in an ambient open chart and a pointwise boundary/box identification supply important local inputs.

- `Poincare4D.BingShrinking.Whitehead.DesignTree.lemma81_disk` in `research/git_claude/shrinking/DesignDiskLemma81.lean` at `1473870d` fixes the **plane disk** `D.disk e k a = ((D.χ k a).trans e) '' (relPlane ∩ solidTorus 2)` and a neighborhood of its boundary for the compact restriction of `D.designQuotMap`. Its `shrinksInside_rel_disk` uses `shrinksInside_rel_sub` on that same special plane. `exists_ambient_homeomorph_disk` is already an ambient version. Reapplying those to the plane or to `DesignTree.threadDisk` is routine and already implemented by `nearHomeomorphismRel_threadDisk` and `threadDisk_image_flat` at `2667e6936`. The compact and second-quotient model consumers are in `DesignCompactThreadFlat.lean` and `DesignSecondQuotient.lean` at `180777e3e`.
- For the **original** `d = stagePlacement T D w '' (heightLift θ '' truncDisk 2)`, a true relative Lemma 8.1 application needs its selected generalized Whitehead continua and a defining sequence with relative shrinking on the same `d`, or a simultaneous marked chart identifying the disk **and** its whole selected decomposition with a proved relative model. `stageOpenRoom_holds` gives an open ambient chart for the literal prototype placement. It has no decomposition identification. Even an independently proved absolute Step 1 near-homeomorphism supplies no agreement on this disk.
- `Poincare4D.BingShrinking.theorem81_assembly` in `research/git_claude/shrinking/Theorem81Assembly.lean:102` requires `hflat₂ : ∀ y, (α₂ ⁻¹' {y}).Nontrivial → IsFlatTwoCell (α₂ ⁻¹' {y})`, and the analogous `hdisj₂` from `α₁ '' A`. The actual fiber recognition is `α₂ ⁻¹' {y} = α₁ '' dᵢ` for every nontrivial fiber, with the actual quotient map, family and relative set. `NearHomeomorphismRel.image_flatTwoCell` could then give each image flatness once a genuine original relative result is available. `DesignTree.exists_step2_model` already supplies these fibers for its selected plane-disk model. `nearHomeomorphism_step12_model` at `bc7cf8c82` uses an empty relative set and expressly has no diagonal boxes or Step 3. The original `hstar₃` additionally needs the actual post-quotient type-II fibers and compatible charts.
- This order matches the local primary source, `research/sources/freedman1982.txt` pp. 406–409 and 427–429. Section 6 constructs the actual height family and one-disk/one-hair relations. Lemma 8.1 starts with the already constructed disk and the subdecomposition of continua meeting that disk. The latter requires the original relative unclasping and isotopy.

## One exact next raw

Proposed name `actualSignedTypeIIFirstHeightRefinementTarget`. Quantify over the original `T : LevelTree`, `D : ℕ`, `w : Vertex T (D + 1)`, a literal middle-third word `e : List Bool`, and `ε : ℝ` with `0 < ε`. The word selects a real radial gap and does not change the old child or choose an unrelated spatial chart. Work with these definitional abbreviations.

```lean
let P := stagePlacement T D w
let L := gapCentre e
let w₀ := gapHalfWidth e
let B := stageBox T D w L w₀
let S := fun (n : ℕ) (v : Vertex T n) => toPair '' Set.range (stdPath T n v)
let Z := {v : Vertex T ((D + 1) + 1) // (T.children (D + 1) v).1 = w}
let H := fun h : Bool => if h then spanHatchHigh 2 else spanHatchLow 2
let xy := fun x : Ambient => (x.1, x.2.2)
let σ := fun p : ℝ × ℝ => xy (P (heightLift (fun _ => L) p))
let K := fun i : Bool × Z => H i.1 ∩ σ ⁻¹' (S ((D + 1) + 1) i.2.val)
```

Prove the exact finite geometry and **produce** the first refined height on these actual pieces. The target should preserve the following clauses in one packet.

1. For each `i : Bool × Z`, `IsCompact (K i)` and `K i ⊆ interior (H i.1)`. Distinct indices have disjoint pieces. For every `v : Z` and `p ∈ truncDisk 2`,
   ```lean
   σ p ∈ S ((D + 1) + 1) v.val ↔ ∃ h : Bool, p ∈ K (h, v)
   ```
   This is the full original truncated-source trace for every immediate successor of the same selected child. Empty traces are allowed. In particular a sign, ramification port or hatch can never be discarded by requiring nonemptiness as an input.
2. Construct `W, κ, θ₁, a` with `w₀ < W < w₀ + ε`, `L - W, L + W ∈ cantorExitLevels`, `0 < κ < W - w₀`, continuous `θ₁ : ℝ × ℝ → ℝ`, and `a : Bool × Z → ℝ`. The values of `a` are pairwise distinct and lie in `cantorExitLevels`. For each index they are within `κ` of the original base exit `if i.1 then L + W else L - W` and `∀ p ∈ K i, θ₁ p = a i`. Globally `|θ₁ p - (L + boxHeight W p)| ≤ κ`, with equality to the base height outside the interiors of the two original hatches. Preserve clasp separation
   ```lean
   ∀ r ∈ Icc (-(1/8) : ℝ) (1/8), θ₁ (r, 0) ≠ θ₁ (r + 2 * Real.pi, 0)
   ```
   The values `a i` are finite-stage constants on the actual source pieces. Retain a common positive gap margin `δ`: for every `i`, every `y` with `|y - a i| < δ` lies outside every `closedGap e'` with `e'.length ≤ e.length + 2`. A future limit will generally vary on a piece.
3. Preserve `θ₁ = L` on `truncEdge 2`, and the exact source biconditional from the placement-flatness report, now at the literal gap
   ```lean
   ∀ p ∈ truncDisk 2,
     (spanMap p ∈ spanClosedTube 2 ∧ θ₁ p ∈ closedGap e) ↔ p ∈ truncEdge 2
   ```
   Keep the actual box, the original open room and the original pointwise mark
   ```lean
   B = {x : Ambient | xy x ∈ S (D + 1) w ∧ x.2.1 ∈ closedGap e}
   P '' spanBox 2 L w₀ = B
   ∀ u : Real.Angle,
     P (heightLift θ₁ (innerCircleMap 2 u)) =
       ((Fdisk (u, two)).1, L, ((Fdisk (u, two)).2 : ℂ))
   ```
   Use `J, Fdisk` from the actual same-child supplier with `Fdisk = stdPath T (D + 1) w ∘ J` and `Fdisk (J.symm b) = stdPath T (D + 1) w b` for **every** original mark `b`. Use an `E` satisfying the complete original `stageOpenRoomTarget` fields and retain `heightLift θ₁ '' spanDomain ⊆ E.source`. As direct output, the same `d₁ = P '' (heightLift θ₁ '' truncDisk 2)` is an `IsFlatTwoCell` and `d₁ ∩ B` is the range of the displayed marked boundary. These two are immediate consumers of the new height and source biconditional. No second wrapper task is needed.

## Actual suppliers and implementation order

1. Pin `stagePlacement_holds`, `stagePlacement_diskFramedBox`, and `place_diskTube` to `7912c1fed` (`TypeIIStagePlacement.lean`), and use `nativeTypeIIDiskFramedOriginalChild_holds` at `373f8c24c` for the exact `J`, inverse, and normal norm read. Pin `stageOpenRoom_holds` to frozen `d477e36bb` and genuine-source candidate `2e420ad83`. On the entire original `spanDomain`, `norm_spanMap_snd_le` and `|p.2| ≤ 1` give `‖(spanMap p).2‖ ≤ 1/4`. Therefore `σ` agrees there with `xy ∘ E ∘ heightLift (fun _ => L)`, is continuous on that domain, and reads the **same** physical spatial point at every height. This uses the chart agreement on the whole norm-two region. It avoids using continuity of the piecewise total `P` across its artificial outside branch.
2. Each `S ((D+1)+1) v.val` is compact and closed, by `continuous_stdPath`, continuity of `toPair` and compact original `Parameters`. Distinct ones are disjoint by `disjoint_stdPath` / `parameter_isTubeData` in `DesignDecompositionRoot.lean` at `773be261d`. The two original hatches are compact and disjoint by `exists_truncated_original_disk` and `collar_truncation_contract` (`a3af5644d`). This supplies compactness and disjointness of the exact pullbacks.
3. For any point in an immediate successor tube of `w`, use `stdPath_succ`, `stdPattern_eq_chart` and `childChart_interior` (S4b `78b77acf2`). The point has original parent parameter `b : Parameters` with `‖b.2‖ < 2` in the **old** `stdPath T (D+1) w` chart. First transport the entire parent tube by `stagePlacement_holds`: at height `L`, a spatial point of the parent tube lies in `B`, hence has a prototype preimage in `spanBox 2 L w₀`. Original source region injectivity then shows `spanMap p ∈ spanClosedTube 2` for any `p ∈ truncDisk 2` hitting that parent tube. Now apply `truncDisk_inter_preimage` in `WhiteheadSpanningDiskCollarTrunc.lean:914`. This leaves the original inner edge and both hatches. On the edge `spanMap_innerCircleMap` and the actual `J` formula give old parent parameter of normal norm exactly two, contradicting the strict read by `injective_stdPath` and `toPair` injectivity. On either hatch the literal pointwise equations `spanMap_hatchLow_apply` / `spanMap_hatchHigh_apply` at `9ecd67989` read `tubeChart (cA,z)` / `tubeChart (cB,z)` for the original affine source coordinate. In disk-framed coordinates its normal is `conj(collarNormal (cA or cB)) * z`. The old-coordinate `J` preserves its norm. The same strict read gives `‖z‖ < 2`, so that point lies in the interior of the original affine hatch image. This proves the exhaustive trace and the strict room for the compact pullbacks. It does not identify the pullbacks with any unramified `paramPiece`.
4. The radial source is `DS045CantorGapIntervals.closedGap` at `bca4b268d` and `Whitehead.CantorExit` at `72bbe652e`. Use `exists_symmetric_cantor_exits` and `gapCentre_sub/add` to obtain `W = w₀ + η` and the two actual exits. Pick `κ < min (W - w₀) W`. Apply `CantorExit.exists_exitLevels_near` to each base exit and use finite injective codes for the original successor labels. The two `κ`-windows are disjoint, giving distinct values also across hatch tags. The finite set of nonempty `K i` is the support index for `Whitehead.exists_relevel_finset` in `WhiteheadRotatedRelevel.lean:235` at `8cf2cb04`. Take each `U i = interior (H i.1)` and the known base `fun p => L + boxHeight W p`, constant there by `boxHeight_of_hatchLow/High`. The generic finite releveling theorem consumes compactness, pairwise disjointness, and those original open constant rooms. It accepts empty families after dropping empty pieces from the support index. The output still assigns values to the original full index. The positive gap margin follows from `CantorExit.exists_ball_avoiding_gaps` at `3e3f92dcb` with cutoff `e.length + 3`, followed by a finite minimum, using any positive radius if the index is empty.
5. `truncDisk_inter_preimage`, the strict `κ < W - w₀` margin and `boxHeight_of_truncEdge` prove the **closed** gap biconditional. On each entire hatch the perturbed height stays strictly outside the closed gap, including its endpoints. The original clasp source pair is in the collar by `clasp_mem_collarSet` and `clasp_shift_mem_collarSet`, and the original hatches are disjoint from the collar. Thus `boxHeight_clasp_lt` gives the same clasp separation. Use `isFlatTwoCell_heightLift_truncDisk` and the genuine `WhiteheadPlacedFlat.IsFlatTwoCell.image_of_openOn` under the same `E`. Replace its image by `P` using pointwise agreement. The full pointwise mark follows by substitution into the old box-lift boundary law at `θ₁ (innerCircleMap 2 u) = L`. To transport the intersection, use injectivity on the full closed prototype region and the already proved image of the whole box.

## What this actually supplies

The first refinement replaces the rotated binary `paramPiece` input of `exists_tagged_depth_one` by the exact two hatches and real signed successor vertices for the selected `stdPath` placement. `WhiteheadTaggedRelevel` at `5c819b3b` and `WhiteheadUpperDiagonal.TaggedOutput` show the next consumers and their requirements. Their current `rotStage` trace and prototype diameter estimate cannot be transferred by changing names. Repeating the finite refinement for the actual original descendant traces requires further compatible nesting, actual limit-trace separation, and the all-depth radial avoidance that supplies §6(1)–(4). No separation or decay for the signed descendant slices is an input or a conclusion of this first raw.

In particular the independent radial words must later be matched with the **same branch-dependent spatial stages** of the original four-dimensional design. Freedman §5, pp. 398–402 uses the τ-labelled Cantor tree, shared six-stage prefixes and a reindexed spatial family before the product-radial `X_n` is formed. The compiled `stdPath` is an elementary original tower recursion. `WhiteheadProtoX` is an unramified constant spatial prototype. Neither supplier makes the elementary index `D+1` literally the paper's compressed diagonal index or determines the required Cantor branch selection. A later original gap-family proof must consume that genuine shared-prefix data and the actual physical avoidance across different disks and depths. The present raw only uses `e` as its genuine real gap in the same local placed box. It introduces no desired θ, successful disjoint disk family, relative shrinking, quotient flatness, hair incidence, or terminal theorem as a premise.
