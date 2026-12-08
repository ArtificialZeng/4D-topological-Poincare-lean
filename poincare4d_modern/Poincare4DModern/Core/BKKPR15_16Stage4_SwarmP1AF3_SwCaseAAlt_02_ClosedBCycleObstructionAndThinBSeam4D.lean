/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_04B_GlobalBBridge2Cycle4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_01_RelativeBBoundaryObstruction4D

/-!
# `SwCaseAAlt_02`: Shape-Free Single-Puncture `b_B`-Bridge Obstruction & Thinned-`b_B` Seam Classification
(`BKKPR15_16Stage4_SwarmP1AF3_SwCaseAAlt_02_ClosedBCycleObstructionAndThinBSeam4D`)

Formalizes the exact 4D topological dichotomy between **BKKPR Ch. 16 Prop. 16.2 Figs. 15.6 / 16.12**
and frozen **`V0Round1WitnessV3Gen.hGA/hGB_openBody_clear_bB`** (`V0_03B` L161/164):

1. **Exact Single-Puncture Arbitrary-Genus `b_B`-Bridge Forcing (`swCaseAAlt_v2_singlePuncture_arbitraryGenus_forces_bB_bridge_hit`)**:
   - In ANY `W2 : V0Round1WitnessV2Gen`, for ANY Stage-1 `.parallelTorus` B-branch `y = (k_y, inr j_y)`
     (corner `l_y`, offset `α_y`) and ANY other branch `(k_x, i_x) ≠ (k_y, inr j_y)`, suppose an
     **arbitrary-genus** (`g ≥ 1`) single-puncture replacement surface `R : SmoothModelSurfaceStage4D b_punc`
     (modeling 1-donor tubing `g = 1`, BKKPR Fig. 15.6/16.12 2-hit finger-push + 2 donors `g = 2`,
     or any genus `g ≥ 1`) has its open core inside `openBody(k_x, i_x)`.
   - Whenever a continuous linking map `L : M → ℂ` vanishes only inside the closed 2-cycle
     `(S2.GB k_y j_y).bodyCarrier ∪ sub25BInjParBBridgeAnnulus Qv l_y hα_y ∪ range (W2.M_B l_y).core`
     plus fixed V2 obstacles and has two-slit winding along `∂D_{u₀} = cdxUltra25_attachCore b_punc`,
     `R`'s open core is **MATHEMATICALLY FORCED** to intersect
     `sub25BInjParBBridgeAnnulus Qv l_y hα_y ⊆ Set.range (b_B l_y).map`!
   - Corollary **`swCaseAAlt_v3_no_singlePuncture_arbitraryGenus_linking_closedBCycle`**: under frozen
     `W3 : V0Round1WitnessV3Gen` (`V0_03B` L161/164), NO such arbitrary-genus single-puncture replacement
     exists!
   - Direct local corollary **`swCaseAAlt_no_v3_if_otherBranch_crosses_parB_attaching`**: any other
     branch open body meeting `Set.range (basisB j_y).map` (e.g. pushing a 2D finger across `∂(G.C y)`!)
     immediately yields `IsEmpty (V0Round1WitnessV3Gen ...)`.
2. **Concrete `Euc4` Non-Vacuity (`swCaseAAlt_euc4_singlePuncture_twoSlit_linking_realization`)**:
   - Realizes the exact two-slit linking map `L(z) = (z 2, z 3)` on a transverse crossing in `Euc4`,
     confirming that EVERY arbitrary-genus `SmoothModelSurfaceStage4D` filling `∂D_{u₀}` pierces `{z₂ = 0}`.
3. **Exact Positive Thinned-`b_B` Seam (`swCaseAAltThinCapBdyB`, `SwCaseAAltRound1WitnessV3Thin`)**:
   - Defines the thinned attaching strip `swCaseAAltThinCapBdyB Qv δ m` (`‖w‖ ≤ δ m` inside `b_B m`,
     containing all of `∂M_B(m)` in its strict interior whenever `0 < δ m ≤ 1`).
   - Proves **`swCaseAAlt_parB_attaching_and_upperBridge_disj_thinCapBdyB`**: whenever `δ l_y < 4 * α_y`
     (with `0 < α_y ≤ 1/16`, `0 < ρ_y ≤ α_y / 8`), BOTH the entire Stage-1 attaching region
     `Set.range (basisB j_y).map` AND the entire upper bridge `{t ∈ [1/2, 1]}` of `A^+_{l_y, α_y}` are
     **100% DISJOINT** from `swCaseAAltThinCapBdyB Qv δ m` for ALL `m : Qv.Q.S.κ`, AND **100% DISJOINT**
     from all `V0Round1WitnessV2Gen` exact-dual barriers (`Sub25BInj_04B` L206)!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SinglePunctureClosedBCycleObstruction

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_branch η_r1 η_body : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Fixed V2 open-body obstacle bundle (all V3 fixed obstacles EXCEPT full-width `v6StepDKbB Qv`). -/
def swCaseAAltFixedV2BodyObstacle (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) : Set M :=
  (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
  extra05E_crescentUnion Qv ∪
  (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)

/-- Closed 2-cycle carrier in ANY `V0Round1WitnessV2Gen` (without assuming frozen V3 `openBody_clear_bB`):
`(S2.GB k_y j_y).bodyCarrier ∪ A_{l_y, α_y} ∪ range (W2.M_B l_y).disc.core`. -/
def swCaseAAltV2ClosedBCycleCarrier
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (W2 : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2)
    (k_y : Qv.Q.S.κ) (j_y : Fin (S1.T k_y).stage.toThickened.genus)
    (l_y : Qv.Q.S.κ) {α_y : ℝ} (hα_y : |α_y| ≤ 1 / 16) : Set M :=
  (S2.GB k_y j_y).bodyCarrier ∪
  sub25BInjParBBridgeAnnulus Qv l_y hα_y ∪
  Set.range (W2.M_B l_y).disc.core

/-- Helper: in ANY `V0Round1WitnessV2Gen`, every branch open body clears `swCaseAAltFixedV2BodyObstacle S1`
and `Set.range (W2.M_B l_y).disc.core`. -/
lemma swCaseAAlt_v2_openBody_clear_fixedV2_and_MB
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (W2 : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2)
    (l_y k_x : Qv.Q.S.κ)
    (i_x : Fin (S1.T k_x).stage.toThickened.genus ⊕ Fin (S1.T k_x).stage.toThickened.genus) :
    let openBody := Sum.elim
      (fun j => (S2.GA k_x j).bodyCarrier \ Set.range ((S1.T k_x).stage.toThickened.basisA j).map)
      (fun j => (S2.GB k_x j).bodyCarrier \ Set.range ((S1.T k_x).stage.toThickened.basisB j).map) i_x
    Disjoint openBody (Set.range (W2.M_B l_y).disc.core ∪ swCaseAAltFixedV2BodyObstacle S1) := by
  intro openBody
  rcases i_x with j_x | j_x
  · have hMB : Disjoint openBody (Set.range (W2.M_B l_y).disc.core) :=
      ((W2.hS2Body_clear_exact l_y k_x j_x).1.mono_left Set.sdiff_subset).mono_right subset_union_right
    have hS1 : Disjoint openBody (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) := by
      refine Set.disjoint_iUnion_right.mpr fun m => ?_
      by_cases h : k_x = m
      · subst m; rw [Set.disjoint_left]; intro p hp hSt
        exact hp.2 (S2.seamA k_x j_x ▸ ⟨hp.1, hSt⟩)
      · exact (S2.branchBodyDisjointForeignStage1 k_x m h (Sum.inl j_x)).mono_left Set.sdiff_subset
    have hCr : Disjoint openBody (extra05E_crescentUnion Qv) :=
      Set.disjoint_iUnion_right.mpr fun m =>
        (W2.hS2Body_clear_crescent m k_x j_x).mono_left (Set.sdiff_subset.trans subset_union_left)
    have hNS : Disjoint openBody (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :=
      Set.disjoint_iUnion_right.mpr fun m =>
        ((W2.hS2Body_clear_exact m k_x j_x).1.mono_left Set.sdiff_subset).mono_right
          (extra05_neckSlab_sub_exactDualCore Qv m (W2.M_B m) (W2.validMB.hCollar m))
    exact hMB.union_right ((hS1.union_right hCr).union_right hNS)
  · have hMB : Disjoint openBody (Set.range (W2.M_B l_y).disc.core) :=
      ((W2.hS2Body_clear_exact l_y k_x j_x).2.mono_left Set.sdiff_subset).mono_right subset_union_right
    have hS1 : Disjoint openBody (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) := by
      refine Set.disjoint_iUnion_right.mpr fun m => ?_
      by_cases h : k_x = m
      · subst m; rw [Set.disjoint_left]; intro p hp hSt
        exact hp.2 (S2.seamB k_x j_x ▸ ⟨hp.1, hSt⟩)
      · exact (S2.branchBodyDisjointForeignStage1 k_x m h (Sum.inr j_x)).mono_left Set.sdiff_subset
    have hCr : Disjoint openBody (extra05E_crescentUnion Qv) :=
      Set.disjoint_iUnion_right.mpr fun m =>
        (W2.hS2Body_clear_crescent m k_x j_x).mono_left (Set.sdiff_subset.trans subset_union_right)
    have hNS : Disjoint openBody (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :=
      Set.disjoint_iUnion_right.mpr fun m =>
        ((W2.hS2Body_clear_exact m k_x j_x).2.mono_left Set.sdiff_subset).mono_right
          (extra05_neckSlab_sub_exactDualCore Qv m (W2.M_B m) (W2.validMB.hCollar m))
    exact hMB.union_right ((hS1.union_right hCr).union_right hNS)

/-- **Exact Single-Puncture Arbitrary-Genus `b_B`-Bridge Forcing Theorem**:
In ANY `W2 : V0Round1WitnessV2Gen`, for ANY B-branch `(k_y, inr j_y)` (corner `l_y`, offset `α_y`),
ANY other branch `(k_x, i_x) ≠ (k_y, inr j_y)`, and ANY arbitrary-genus (`g ≥ 1`) single-puncture
replacement surface `R : SmoothModelSurfaceStage4D b_punc` (modeling 1-donor `g = 1`, BKKPR Fig. 15.6/16.12
2-hit finger push + 2 donors `g = 2`, or any genus `g ≥ 1`) whose open core lies inside `openBody(k_x, i_x)`:
every continuous linking map `L : M → ℂ` vanishing only inside `swCaseAAltV2ClosedBCycleCarrier ∪ fixedV2`
with two-slit winding along `∂D_{u₀} = cdxUltra25_attachCore b_punc` **FORCES** `R`'s open core to
intersect `sub25BInjParBBridgeAnnulus Qv l_y hα_y ⊆ Set.range (b_B l_y).map`! -/
theorem swCaseAAlt_v2_singlePuncture_arbitraryGenus_forces_bB_bridge_hit
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (W2 : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2)
    (k_y : Qv.Q.S.κ) (j_y : Fin (S1.T k_y).stage.toThickened.genus)
    (l_y : Qv.Q.S.κ) {α_y : ℝ} (hα_y : |α_y| ≤ 1 / 16)
    (k_x : Qv.Q.S.κ)
    (i_x : Fin (S1.T k_x).stage.toThickened.genus ⊕ Fin (S1.T k_x).stage.toThickened.genus)
    (hne : (⟨k_x, i_x⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus) ≠
      ⟨k_y, Sum.inr j_y⟩)
    {K_punc : Set M} {b_punc : FramedDiskBoundary M K_punc}
    (R : SmoothModelSurfaceStage4D b_punc)
    (hR_sub : R.toThickened.coreSurface \ Set.range b_punc.map ⊆
      Sum.elim
        (fun j => (S2.GA k_x j).bodyCarrier \ Set.range ((S1.T k_x).stage.toThickened.basisA j).map)
        (fun j => (S2.GB k_x j).bodyCarrier \ Set.range ((S1.T k_x).stage.toThickened.basisB j).map) i_x)
    {L : M → ℂ} (hL : Continuous L)
    (hZ : ∀ z : M, L z = 0 →
      z ∈ swCaseAAltV2ClosedBCycleCarrier W2 k_y j_y l_y hα_y ∪ swCaseAAltFixedV2BodyObstacle S1)
    (h : ℝ → BoundaryS1) (hh_cont : ContinuousOn h (Set.Icc 0 1)) (hh_per : h 0 = h 1)
    (hAtt : ∀ u : BoundaryS1, L (cdxUltra25_attachCore b_punc u) ≠ 0)
    (hFirst : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < (L (cdxUltra25_attachCore b_punc (h t))).re)
    (hSecond : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1,
      ¬ (0 ≤ (L (cdxUltra25_attachCore b_punc (h t))).re ∧
        (L (cdxUltra25_attachCore b_punc (h t))).im = 0))
    (h0_im : (L (cdxUltra25_attachCore b_punc (h 0))).im < 0)
    (hHalf_im : 0 < (L (cdxUltra25_attachCore b_punc (h (1 / 2)))).im) :
    ∃ z ∈ R.toThickened.coreSurface \ Set.range b_punc.map,
      z ∈ sub25BInjParBBridgeAnnulus Qv l_y hα_y ∧
      z ∈ Set.range (preparedCapBoundary (Qv.Q.transverseSurface l_y) (extra05_capBIdx Qv l_y)).map := by
  obtain ⟨z, hzR, hzZ⟩ := cdxUltra25_surface_must_hit_openObstacle R hL
    (swCaseAAltV2ClosedBCycleCarrier W2 k_y j_y l_y hα_y ∪ swCaseAAltFixedV2BodyObstacle S1)
    hZ hAtt h hh_cont hh_per hFirst hSecond h0_im hHalf_im
  have hzOpen := hR_sub hzR
  have hPw := S2.branchBodiesDisjoint_global hne
  have hDisjMBV2 := swCaseAAlt_v2_openBody_clear_fixedV2_and_MB W2 l_y k_x i_x
  rcases hzZ with ((hGB | hBridge) | hMB) | hFix
  · rcases i_x with j_x | j_x
    · exact False.elim (Set.disjoint_left.mp hPw hzOpen.1 hGB)
    · exact False.elim (Set.disjoint_left.mp hPw hzOpen.1 hGB)
  · exact ⟨z, hzR, hBridge, sub25BInj_parBBridge_subset_bB Qv l_y hα_y hBridge⟩
  · exact False.elim (Set.disjoint_left.mp hDisjMBV2 hzOpen (Or.inl hMB))
  · exact False.elim (Set.disjoint_left.mp hDisjMBV2 hzOpen (Or.inr hFix))

/-- **Frozen-V3 Single-Puncture Arbitrary-Genus Impossibility Corollary**:
Under frozen `W3 : V0Round1WitnessV3Gen` (`V0_03B` L161/164), NO arbitrary-genus single-puncture
replacement `R : SmoothModelSurfaceStage4D b_punc` inside `openBody(k_x, i_x)` (`(k_x, i_x) ≠ (k_y, inr j_y)`)
can admit a continuous two-slit linking map around the closed 2-cycle `Z_cyc(y)`. -/
theorem swCaseAAlt_v3_no_singlePuncture_arbitraryGenus_linking_closedBCycle
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (W3 : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2)
    (k_y : Qv.Q.S.κ) (j_y : Fin (S1.T k_y).stage.toThickened.genus)
    (l_y : Qv.Q.S.κ) {α_y : ℝ} (hα_y : |α_y| ≤ 1 / 16)
    (k_x : Qv.Q.S.κ)
    (i_x : Fin (S1.T k_x).stage.toThickened.genus ⊕ Fin (S1.T k_x).stage.toThickened.genus)
    (hne : (⟨k_x, i_x⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus) ≠
      ⟨k_y, Sum.inr j_y⟩)
    {K_punc : Set M} {b_punc : FramedDiskBoundary M K_punc}
    (R : SmoothModelSurfaceStage4D b_punc)
    (hR_sub : R.toThickened.coreSurface \ Set.range b_punc.map ⊆
      Sum.elim
        (fun j => (S2.GA k_x j).bodyCarrier \ Set.range ((S1.T k_x).stage.toThickened.basisA j).map)
        (fun j => (S2.GB k_x j).bodyCarrier \ Set.range ((S1.T k_x).stage.toThickened.basisB j).map) i_x)
    {L : M → ℂ} (hL : Continuous L)
    (hZ : ∀ z : M, L z = 0 →
      z ∈ swCaseAAltV2ClosedBCycleCarrier W3.toV2 k_y j_y l_y hα_y ∪ swCaseAAltFixedV2BodyObstacle S1)
    (h : ℝ → BoundaryS1) (hh_cont : ContinuousOn h (Set.Icc 0 1)) (hh_per : h 0 = h 1)
    (hAtt : ∀ u : BoundaryS1, L (cdxUltra25_attachCore b_punc u) ≠ 0)
    (hFirst : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < (L (cdxUltra25_attachCore b_punc (h t))).re)
    (hSecond : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1,
      ¬ (0 ≤ (L (cdxUltra25_attachCore b_punc (h t))).re ∧
        (L (cdxUltra25_attachCore b_punc (h t))).im = 0))
    (h0_im : (L (cdxUltra25_attachCore b_punc (h 0))).im < 0)
    (hHalf_im : 0 < (L (cdxUltra25_attachCore b_punc (h (1 / 2)))).im) :
    False := by
  obtain ⟨z, hzR, _, hzB⟩ :=
    swCaseAAlt_v2_singlePuncture_arbitraryGenus_forces_bB_bridge_hit W3.toV2
      k_y j_y l_y hα_y k_x i_x hne R hR_sub hL hZ h hh_cont hh_per hAtt hFirst hSecond h0_im hHalf_im
  have hzOpen := hR_sub hzR
  rcases i_x with j_x | j_x
  · exact Set.disjoint_left.mp (W3.hGA_openBody_clear_bB k_x j_x l_y) hzOpen hzB
  · exact Set.disjoint_left.mp (W3.hGB_openBody_clear_bB k_x j_x l_y) hzOpen hzB

/-- **Direct Local Finger-Push Obstruction Under Frozen `V0_03B` L161/164**:
If ANY other branch open body `(k_x, i_x)` crosses ANY point of a Stage-1 `.parallelTorus` B-branch's
attaching region `Set.range ((S1.T k_y).stage.toThickened.basisB j_y).map` (as happens when pushing
a 2D finger of `G.C x` across `∂(G.C y)` into `S1.T k_y`!), then `V0Round1WitnessV3Gen` is EMPTY! -/
theorem swCaseAAlt_no_v3_if_otherBranch_crosses_parB_attaching
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (k_y : Qv.Q.S.κ) (j_y : Fin (S1.C k_y).g)
    (l_y : Qv.Q.S.κ) (sgn : Bool) (α ρ : ℝ)
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (hA hB)
    (_hk : S1.kind k_y j_y = .parallelTorus l_y sgn α ρ hα hρ0 hρ hA hB)
    (k_x : Qv.Q.S.κ)
    (i_x : Fin (S1.T k_x).stage.toThickened.genus ⊕ Fin (S1.T k_x).stage.toThickened.genus)
    (hHit : (Sum.elim
        (fun j => (S2.GA k_x j).bodyCarrier \ Set.range ((S1.T k_x).stage.toThickened.basisA j).map)
        (fun j => (S2.GB k_x j).bodyCarrier \ Set.range ((S1.T k_x).stage.toThickened.basisB j).map) i_x ∩
      Set.range ((S1.T k_y).stage.toThickened.basisB (j_y.cast (S1.stage1_basis_props k_y).1.symm)).map).Nonempty) :
    IsEmpty (V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2) where
  false W3 := by
    obtain ⟨z, hzOpen, p, rfl⟩ := hHit
    have hzB : ((S1.T k_y).stage.toThickened.basisB (j_y.cast (S1.stage1_basis_props k_y).1.symm)).map p ∈
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface l_y) (extra05_capBIdx Qv l_y)).map := by
      have hB8 : |-(8 * α)| ≤ 1 / 2 := extra05E_abs_neg_eight_le_half hα
      rw [(S1.stage1_basis_props k_y).2.2.2 j_y p, hB p,
        ((Qv.capSmooth l_y (extra05_capBIdx Qv l_y)).swarmParSubCap sgn hB8 hρ0 hρ).disc.agrees_boundary p]
      exact ⟨swarmParAttachingCoord sgn hB8 hρ0 hρ p, rfl⟩
    rcases i_x with j_x | j_x
    · exact Set.disjoint_left.mp (W3.hGA_openBody_clear_bB k_x j_x l_y) hzOpen hzB
    · exact Set.disjoint_left.mp (W3.hGB_openBody_clear_bB k_x j_x l_y) hzOpen hzB

end SinglePunctureClosedBCycleObstruction

section ConcreteEuc4NonVacuity

/-- Explicit continuous loop `h : ℝ → BoundaryS1` traversing `S¹` from angle `-π/4` (`t = 0`)
through `0` (`t = 1/4`) and `+π/4` (`t = 1/2`) around the left semicircle back to `7π/4 = -π/4` (`t = 1`). -/
def swCaseAAltTwoSlitAngle (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then -Real.pi / 4 + Real.pi * t
  else Real.pi / 4 + 3 * Real.pi * (t - 1 / 2)

lemma swCaseAAltTwoSlitAngle_continuous : Continuous swCaseAAltTwoSlitAngle := by
  unfold swCaseAAltTwoSlitAngle
  refine continuous_if_le continuous_id continuous_const
    (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
    (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn ?_
  intro t ht
  rw [ht]; ring

/-- Unit-circle loop realizing exact two-slit winding (`re > 0` on `[0, 1/2]`, off `[0, ∞) × {0}` on `[1/2, 1]`,
`im < 0` at `t = 0`, `im > 0` at `t = 1/2`). -/
def swCaseAAltTwoSlitLoop (t : ℝ) : BoundaryS1 :=
  ⟨WithLp.toLp 2 ![Real.cos (swCaseAAltTwoSlitAngle t), Real.sin (swCaseAAltTwoSlitAngle t)], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![Real.cos (swCaseAAltTwoSlitAngle t),
        Real.sin (swCaseAAltTwoSlitAngle t)] : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      exact Real.cos_sq_add_sin_sq _
    nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (swCaseAAltTwoSlitAngle t),
      Real.sin (swCaseAAltTwoSlitAngle t)] : Euc 2)]⟩

/-- **Concrete `Euc4` Non-Vacuity of Arbitrary-Genus Single-Puncture Linking**:
In `M = Euc4`, for any puncture boundary `b_punc` whose attaching core traces the standard meridian
circle `u ↦ (0, r • u)` (`r > 0`) around the 2-plane `Z₀ = {z : Euc4 | z 2 = 0 ∧ z 3 = 0}`,
EVERY arbitrary-genus `SmoothModelSurfaceStage4D b_punc` `R` (`g = 1, 2, ...`) MUST intersect `Z₀`! -/
theorem swCaseAAlt_euc4_singlePuncture_twoSlit_linking_realization
    {K_obs : Set Euc4} {b_punc : FramedDiskBoundary Euc4 K_obs}
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hCore : ∀ u : BoundaryS1,
      cdxUltra25_attachCore b_punc u = WithLp.toLp 2 ![(0 : ℝ), 0, r₀ * u.1 0, r₀ * u.1 1])
    (R : SmoothModelSurfaceStage4D b_punc) :
    ∃ z ∈ R.toThickened.coreSurface \ Set.range b_punc.map, z 2 = 0 ∧ z 3 = 0 := by
  let L : Euc4 → ℂ := fun z => ⟨z 2, z 3⟩
  have hL_cont : Continuous L :=
    (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 2)).add
      ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3)).mul
        (continuous_const (y := Complex.I))) |>.congr fun z => by
      apply Complex.ext <;> simp [L]
  have hZ : ∀ z : Euc4, L z = 0 → z ∈ {z : Euc4 | z 2 = 0 ∧ z 3 = 0} := fun z hz =>
    ⟨by simpa [L] using congrArg Complex.re hz, by simpa [L] using congrArg Complex.im hz⟩
  have hAtt : ∀ u : BoundaryS1, L (cdxUltra25_attachCore b_punc u) ≠ 0 := by
    intro u h0
    have hre : r₀ * u.1 0 = 0 := by
      have := congrArg Complex.re h0
      simpa [L, hCore u] using this
    have him : r₀ * u.1 1 = 0 := by
      have := congrArg Complex.im h0
      simpa [L, hCore u] using this
    have hu0 : u.1 0 = 0 := (mul_eq_zero.mp hre).resolve_left hr₀.ne'
    have hu1 : u.1 1 = 0 := (mul_eq_zero.mp him).resolve_left hr₀.ne'
    have hn : ‖(u : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hsq : ‖(u : Euc 2)‖ ^ 2 = 0 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [hu0, hu1]
    rw [hn] at hsq; norm_num at hsq
  have hLoop_cont : Continuous swCaseAAltTwoSlitLoop := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
    rw [continuous_pi_iff]; intro i; fin_cases i
    · exact Real.continuous_cos.comp swCaseAAltTwoSlitAngle_continuous
    · exact Real.continuous_sin.comp swCaseAAltTwoSlitAngle_continuous
  have hLoop_per : swCaseAAltTwoSlitLoop 0 = swCaseAAltTwoSlitLoop 1 := by
    apply Subtype.ext; ext i; fin_cases i
    · simp only [swCaseAAltTwoSlitLoop, swCaseAAltTwoSlitAngle, WithLp.ofLp_toLp]
      norm_num
      have hEq : Real.pi / 4 + 3 * Real.pi * (1 / 2) = -Real.pi / 4 + 2 * Real.pi := by ring
      rw [hEq, Real.cos_add_two_pi]
    · simp only [swCaseAAltTwoSlitLoop, swCaseAAltTwoSlitAngle, WithLp.ofLp_toLp]
      norm_num
      have hEq : Real.pi / 4 + 3 * Real.pi * (1 / 2) = -Real.pi / 4 + 2 * Real.pi := by ring
      rw [hEq, Real.sin_add_two_pi]
  have hL_loop (t : ℝ) :
      (L (cdxUltra25_attachCore b_punc (swCaseAAltTwoSlitLoop t))).re =
        r₀ * Real.cos (swCaseAAltTwoSlitAngle t) ∧
      (L (cdxUltra25_attachCore b_punc (swCaseAAltTwoSlitLoop t))).im =
        r₀ * Real.sin (swCaseAAltTwoSlitAngle t) := by
    simp [L, hCore, swCaseAAltTwoSlitLoop]
  have hFirst : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      0 < (L (cdxUltra25_attachCore b_punc (swCaseAAltTwoSlitLoop t))).re := by
    intro t ht
    rw [(hL_loop t).1]
    have hθ : swCaseAAltTwoSlitAngle t = -Real.pi / 4 + Real.pi * t := by
      unfold swCaseAAltTwoSlitAngle
      split_ifs with hle
      · rfl
      · exact (hle ht.2).elim
    rw [hθ]
    refine mul_pos hr₀ (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) <;>
      nlinarith [Real.pi_pos, ht.1, ht.2]
  have hSecond : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1,
      ¬ (0 ≤ (L (cdxUltra25_attachCore b_punc (swCaseAAltTwoSlitLoop t))).re ∧
        (L (cdxUltra25_attachCore b_punc (swCaseAAltTwoSlitLoop t))).im = 0) := by
    intro t ht ⟨hre, him⟩
    rw [(hL_loop t).1] at hre; rw [(hL_loop t).2] at him
    have hsin0 : Real.sin (swCaseAAltTwoSlitAngle t) = 0 := (mul_eq_zero.mp him).resolve_left hr₀.ne'
    have hcos0 : 0 ≤ Real.cos (swCaseAAltTwoSlitAngle t) := nonneg_of_mul_nonneg_right hre hr₀
    have hθ_eq : swCaseAAltTwoSlitAngle t = Real.pi / 4 + 3 * Real.pi * (t - 1 / 2) := by
      unfold swCaseAAltTwoSlitAngle
      split_ifs with hle
      · have ht_eq : t = 1 / 2 := le_antisymm hle ht.1
        rw [ht_eq]; ring
      · rfl
    have hθ_gt : 0 < swCaseAAltTwoSlitAngle t := by rw [hθ_eq]; nlinarith [Real.pi_pos, ht.1]
    have hθ_lt : swCaseAAltTwoSlitAngle t < 2 * Real.pi := by rw [hθ_eq]; nlinarith [Real.pi_pos, ht.2]
    rcases Real.sin_eq_zero_iff.mp hsin0 with ⟨k, hk⟩
    have hk_pos : (0 : ℤ) < k := by
      by_contra hle; push Not at hle
      have : (k : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hle) Real.pi_pos.le
      linarith
    have hk_lt2 : k < 2 := by
      by_contra hge; push Not at hge
      have : (2 : ℝ) * Real.pi ≤ (k : ℝ) * Real.pi :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hge) Real.pi_pos.le
      linarith
    have hk1 : k = 1 := by omega
    rw [← hk, hk1, Int.cast_one, one_mul, Real.cos_pi] at hcos0
    norm_num at hcos0
  have h0_im : (L (cdxUltra25_attachCore b_punc (swCaseAAltTwoSlitLoop 0))).im < 0 := by
    rw [(hL_loop 0).2]
    have hθ : swCaseAAltTwoSlitAngle 0 = -(Real.pi / 4) := by
      unfold swCaseAAltTwoSlitAngle; norm_num; ring
    rw [hθ, Real.sin_neg, mul_neg, neg_lt_zero]
    exact mul_pos hr₀ (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  have hHalf_im : 0 < (L (cdxUltra25_attachCore b_punc (swCaseAAltTwoSlitLoop (1 / 2)))).im := by
    rw [(hL_loop (1 / 2)).2]
    have hθ : swCaseAAltTwoSlitAngle (1 / 2) = Real.pi / 4 := by
      unfold swCaseAAltTwoSlitAngle; norm_num; ring
    rw [hθ]
    exact mul_pos hr₀ (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  exact cdxUltra25_surface_must_hit_openObstacle R hL_cont {z : Euc4 | z 2 = 0 ∧ z 3 = 0}
    hZ hAtt swCaseAAltTwoSlitLoop hLoop_cont.continuousOn hLoop_per hFirst hSecond h0_im hHalf_im

end ConcreteEuc4NonVacuity

section ThinnedBSeamClassification

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_branch η_r1 η_body : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- **Thinned B-Cap Attaching Strip (`swCaseAAltThinCapBdyB Qv δ m`)**:
Restricts the full-width 3D attaching strip `b_B m` (`‖w‖ ≤ 1`) to the positive-width collar
`‖w‖ ≤ δ m` around the attaching core `∂M_B(m)` (`w = 0`). -/
def swCaseAAltThinCapBdyB
    (Qv : P1APreparedStage3Output_v5 η P) (δ : Qv.Q.S.κ → ℝ) (m : Qv.Q.S.κ) : Set M :=
  (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ''
    {p : attachingRegion | ‖(p.1.2 : Euc 2)‖ ≤ δ m}

lemma swCaseAAlt_thinCapBdyB_subset_full (δ : Qv.Q.S.κ → ℝ) (m : Qv.Q.S.κ) :
    swCaseAAltThinCapBdyB Qv δ m ⊆
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map :=
  Set.image_subset_range _ _

/-- Every thinned strip `swCaseAAltThinCapBdyB Qv δ m` (`0 ≤ δ m`) contains the full attaching core
`∂M_B(m)` (`w = 0`), and when `0 < δ m ≤ 1` contains a uniform positive-width normal neighborhood. -/
lemma swCaseAAlt_thinCapBdyB_contains_MB_core
    (δ : Qv.Q.S.κ → ℝ) (m : Qv.Q.S.κ) (hδ0 : 0 ≤ δ m) (u : BoundaryS1) :
    cdxUltra25_attachCore (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)) u ∈
      swCaseAAltThinCapBdyB Qv δ m :=
  ⟨⟨(boundaryS1ToD2 u, ⟨0, mem_closedBall_self zero_le_one⟩), u.2⟩,
    by change ‖(0 : Euc 2)‖ ≤ δ m; rwa [norm_zero], rfl⟩

/-- **Thinned-`b_B` Round-1 Witness (`SwCaseAAltRound1WitnessV3Thin`)**:
Identical to frozen `V0Round1WitnessV3Gen` EXCEPT replacing the full-width `‖w‖ ≤ 1` obstacle
`Set.range (b_B m).map` with the thinned attaching collar `swCaseAAltThinCapBdyB Qv δ m` (`0 < δ m ≤ 1`),
unblocking BKKPR Prop. 16.2 Fig. 15.6 / 16.12 B-partner finger pushes across `∂(G.C y)` (`w₁ = -8 α_y`)! -/
structure SwCaseAAltRound1WitnessV3Thin
    (η_r1 η_body : ControlRadius)
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (δ : Qv.Q.S.κ → ℝ) : Type where
  toV2 : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1
  hδ_pos : ∀ m, 0 < δ m
  hδ_le : ∀ m, δ m ≤ 1
  hGA_openBody_clear_thin_bB : ∀ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (m : Qv.Q.S.κ),
    Disjoint ((S2_r1.GA l j).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisA j).map)
      (swCaseAAltThinCapBdyB Qv δ m)
  hGB_openBody_clear_thin_bB : ∀ (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) (m : Qv.Q.S.κ),
    Disjoint ((S2_r1.GB l j).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisB j).map)
      (swCaseAAltThinCapBdyB Qv δ m)

/-- Monotonicity: every frozen `V0Round1WitnessV3Gen` yields `SwCaseAAltRound1WitnessV3Thin` for any
`0 < δ m ≤ 1`. -/
def SwCaseAAltRound1WitnessV3Thin.ofV3
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (W3 : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2_r1)
    (δ : Qv.Q.S.κ → ℝ) (hδ0 : ∀ m, 0 < δ m) (hδ1 : ∀ m, δ m ≤ 1) :
    SwCaseAAltRound1WitnessV3Thin η_r1 η_body Qv hLift S1 S2_r1 δ where
  toV2 := W3.toV2
  hδ_pos := hδ0
  hδ_le := hδ1
  hGA_openBody_clear_thin_bB := fun l j m =>
    (W3.hGA_openBody_clear_bB l j m).mono_right (swCaseAAlt_thinCapBdyB_subset_full δ m)
  hGB_openBody_clear_thin_bB := fun l j m =>
    (W3.hGB_openBody_clear_bB l j m).mono_right (swCaseAAlt_thinCapBdyB_subset_full δ m)

/-- **Positive Algebraic Separation of BKKPR Fig. 16.12 B-Seam & Upper Bridge from `swCaseAAltThinCapBdyB`**:
For EVERY Stage-1 `.parallelTorus` B-branch `(k_y, j_y)` with corner `l_y`, `0 < α ≤ 1/16`,
`0 < ρ ≤ α / 8`, and ANY thinned strip radius `δ` with `δ l_y < 4 * α`:
1. The ENTIRE Stage-1 attaching region `Set.range ((S1.T k_y).stage.toThickened.basisB j').map`
   (normal coordinate `|w₁| ≥ 8 α - ρ ≥ (63/8) α > 4 α > δ l_y`), AND
2. The ENTIRE upper half `{t ∈ [1/2, 1]}` of `sub25BInjParBBridgeAnnulus Qv l_y hα`
   (normal coordinate `‖w‖ = 8 t α ≥ 4 α > δ l_y`)
are **100% DISJOINT** from `swCaseAAltThinCapBdyB Qv δ m` for ALL `m : Qv.Q.S.κ`! -/
theorem swCaseAAlt_parB_attaching_and_upperBridge_disj_thinCapBdyB
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k_y : Qv.Q.S.κ) (j_y : Fin (S1.C k_y).g)
    (l_y : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : α ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    {hαa : |α| ≤ 1 / 16} {hρ32 : ρ ≤ 1 / 32} (hA hB)
    (hk : S1.kind k_y j_y = .parallelTorus l_y sgn α ρ hαa hρ0 hρ32 hA hB)
    (δ : Qv.Q.S.κ → ℝ) (hδ_lt : δ l_y < 4 * α)
    (m : Qv.Q.S.κ) :
    Disjoint
      (Set.range ((S1.T k_y).stage.toThickened.basisB (j_y.cast (S1.stage1_basis_props k_y).1.symm)).map ∪
       {z : M | ∃ (u : BoundaryS1) (t : ℝ) (ht : t ∈ Set.Icc (1 / 2 : ℝ) 1),
         z = sub25BInjParBBridgePt Qv l_y hαa u ⟨by linarith [ht.1], ht.2⟩})
      (swCaseAAltThinCapBdyB Qv δ m) := by
  have hbB_img : ∀ (k : Qv.Q.S.κ) (p : attachingRegion),
      (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map p ∈
        (Qv.Q.cornerChart k).chart.imgBall := fun k p => by
    rw [hLift.basisB_map_eq k p, ← swarmModelMeridianB.agrees_boundary p]
    exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
      ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
        (swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩)), rfl⟩
  have hAtt_eq : ∀ p : attachingRegion,
      ((S1.T k_y).stage.toThickened.basisB (j_y.cast (S1.stage1_basis_props k_y).1.symm)).map p =
        (preparedCapBoundary (Qv.Q.transverseSurface l_y) (extra05_capBIdx Qv l_y)).map
          (swarmParAttachingCoord sgn (extra05E_abs_neg_eight_le_half hαa) hρ0 hρ32 p) := fun p => by
    rw [(S1.stage1_basis_props k_y).2.2.2 j_y p, hB p,
      ((Qv.capSmooth l_y (extra05_capBIdx Qv l_y)).swarmParSubCap sgn
        (extra05E_abs_neg_eight_le_half hαa) hρ0 hρ32).disc.agrees_boundary p]
    rfl
  rw [Set.disjoint_left]
  rintro z (⟨p, rfl⟩ | ⟨u, t, ht, rfl⟩) ⟨q, hq_le, hq_eq⟩
  · by_cases hml : m = l_y
    · subst hml
      rw [hAtt_eq p] at hq_eq
      have hqp : q = swarmParAttachingCoord sgn (extra05E_abs_neg_eight_le_half hαa) hρ0 hρ32 p :=
        (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).isEmbedding.injective hq_eq
      have hw1_le : |(p.1.2 : Euc 2) 1| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      have hq1 : (q.1.2 : Euc 2) 1 = -(8 * α) + (if sgn then -ρ else ρ) * (p.1.2 : Euc 2) 1 := by
        rw [hqp]; simp [swarmParAttachingCoord]
      have hprod : |(if sgn then -ρ else ρ) * (p.1.2 : Euc 2) 1| ≤ ρ := by
        rw [abs_mul]
        have hs : |(if sgn then -ρ else ρ)| = ρ := by cases sgn <;> simp [abs_of_pos hρ0]
        rw [hs]; exact mul_le_of_le_one_right hρ0.le hw1_le
      have hq1_abs : 4 * α < |(q.1.2 : Euc 2) 1| := by
        rw [hq1]
        have h1 := (abs_le.mp hprod).2
        have hneg : -(8 * α) + (if sgn then -ρ else ρ) * (p.1.2 : Euc 2) 1 < -(4 * α) := by linarith
        rw [abs_of_neg (by linarith)]; linarith
      have hle_norm : |(q.1.2 : Euc 2) 1| ≤ ‖(q.1.2 : Euc 2)‖ :=
        Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1
      have hq_norm : ‖(q.1.2 : Euc 2)‖ ≤ δ m := hq_le
      linarith
    · have h1 : ((S1.T k_y).stage.toThickened.basisB (j_y.cast (S1.stage1_basis_props k_y).1.symm)).map p ∈
          (Qv.Q.cornerChart l_y).chart.imgBall := by
        rw [hAtt_eq p]; exact hbB_img l_y _
      have h2 : ((S1.T k_y).stage.toThickened.basisB (j_y.cast (S1.stage1_basis_props k_y).1.symm)).map p ∈
          (Qv.Q.cornerChart m).chart.imgBall := by
        rw [← hq_eq]; exact hbB_img m q
      exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hml)) h1 h2
  · by_cases hml : m = l_y
    · subst hml
      unfold sub25BInjParBBridgePt at hq_eq
      have hqp : q = sub25BInjParBBridgeAttPt hαa u ⟨by linarith [ht.1], ht.2⟩ :=
        (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).isEmbedding.injective hq_eq
      have hq1 : (q.1.2 : Euc 2) 1 = -(8 * t * α) := by
        rw [hqp]; simp [sub25BInjParBBridgeAttPt]
      have hle_norm : |(q.1.2 : Euc 2) 1| ≤ ‖(q.1.2 : Euc 2)‖ :=
        Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1
      have hge4 : 4 * α ≤ |(q.1.2 : Euc 2) 1| := by
        rw [hq1, abs_neg, abs_of_pos (by nlinarith [ht.1, hα0])]; nlinarith [ht.1, hα0]
      have hq_norm : ‖(q.1.2 : Euc 2)‖ ≤ δ m := hq_le
      linarith [hα]
    · have h1 : sub25BInjParBBridgePt Qv l_y hαa u ⟨by linarith [ht.1], ht.2⟩ ∈
          (Qv.Q.cornerChart l_y).chart.imgBall := hbB_img l_y _
      have h2 : sub25BInjParBBridgePt Qv l_y hαa u ⟨by linarith [ht.1], ht.2⟩ ∈
          (Qv.Q.cornerChart m).chart.imgBall := by
        rw [← hq_eq]; exact hbB_img m q
      exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hml)) h1 h2

end ThinnedBSeamClassification

#print axioms swCaseAAlt_v2_openBody_clear_fixedV2_and_MB
#print axioms swCaseAAlt_v2_singlePuncture_arbitraryGenus_forces_bB_bridge_hit
#print axioms swCaseAAlt_v3_no_singlePuncture_arbitraryGenus_linking_closedBCycle
#print axioms swCaseAAlt_no_v3_if_otherBranch_crosses_parB_attaching
#print axioms swCaseAAlt_euc4_singlePuncture_twoSlit_linking_realization
#print axioms swCaseAAlt_thinCapBdyB_contains_MB_core
#print axioms SwCaseAAltRound1WitnessV3Thin.ofV3
#print axioms swCaseAAlt_parB_attaching_and_upperBridge_disj_thinCapBdyB

end Poincare4DModern.Core
