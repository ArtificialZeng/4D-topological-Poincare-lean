/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B5A_WallShrinkAndHelpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Group A0C6A: `UbaseExact` Core/Boundary Clearance & Native Collar Stage-1 Guard
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C6A_NativeCollarObs4D`)

Zero `SwFinal_99B*` dependency module exporting:
- `swFinalA0C6UbaseObs`, `swFinalA0C6_mem_UbaseExact_iff`
- `swFinalA0C6_capB_outer_mem_imgBall`, `swFinalA0C6_parBdry_mem_torus`
- `swFinalA0C6_nativeCollar_clear_anyStage1`
- `swFinalA0C6_ubaseObs_closed_and_clear_coreBdry`

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section GroupA0C6A

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
  {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

private abbrev A0C6Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
private abbrev A0C6Cap {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (isB : Bool) (i : Bool × S2BPuncIdx Sel) :=
  SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) isB)

/-- Closed union of the 4 obstacle sets carved out of `swFinalRoom01_N_br Sel R x` in
`swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext ∅ x`. -/
def swFinalA0C6UbaseObs
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G) (R : Bool → CdxAstraV3BDonorFamily Sel)
    (CA_ext : ∀ i, A0C6Cap R false i) (CB_ext : ∀ i, A0C6Cap R true i)
    (x : SwFinalGroupFPosIdx Sel) : Set M :=
  swBBPush06ParBranchP1Obs sep x.1 ∪ swFinalZeroCores G Sel ∪
    swFinalTopAll CA_ext CB_ext ∪ swFinalE1ThinDonorUnion R

lemma swFinalA0C6_mem_UbaseExact_iff
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, A0C6Cap R false i} {CB_ext : ∀ i, A0C6Cap R true i}
    (x : SwFinalGroupFPosIdx Sel) (m : M) :
    m ∈ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext ∅ x ↔
      m ∈ swFinalRoom01_N_br Sel R x ∧ m ∉ swFinalA0C6UbaseObs sep G Sel R CA_ext CB_ext x := by
  simp only [swFinalGroupA6UbaseExact, swFinalA0C6UbaseObs, mem_inter_iff, mem_compl_iff,
    mem_union, mem_empty_iff_false, not_false_eq_true, and_true, not_or]
  tauto

lemma swFinalA0C6_capB_outer_mem_imgBall (oc : Sub24OutwardCaps Qv hLift) (l : Qv.Q.S.κ)
    (p : StandardHandle) (hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖) :
    (oc.toF3S2.clean.capB l).disc.framing p ∈ (Qv.Q.cornerChart l).chart.imgBall := by
  rw [oc.toF3S2.clean.capB_outer_eq l p hp]
  exact (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
    ⟨_, ball_subset_closedBall (ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)), rfl⟩

lemma swFinalA0C6_parBdry_mem_torus (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (q : attachingRegion) :
    (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) y).map q ∈
      (S1.t y.1).torusMap (s2bParBranchTorusIdx y).2.1 '' modelPuncturedTorus4D := by
  have hBeq := swFinalGroupA4_s2bParBdry_eq_torusBasis (oc := oc) (sep := sep) y q
  have hq0 : |(q.1.2 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
  have hcos : (1 / 2 : ℝ) < Real.cos ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (q.1.2 : Euc 2) 0)
    have h2 : ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; nlinarith [abs_nonneg ((q.1.2 : Euc 2) 0), hq0]
    linarith
  let u : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0,
    by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
  have hu : (1 / 16 : ℝ) ≤ ‖(u : Euc 2) - torusBaseE0‖ ^ 2 := by
    have h0 : ((u : Euc 2) - torusBaseE0) 0 = -Real.cos ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) - 1 := by
      simp [u, rotAngle2D, torusAntiE0, torusBaseE0]
    have hsq := EuclideanSpace.norm_sq_eq ((u : Euc 2) - torusBaseE0)
    rw [Fin.sum_univ_two, h0] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
    nlinarith [sq_nonneg (((u : Euc 2) - torusBaseE0) 1)]
  cases hR : y.2.1.isRight
  · rw [hBeq.1 hR]
    exact ⟨torusBasisAMap q, ⟨((⟨q.1.1.1, q.2⟩, u),
      ⟨rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusBaseE0,
        by rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩),
      ⟨by change (1 / 16 : ℝ) ≤ _; nlinarith [sq_nonneg ‖q.1.1.1 - torusBaseE0‖], Set.mem_univ _⟩, rfl⟩, rfl⟩
  · rw [hBeq.2 hR]
    exact ⟨torusBasisBMap q, ⟨((u, ⟨q.1.1.1, q.2⟩),
      ⟨rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusAntiE0,
        by rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusAntiE0]⟩),
      ⟨by change (1 / 16 : ℝ) ≤ _; nlinarith [sq_nonneg ‖q.1.1.1 - torusBaseE0‖], Set.mem_univ _⟩, rfl⟩, rfl⟩

private lemma a0c6_parBdry_sub_thickening (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) y).map ⊆
      (S1.T y.1).stage.toThickened.thickening := by
  rintro _ ⟨q, rfl⟩
  rw [S1.stage1_thickening_eq y.1]
  exact ((Set.subset_iUnion (fun i => (S1.t y.1).torusMap i '' modelPuncturedTorus4D)
    (s2bParBranchTorusIdx y).2.1).trans subset_union_right) (swFinalA0C6_parBdry_mem_torus sep y q)

private lemma a0c6_parBdry_pw (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1) :
    Pairwise fun y₁ y₂ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq =>
      Disjoint (Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) y₁).map)
        (Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) y₂).map) := by
  rintro ⟨k₁, ⟨i₁, h₁⟩⟩ ⟨k₂, ⟨i₂, h₂⟩⟩ hne
  by_cases hk : k₁ = k₂
  · subst hk
    have hi : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
    have hdisj := (S1.T k₁).stage.toThickened.basis_pairwiseDisjoint hi
    cases i₁ <;> cases i₂ <;> exact hdisj
  · exact (S1.stage1_pw hk).mono (a0c6_parBdry_sub_thickening sep _) (a0c6_parBdry_sub_thickening sep _)

lemma swFinalA0C6_nativeCollar_clear_anyStage1
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, A0C6Cap R false i} {CB_ext : ∀ i, A0C6Cap R true i}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (x : A0C6Idx (sep := sep)) (k : Qv.Q.S.κ)
    (p : StandardHandle) (hlo : G.r_col x ≤ ‖(p.1 : Euc 2)‖) (hlt : ‖(p.1 : Euc 2)‖ < 1) :
    (G.C x).disc.framing p ∉ (S1.T k).stage.toThickened.thickening := by
  have hhalf : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := (G.hr_col x).1.trans hlo
  rw [G.collar x p hlo]
  have hCarZ : oc.toF3S2.clean.carrierUnion ⊆
      ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪ Z_res) :=
    (subset_union_left.trans subset_union_left).trans subset_union_left
  have hMain (l : Qv.Q.S.κ) (m : M) (hm_car : m ∈ oc.toF3S2.clean.carrierUnion)
      (hm_img : m ∈ (Qv.Q.cornerChart l).chart.imgBall)
      (hm_par : ∀ (sgn₂ : Bool) {α₂ ρ₂ : ℝ} (hα₂ : |α₂| ≤ 1 / 16) (hρ₂0 : 0 < ρ₂) (hρ₂ : ρ₂ ≤ 1 / 32),
        m ∉ (SwarmV5.swarmLiftParTorus Qv hLift l sgn₂ hα₂ hρ₂0 hρ₂).torusMap '' swarmFullThickTorus4D) :
      m ∉ (S1.T k).stage.toThickened.thickening := by
    intro hT; rw [S1.stage1_thickening_eq k] at hT
    rcases hT with hRet | hTor
    · exact disjoint_left.mp (h04A.hClear.1.1.2.2.2.2.1 k) hRet (hCarZ hm_car)
    · rcases mem_iUnion.mp hTor with ⟨j₂, z, hz, hzEq⟩
      have hEx := h04A.hClear.1.1.2.2.2.1 k j₂; have hSp := h04A.hClear.1.2.2.1 k j₂
      cases hk₂ : S1.kind k j₂ with
      | localFill => rw [hk₂] at hEx; exact disjoint_left.mp hEx.2 ⟨z, hz, hzEq⟩ (Or.inl (Or.inl (hCarZ hm_car)))
      | parallelTorus l₂ sgn₂ α₂ ρ₂ hα₂ hρ₂0 hρ₂ _ _ =>
        rw [hk₂] at hSp; rcases hSp with ⟨K_n, _, hKn_disj, hKn_split⟩
        by_cases hNeck : z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16
        · exact disjoint_left.mp hKn_disj (hzEq ▸ (hKn_split z hz).1 hNeck) (Or.inl (Or.inl (hCarZ hm_car)))
        · have hBody := hzEq ▸ (hKn_split z hz).2 hNeck
          by_cases hll : l = l₂
          · subst hll; exact hm_par sgn₂ hα₂ hρ₂0 hρ₂ hBody
          · rcases hBody with ⟨w, hw, hwEq⟩
            have hm_img₂ : m ∈ (Qv.Q.cornerChart l₂).chart.imgBall := by
              rw [← hwEq, (SwarmV5.swarmLiftParTorus Qv hLift l₂ sgn₂ hα₂ hρ₂0 hρ₂).torusMap_eq]
              exact (Qv.Q.cornerChart l₂).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l₂).scale_four.le
                ⟨_, ball_subset_closedBall (swarmParTorusMap_mem_ball4 sgn₂ hα₂ hρ₂0 hρ₂ hw), rfl⟩
            exact disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hll) hm_img hm_img₂
  obtain ⟨k_x, ⟨j | j, hp⟩⟩ := x
  · let l := S1.parTorusLabel k_x (j.cast (sep.hG_eq k_x)) hp
    let sgn := S1.parTorusSgn k_x (j.cast (sep.hG_eq k_x)) hp
    have hb := S1.parTorus_bounds k_x (j.cast (sep.hG_eq k_x)) hp
    obtain ⟨u', w', _, _, hn, _, hF⟩ := sub25BInj_parSubCap_framing_mem (oc.toF3S2.clean.capA l) sgn
      (extra05E_abs_eight_le_half hb.1) hb.2.1 hb.2.2 p
    change (sep.C_parA k_x j hp).disc.framing p ∉ _; rw [(sep.hCpar_collar k_x j hp p hhalf).1, hF]
    exact hMain l _ (mem_iUnion.mpr ⟨l, Or.inl ⟨(u', w'), rfl⟩⟩)
      (oc.toF3S2.capA_outer_mem_imgBall l (u', w') (by rw [hn]; exact hhalf))
      (fun sgn₂ α₂ ρ₂ hα₂ hρ₂0 hρ₂ hm => disjoint_left.mp (oc.toF3S2.clean.capA_open_disj_own_par l sgn₂ hα₂ hρ₂0 hρ₂)
        ⟨(u', w'), mem_ball_zero_iff.mpr (by rw [hn]; exact hlt), rfl⟩ hm)
  · let l := S1.parTorusLabel k_x (j.cast (sep.hG_eq k_x)) hp
    let sgn := S1.parTorusSgn k_x (j.cast (sep.hG_eq k_x)) hp
    have hb := S1.parTorus_bounds k_x (j.cast (sep.hG_eq k_x)) hp
    obtain ⟨u', w', _, _, hn, _, hF⟩ := sub25BInj_parSubCap_framing_mem (oc.toF3S2.clean.capB l) sgn
      (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2 p
    change (sep.C_parB k_x j hp).disc.framing p ∉ _; rw [(sep.hCpar_collar k_x j hp p hhalf).2, hF]
    exact hMain l _ (mem_iUnion.mpr ⟨l, Or.inr ⟨(u', w'), rfl⟩⟩)
      (swFinalA0C6_capB_outer_mem_imgBall oc l (u', w') (by rw [hn]; exact hhalf))
      (fun sgn₂ α₂ ρ₂ hα₂ hρ₂0 hρ₂ hm => disjoint_left.mp (oc.toF3S2.clean.capB_open_disj_own_par l sgn₂ hα₂ hρ₂0 hρ₂)
        ⟨(u', w'), mem_ball_zero_iff.mpr (by rw [hn]; exact hlt), rfl⟩ hm)

/-- **Theorem 1 (`swFinalA0C6_ubaseObs_closed_and_clear_coreBdry`)**:
Full native-collar room containment in `swFinalRoom01_N_br Sel R x`, closedness of
`swFinalA0C6UbaseObs`, boundary clearance on `s2bParBdry x.1`, and outer-collar core clearance on
`{u' | G.r_col x.1 ≤ ‖u'.1‖}`. -/
theorem swFinalA0C6_ubaseObs_closed_and_clear_coreBdry
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, A0C6Cap R false i} {CB_ext : ∀ i, A0C6Cap R true i}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext) :
    (∀ x : SwFinalGroupFPosIdx Sel, Set.range (G.C x.1).disc.framing ⊆ swFinalRoom01_N_br Sel R x) ∧
    (∀ x : SwFinalGroupFPosIdx Sel, IsClosed (swFinalA0C6UbaseObs sep G Sel R CA_ext CB_ext x)) ∧
    (∀ x : SwFinalGroupFPosIdx Sel,
      Disjoint (swFinalA0C6UbaseObs sep G Sel R CA_ext CB_ext x)
        (Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x.1).map)) ∧
    (∀ x : SwFinalGroupFPosIdx Sel, ∀ u' : ClosedD2, G.r_col x.1 ≤ ‖u'.1‖ →
      (G.C x.1).disc.core u' ∉ swFinalA0C6UbaseObs sep G Sel R CA_ext CB_ext x) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hZero_cl : IsClosed (swFinalZeroCores G Sel) :=
    (G.lf.comp_injective Subtype.val_injective).subset (fun y => (G.C y.1).disc.range_core_subset)
      |>.isClosed_iUnion fun y => (isCompact_range (G.C y.1).disc.core.continuous).isClosed
  have hBdry_disj (x : SwFinalGroupFPosIdx Sel) :
      Disjoint (swFinalA0C6UbaseObs sep G Sel R CA_ext CB_ext x)
        (Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x.1).map) := by
    rw [Set.disjoint_left]; rintro m hObs ⟨q, rfl⟩
    let j_x := (s2bParBranchTorusIdx x.1).2.1
    have hpar_x : S1.isParTorus x.1.1 j_x := (s2bParBranchTorusIdx x.1).2.2
    have hm_tor : (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x.1).map q ∈
        (S1.t x.1.1).torusMap j_x '' modelPuncturedTorus4D := swFinalA0C6_parBdry_mem_torus sep x.1 q
    have hm_T : (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x.1).map q ∈
        (S1.T x.1.1).stage.toThickened.thickening := a0c6_parBdry_sub_thickening sep x.1 ⟨q, rfl⟩
    have hm_car : (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x.1).map q ∈ oc.toF3S2.clean.carrierUnion := by
      have h1 : (1 / 2 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖ := by rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num
      have hrc : G.r_col x.1 ≤ ‖(q.1.1 : Euc 2)‖ := by rw [mem_sphere_zero_iff_norm.mp q.2]; exact (G.hr_col x.1).2.le
      rw [← (G.C x.1).disc.agrees_boundary q, G.collar x.1 q.1 hrc]
      rcases x with ⟨⟨k_x, ⟨j | j, hp⟩⟩, _⟩
      · let l := S1.parTorusLabel k_x (j.cast (sep.hG_eq k_x)) hp
        have hb := S1.parTorus_bounds k_x (j.cast (sep.hG_eq k_x)) hp
        obtain ⟨u', w', _, _, _, _, hF⟩ := sub25BInj_parSubCap_framing_mem (oc.toF3S2.clean.capA l)
          (S1.parTorusSgn k_x (j.cast (sep.hG_eq k_x)) hp) (extra05E_abs_eight_le_half hb.1) hb.2.1 hb.2.2 q.1
        change (sep.C_parA k_x j hp).disc.framing q.1 ∈ _; rw [(sep.hCpar_collar k_x j hp q.1 h1).1, hF]
        exact mem_iUnion.mpr ⟨l, Or.inl ⟨(u', w'), rfl⟩⟩
      · let l := S1.parTorusLabel k_x (j.cast (sep.hG_eq k_x)) hp
        have hb := S1.parTorus_bounds k_x (j.cast (sep.hG_eq k_x)) hp
        obtain ⟨u', w', _, _, _, _, hF⟩ := sub25BInj_parSubCap_framing_mem (oc.toF3S2.clean.capB l)
          (S1.parTorusSgn k_x (j.cast (sep.hG_eq k_x)) hp) (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2 q.1
        change (sep.C_parB k_x j hp).disc.framing q.1 ∈ _; rw [(sep.hCpar_collar k_x j hp q.1 h1).2, hF]
        exact mem_iUnion.mpr ⟨l, Or.inr ⟨(u', w'), rfl⟩⟩
    have hCar_not_col (l : Qv.Q.S.κ) :
        (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) x.1).map q ∉ Set.range (Qv.Q.S.outerCollar l).collarMap := by
      rcases mem_iUnion.mp hm_car with ⟨m_c, hA | hB⟩
      · exact Set.disjoint_left.mp (oc.toF3S2.clean.capA_disj_collar m_c l) hA
      · exact Set.disjoint_left.mp (oc.toF3S2.clean.capB_disj_collar m_c l) hB
    rcases hObs with (((hP1 | hZero) | hTop) | hDon)
    · rcases hP1 with (((((hForT | hLoc) | hOwnCol) | hForCol) | hDual) | hCresc)
      · rcases mem_iUnion.mp hForT with ⟨⟨l, hlk⟩, hl⟩
        exact Set.disjoint_left.mp (S1.stage1_pw hlk) hl hm_T
      · exact Set.disjoint_left.mp (s2b_stage1ParTorus_clear_localFillGrope S1 hpar_x) hm_tor hLoc
      · exact hCar_not_col x.1.1 (Set.image_subset_range _ _ hOwnCol)
      · rcases mem_iUnion.mp hForCol with ⟨⟨l, _⟩, hl⟩; exact hCar_not_col l hl
      · rcases mem_iUnion.mp hDual with ⟨m_d, hm_d⟩
        exact Set.disjoint_left.mp (sep.hM1_clear_stage1Tor m_d x.1.1 j_x) hm_tor (Or.inr hm_d)
      · exact Set.disjoint_left.mp (s2b_stage1ParTorus_clear_crescent Qv hLift
          hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint (fun _ h => Or.inl (Or.inr h))
          h04A.hClear.1.1 hpar_x) hm_tor hCresc
    · rcases mem_iUnion.mp hZero with ⟨⟨y, hy0⟩, u, huEq⟩
      have hyx : y ≠ x.1 := fun h => x.2 (h ▸ hy0)
      by_cases hlt : ‖(u : Euc 2)‖ < 1
      · exact G.open_disj y u (mem_ball_zero_iff.mpr hlt)
          (huEq.symm ▸ Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1.1, hm_T⟩)))
      · have heq1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hlt)
        let qy : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr heq1⟩
        exact Set.disjoint_left.mp (a0c6_parBdry_pw sep hyx) ⟨qy, rfl⟩
          ⟨q, (((G.C y).disc.agrees_boundary qy).symm.trans huEq).symm⟩
    · exact Set.disjoint_left.mp
        ((swV3BSub32_04B_staticObs_unpack S1 ((swV3BSub32_04B_topAll_isClosed_and_clear h04A).2.mono_right subset_union_left)).1 x.1.1)
        hTop hm_T
    · rcases mem_iUnion.mp hDon with ⟨i, hi⟩
      exact Set.disjoint_left.mp ((swV3BSub32_04B_staticObs_unpack S1 (h04A.hDon i).2.2.2.2.2.1).1 x.1.1) hi hm_T
  refine ⟨fun x => (swFinalRoom01_N_br_props Sel R).2.2.2.1 x,
    fun x => (((swBBPush06_actualParBranch_P1Obs_isClosed hFull sep x.1).union hZero_cl).union
      (swV3BSub32_04B_topAll_isClosed_and_clear h04A).1).union (swFinalE1_donorUnions_closed_and_clear h04A).2.1,
    hBdry_disj, fun x u' hrc hObs => ?_⟩
  rcases hObs with (((hP1 | hZero) | hTop) | hDon)
  · rcases hP1 with (((((hForT | hLoc) | hOwnCol) | hForCol) | hDual) | hCresc)
    · exact Set.disjoint_left.mp (G.core_disj x.1) ⟨u', rfl⟩ (Or.inl (Or.inl (Or.inl hForT)))
    · exact Set.disjoint_left.mp (G.core_disj x.1) ⟨u', rfl⟩
        (Or.inl (Or.inl (Or.inr (swPosGenus_s2bLocalFillGropeUnion_sub_s24cLocalFillUnion S1 hLoc))))
    · exact Set.disjoint_left.mp (G.core_disj x.1) ⟨u', rfl⟩ (Or.inl (Or.inr (Or.inl hOwnCol)))
    · exact Set.disjoint_left.mp (G.core_disj x.1) ⟨u', rfl⟩ (Or.inl (Or.inr (Or.inr hForCol)))
    · rcases mem_iUnion.mp hDual with ⟨m_d, hm_d⟩
      exact Set.disjoint_left.mp (G.core_disj x.1) ⟨u', rfl⟩ (Or.inr (mem_iUnion.mpr ⟨m_d, Or.inr hm_d⟩))
    · by_cases hlt : ‖u'.1‖ < 1
      · exact G.open_disj x.1 u' (mem_ball_zero_iff.mpr hlt) (Or.inr hCresc)
      · have heq1 : ‖u'.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u'.2) (not_lt.mp hlt)
        let qx : attachingRegion := ⟨(u', ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr heq1⟩
        exact Set.disjoint_left.mp (hBdry_disj x) (Or.inl (Or.inl (Or.inl (Or.inr hCresc))))
          ⟨qx, ((G.C x.1).disc.agrees_boundary qx).symm⟩
  · rcases mem_iUnion.mp hZero with ⟨⟨y, hy0⟩, v, hvEq⟩
    have hxy : x.1 ≠ y := fun h => x.2 (h ▸ hy0)
    linarith [(G.hit_lt_rcol_pair x.1 y hxy u' v hvEq.symm).1]
  · exact Set.disjoint_left.mp (swV3BSub32_04B_topAll_isClosed_and_clear h04A).2 hTop
      (Or.inr (mem_iUnion.mpr ⟨x.1, u', rfl⟩))
  · rcases mem_iUnion.mp hDon with ⟨i, hi⟩
    rcases hi with ⟨z, hz, hzEq⟩
    exact Set.disjoint_left.mp (h04A.hDon i).2.2.2.2.2.2.1
      ⟨_, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
        (torusNormalScale_mem_torus (by norm_num) (by norm_num) hz), hzEq⟩
      (mem_iUnion.mpr ⟨x.1, u', rfl⟩)

end GroupA0C6A

#print axioms Poincare4DModern.Core.swFinalA0C6_ubaseObs_closed_and_clear_coreBdry

end Poincare4DModern.Core
