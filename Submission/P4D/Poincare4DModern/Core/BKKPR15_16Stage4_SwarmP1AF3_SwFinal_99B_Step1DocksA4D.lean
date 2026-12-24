/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA5_ZeroWallAndPuncLowerLocal4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA6_SimultaneousABBaseRooms4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Step 1 Slice A2a: Flank-Strip Core & Native-Collar Tube Guard (`SwFinal_99B_Step1DocksA4D`)
Exports `swFinal99B_step1_nativeCollar_clear_anyStage1` and `swFinal99B_step1_flank_tube_clear`.
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Step1DocksA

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

private abbrev S1DAIdx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
private abbrev S1DACap {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (isB : Bool) (i : Bool × S2BPuncIdx Sel) :=
  SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) isB)
private abbrev S1DATor {Sel : Extra05EPunctureSelection G} (p : S2BPuncIdx Sel) := swFinalGroupA4Tor Sel p
private abbrev S1DAMap {Sel : Extra05EPunctureSelection G} (p : S2BPuncIdx Sel) : Euc4 → M :=
  (S1.t (S1DATor p).1).torusMap (S1DATor p).2
private abbrev S1DAY {Sel : Extra05EPunctureSelection G} (p : S2BPuncIdx Sel) := (Sel.partner p.1 p.2).1
private abbrev S1DAFlank {Sel : Extra05EPunctureSelection G}
    (p : S2BPuncIdx Sel) (t_p lam s₁ s₂ t : ℝ) (u : BoundaryS1) : Euc4 :=
  if swFinalGroupA4IsB Sel p then
    torusThickMap (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
      (rotAngle2D (lam * s₁) (rotAngle2D t_p torusBaseE0)) ((1 + t) • tgReflX2D false u.1)
  else
    torusThickMap (rotAngle2D (lam * s₁) (rotAngle2D t_p torusBaseE0))
      (rotAngle2D s₂ torusAntiE0) ((1 + t) • u.1)

/-- Open native outer-collar points `G.r_col x ≤ ‖p.1‖ < 1` avoid every Stage-1 thickening `S1.T k`. -/
theorem swFinal99B_step1_nativeCollar_clear_anyStage1
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, S1DACap R false i} {CB_ext : ∀ i, S1DACap R true i}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (x : S1DAIdx (sep := sep)) (k : Qv.Q.S.κ)
    (p : StandardHandle) (hlo : G.r_col x ≤ ‖(p.1 : Euc 2)‖) (hlt : ‖(p.1 : Euc 2)‖ < 1) :
    (G.C x).disc.framing p ∉ (S1.T k).stage.toThickened.thickening := by
  have hhalf : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := (G.hr_col x).1.trans hlo
  rw [G.collar x p hlo]
  have hCarZ : oc.toF3S2.clean.carrierUnion ⊆ ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪ Z_res) :=
    (subset_union_left.trans subset_union_left).trans subset_union_left
  have hMain (l : Qv.Q.S.κ) (m : M) (hm_car : m ∈ oc.toF3S2.clean.carrierUnion) (hm_img : m ∈ (Qv.Q.cornerChart l).chart.imgBall)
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
    exact hMain l _ (mem_iUnion.mpr ⟨l, Or.inl ⟨(u', w'), rfl⟩⟩) (oc.toF3S2.capA_outer_mem_imgBall l (u', w') (by rw [hn]; exact hhalf))
      (fun sgn₂ α₂ ρ₂ hα₂ hρ₂0 hρ₂ hm => disjoint_left.mp (oc.toF3S2.clean.capA_open_disj_own_par l sgn₂ hα₂ hρ₂0 hρ₂)
        ⟨(u', w'), mem_ball_zero_iff.mpr (by rw [hn]; exact hlt), rfl⟩ hm)
  · let l := S1.parTorusLabel k_x (j.cast (sep.hG_eq k_x)) hp
    let sgn := S1.parTorusSgn k_x (j.cast (sep.hG_eq k_x)) hp
    have hb := S1.parTorus_bounds k_x (j.cast (sep.hG_eq k_x)) hp
    obtain ⟨u', w', _, _, hn, _, hF⟩ := sub25BInj_parSubCap_framing_mem (oc.toF3S2.clean.capB l) sgn
      (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2 p
    change (sep.C_parB k_x j hp).disc.framing p ∉ _; rw [(sep.hCpar_collar k_x j hp p hhalf).2, hF]
    have hm_img : (oc.toF3S2.clean.capB l).disc.framing (u', w') ∈ (Qv.Q.cornerChart l).chart.imgBall := by
      rw [oc.toF3S2.clean.capB_outer_eq l (u', w') (by rw [hn]; exact hhalf)]
      exact (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le
        ⟨_, ball_subset_closedBall (ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (swarmModelMeridianB_framing_subset_ball2 ⟨(u', w'), rfl⟩)), rfl⟩
    exact hMain l _ (mem_iUnion.mpr ⟨l, Or.inr ⟨(u', w'), rfl⟩⟩) hm_img
      (fun sgn₂ α₂ ρ₂ hα₂ hρ₂0 hρ₂ hm => disjoint_left.mp (oc.toF3S2.clean.capB_open_disj_own_par l sgn₂ hα₂ hρ₂0 hρ₂)
        ⟨(u', w'), mem_ball_zero_iff.mpr (by rw [hn]; exact hlt), rfl⟩ hm)

private lemma s1da_norm_rotAnti (t : ℝ) : ‖rotAngle2D t torusAntiE0‖ = 1 := by
  rw [norm_rotAngle2D, norm_torusAntiE0]

private lemma s1da_flank_pt_clear
    {Sel : Extra05EPunctureSelection G} (p : S2BPuncIdx Sel) {t_p lam : ℝ} (hlam : 0 < lam ∧ lam ≤ 1 / 4)
    (htp : if (S1DAY p).2.1.isLeft then -(3 / 4 : ℝ) ≤ t_p - lam / 4 ∧ t_p + lam / 4 ≤ -(1 / 4)
      else -(5 / 4 : ℝ) ≤ t_p - lam / 4 ∧ t_p + lam / 4 ≤ -(3 / 4))
    {s₁ s₂ : ℝ} (hs₁ : |s₁| ≤ 3 / 16) (hs₂_lo : 3 / 8 ≤ |s₂|) (hs₂_hi : |s₂| ≤ 5 / 8) (u : BoundaryS1) :
    let pt := S1DAFlank (sep := sep) p t_p lam s₁ s₂ 0 u
    pt ∈ modelPuncturedTorus4D ∧ S1DAMap p pt ∈ swFinalGroupA4Wedge Sel p t_p lam ∧
    S1DAMap p pt ∉ Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) (S1DAY p)).map ∧
    S1DAMap p pt ∉ Set.range (G.C (S1DAY p)).disc.core := by
  intro pt
  have hu1 : ‖(u : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hrot (a b : ℝ) (v : Euc 2) : rotAngle2D a (rotAngle2D b v) = rotAngle2D (b + a) v := by
    ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring
  have hls : |lam * s₁| ≤ lam / 4 := by rw [abs_mul, abs_of_pos hlam.1]; nlinarith [hlam.1]
  have hnB : ‖rotAngle2D (lam * s₁) (rotAngle2D t_p torusBaseE0)‖ = 1 := by
    rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0]
  have hpt_mod : pt ∈ modelPuncturedTorus4D := by
    cases hB : swFinalGroupA4IsB Sel p
    · let θ : BoundaryS1 := ⟨rotAngle2D (lam * s₁) (rotAngle2D t_p torusBaseE0), mem_sphere_zero_iff_norm.mpr hnB⟩
      let φ : BoundaryS1 := ⟨rotAngle2D s₂ torusAntiE0, mem_sphere_zero_iff_norm.mpr (s1da_norm_rotAnti s₂)⟩
      refine ⟨((θ, φ), ⟨u.1, mem_closedBall_zero_iff.mpr hu1.le⟩), ⟨?_, Set.mem_univ _⟩, by simp [pt, S1DAFlank, hB, θ, φ]⟩
      have hcos : (1 / 2 : ℝ) < Real.cos s₂ := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := s₂)
        have hsq : s₂ ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg s₂]
        linarith
      have h0 : ((φ : Euc 2) - torusBaseE0) 0 = -Real.cos s₂ - 1 := by simp [φ, rotAngle2D, torusAntiE0, torusBaseE0]
      have hsq := EuclideanSpace.norm_sq_eq ((φ : Euc 2) - torusBaseE0)
      rw [Fin.sum_univ_two, h0] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
      change (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2
      nlinarith [sq_nonneg (((φ : Euc 2) - torusBaseE0) 1), sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖]
    · let θ : BoundaryS1 := ⟨rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0, mem_sphere_zero_iff_norm.mpr (s1da_norm_rotAnti _)⟩
      let φ : BoundaryS1 := ⟨rotAngle2D (lam * s₁) (rotAngle2D t_p torusBaseE0), mem_sphere_zero_iff_norm.mpr hnB⟩
      refine ⟨((θ, φ), ⟨tgReflX2D false u.1, mem_closedBall_zero_iff.mpr (by rw [tgReflX2D_norm false, hu1])⟩),
        ⟨?_, Set.mem_univ _⟩, by simp [pt, S1DAFlank, hB, θ, φ]⟩
      have hL : (S1DAY p).2.1.isLeft = false := by cases hS : (S1DAY p).2.1 <;> simp [swFinalGroupA4IsB, S1DAY, hS] at hB ⊢
      have htpB : -(5 / 4 : ℝ) ≤ t_p - lam / 4 ∧ t_p + lam / 4 ≤ -(3 / 4) := by simpa [hL] using htp
      have hsin : (1 / 2 : ℝ) < Real.sin (-(t_p + lam * s₁)) := by
        rw [← Real.sin_pi_div_six]
        exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_gt_three, (abs_le.mp hls).2, htpB.2], by linarith [Real.pi_gt_three, (abs_le.mp hls).1, htpB.1]⟩
          (by linarith [Real.pi_lt_four, (abs_le.mp hls).2, htpB.2])
      rw [Real.sin_neg] at hsin
      have h1 : ((φ : Euc 2) - torusBaseE0) 1 = Real.sin (t_p + lam * s₁) := by
        rw [show (φ : Euc 2) = rotAngle2D (t_p + lam * s₁) torusBaseE0 from hrot _ _ _]; simp [rotAngle2D, torusBaseE0]
      have hsq := EuclideanSpace.norm_sq_eq ((φ : Euc 2) - torusBaseE0)
      rw [Fin.sum_univ_two, h1] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
      change (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2
      nlinarith [sq_nonneg (((φ : Euc 2) - torusBaseE0) 0), sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖]
  have hwdg : S1DAMap p pt ∈ swFinalGroupA4Wedge Sel p t_p lam := by
    let zW : Euc4 := euc2ProdToEuc4 (WithLp.toLp 2 ![lam * s₁, s₂], u.1)
    have hzW : |zW 0| ≤ lam / 4 ∧ |zW 1| ≤ 3 / 4 ∧ ‖euc4SndCLM zW‖ ≤ 1 :=
      ⟨by change |lam * s₁| ≤ lam / 4; exact hls, by change |s₂| ≤ 3 / 4; linarith,
       by rw [show euc4SndCLM zW = u.1 by ext i; fin_cases i <;> rfl, hu1]⟩
    unfold swFinalGroupA4Wedge; cases hB : swFinalGroupA4IsB Sel p
    · simp only [Bool.false_eq_true, ↓reduceIte]; refine ⟨pt, ⟨zW, hzW, ?_⟩, rfl⟩
      simp only [pt, S1DAFlank, hB, Bool.false_eq_true, ↓reduceIte, add_zero, one_smul, swAlphaBody07TorusDockAModel, zW]
      rw [hrot]; congr 1; ext i; fin_cases i <;> rfl
    · simp only [↓reduceIte]; refine ⟨pt, ⟨zW, hzW, ?_⟩, rfl⟩
      simp only [pt, S1DAFlank, hB, ↓reduceIte, add_zero, one_smul, swV3BGlue06TorusDockBModel, zW]
      rw [hrot]; congr 1
  have hnotBdry : S1DAMap p pt ∉ Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) (S1DAY p)).map := by
    rintro ⟨q_att, hq_eq⟩
    set q0 : ℝ := (1 / 8 : ℝ) * (q_att.1.2 : Euc 2) 0
    have hq0_8 : |q0| ≤ 1 / 8 := by
      have h1 : |(q_att.1.2 : Euc 2) 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q_att.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q_att.1.2.2)
      dsimp only [q0]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
    have hnq0 : ‖rotAngle2D q0 torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
    have hanti_q : (1 / 16 : ℝ) ≤ ‖rotAngle2D q0 torusAntiE0 - torusBaseE0‖ ^ 2 := by
      have hcos : (1 / 2 : ℝ) < Real.cos q0 := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := q0)
        have hsq : q0 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg q0]
        linarith
      have h0 : (rotAngle2D q0 torusAntiE0 - torusBaseE0) 0 = -Real.cos q0 - 1 := by simp [rotAngle2D, torusAntiE0, torusBaseE0]
      have hsq := EuclideanSpace.norm_sq_eq (rotAngle2D q0 torusAntiE0 - torusBaseE0)
      rw [Fin.sum_univ_two, h0] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
      nlinarith [sq_nonneg ((rotAngle2D q0 torusAntiE0 - torusBaseE0) 1)]
    have hBdry := swFinalGroupA4_s2bParBdry_eq_torusBasis (oc := oc) (sep := sep) (S1DAY p) q_att
    cases hB : swFinalGroupA4IsB Sel p
    · have hA_mod : torusBasisAMap q_att ∈ modelPuncturedTorus4D := by
        let θq : BoundaryS1 := ⟨q_att.1.1.1, q_att.2⟩
        let φq : BoundaryS1 := ⟨rotAngle2D q0 torusAntiE0, mem_sphere_zero_iff_norm.mpr hnq0⟩
        let vq : ClosedD2 := ⟨rotAngle2D ((1 / 8 : ℝ) * (q_att.1.2 : Euc 2) 1) torusBaseE0,
          mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
        exact ⟨((θq, φq), vq), ⟨by change (1 / 16 : ℝ) ≤ _; nlinarith [sq_nonneg ‖(θq : Euc 2) - torusBaseE0‖], Set.mem_univ _⟩, rfl⟩
      have hmod := (S1.t (S1DATor p).1).htor_inj (S1DATor p).2 hpt_mod hA_mod (hq_eq.symm.trans (hBdry.1 hB))
      have hinv1 := torusThickInv_leftInverse hnB (s1da_norm_rotAnti s₂) hu1.le
      have hinv2 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp q_att.2) hnq0
        (by rw [norm_rotAngle2D, norm_torusBaseE0] : ‖rotAngle2D ((1 / 8 : ℝ) * (q_att.1.2 : Euc 2) 1) torusBaseE0‖ ≤ 1)
      have hφEq : rotAngle2D s₂ torusAntiE0 = rotAngle2D q0 torusAntiE0 := by
        have h := congrArg torusThickInvPhi hmod
        simp only [pt, S1DAFlank, hB, Bool.false_eq_true, ↓reduceIte, add_zero, one_smul, torusBasisAMap] at h
        rwa [hinv1.2.1, hinv2.2.1] at h
      have hdiff : rotAngle2D (s₂ - q0) torusAntiE0 = torusAntiE0 := by
        have h := congrArg (rotAngle2D (-q0)) hφEq
        rw [hrot, hrot, add_neg_cancel, rotAngle2D_zero] at h; simpa [sub_eq_add_neg] using h
      have hsin0 : Real.sin (s₂ - q0) = 0 := by
        have h1 := congrArg (fun v : Euc 2 => v 1) hdiff; simp [rotAngle2D, torusAntiE0] at h1; exact h1
      rcases le_or_gt 0 s₂ with hnn | hneg
      · rw [abs_of_nonneg hnn] at hs₂_lo hs₂_hi
        linarith [Real.sin_pos_of_pos_of_lt_pi (x := s₂ - q0) (by linarith [(abs_le.mp hq0_8).2]) (by linarith [(abs_le.mp hq0_8).1, Real.pi_gt_three])]
      · rw [abs_of_neg hneg] at hs₂_lo hs₂_hi
        have hp := Real.sin_pos_of_pos_of_lt_pi (x := -(s₂ - q0)) (by linarith [(abs_le.mp hq0_8).1]) (by linarith [(abs_le.mp hq0_8).2, Real.pi_gt_three])
        rw [Real.sin_neg] at hp; linarith
    · have hB_mod : torusBasisBMap q_att ∈ modelPuncturedTorus4D := by
        let θq : BoundaryS1 := ⟨rotAngle2D q0 torusAntiE0, mem_sphere_zero_iff_norm.mpr hnq0⟩
        let φq : BoundaryS1 := ⟨q_att.1.1.1, q_att.2⟩
        let vq : ClosedD2 := ⟨rotAngle2D ((1 / 8 : ℝ) * (q_att.1.2 : Euc 2) 1) torusAntiE0, mem_closedBall_zero_iff.mpr (s1da_norm_rotAnti _).le⟩
        exact ⟨((θq, φq), vq), ⟨by change (1 / 16 : ℝ) ≤ _; nlinarith [sq_nonneg ‖(φq : Euc 2) - torusBaseE0‖], Set.mem_univ _⟩, rfl⟩
      have hmod := (S1.t (S1DATor p).1).htor_inj (S1DATor p).2 hpt_mod hB_mod (hq_eq.symm.trans (hBdry.2 hB))
      have hinv1 := torusThickInv_leftInverse (s1da_norm_rotAnti (swV3BGlue06ThetaAng s₂)) hnB (by rw [tgReflX2D_norm false, hu1])
      have hinv2 := torusThickInv_leftInverse hnq0 (mem_sphere_zero_iff_norm.mp q_att.2)
        (s1da_norm_rotAnti ((1 / 8 : ℝ) * (q_att.1.2 : Euc 2) 1)).le
      have hθEq : rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0 = rotAngle2D q0 torusAntiE0 := by
        have h := congrArg torusThickInvTheta hmod
        simp only [pt, S1DAFlank, hB, ↓reduceIte, add_zero, one_smul, torusBasisBMap] at h; rwa [hinv1.1, hinv2.1] at h
      have hdiff : rotAngle2D (swV3BGlue06ThetaAng s₂ - q0) torusAntiE0 = torusAntiE0 := by
        have h := congrArg (rotAngle2D (-q0)) hθEq
        rw [hrot, hrot, add_neg_cancel, rotAngle2D_zero] at h; simpa [sub_eq_add_neg] using h
      have hcos1 : Real.cos (swV3BGlue06ThetaAng s₂ - q0) = 1 := by
        have h0 := congrArg (fun v : Euc 2 => v 0) hdiff; simp [rotAngle2D, torusAntiE0] at h0; exact h0
      rcases le_or_gt 0 s₂ with hnn | hneg
      · rw [abs_of_nonneg hnn] at hs₂_lo hs₂_hi
        have hlt : Real.cos (swV3BGlue06ThetaAng s₂ - q0) < Real.cos 0 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨by unfold swV3BGlue06ThetaAng; linarith [(abs_le.mp hq0_8).2], by unfold swV3BGlue06ThetaAng; linarith [(abs_le.mp hq0_8).1, Real.pi_gt_three]⟩
          (by unfold swV3BGlue06ThetaAng; linarith [(abs_le.mp hq0_8).2])
        rw [Real.cos_zero] at hlt; linarith
      · rw [abs_of_neg hneg] at hs₂_lo hs₂_hi
        have hn : Real.cos (-(swV3BGlue06ThetaAng s₂ - q0)) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
          (by unfold swV3BGlue06ThetaAng; linarith [(abs_le.mp hq0_8).1, Real.pi_lt_four])
          (by unfold swV3BGlue06ThetaAng; linarith [(abs_le.mp hq0_8).2, Real.pi_gt_three])
        rw [Real.cos_neg] at hn; linarith
  refine ⟨hpt_mod, hwdg, hnotBdry, ?_⟩
  rintro ⟨u₀, hu₀⟩
  by_cases hu1lt : ‖(u₀ : Euc 2)‖ < 1
  · have hm_T : S1DAMap p pt ∈ (S1.T (S1DATor p).1).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨(S1DATor p).2, pt, hpt_mod, rfl⟩)
    exact G.open_disj (S1DAY p) u₀ (mem_ball_zero_iff.mpr hu1lt)
      (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨(S1DATor p).1, hu₀ ▸ hm_T⟩)))
  · let q_att : attachingRegion := ⟨(u₀, ⟨0, mem_closedBall_self zero_le_one⟩),
      mem_sphere_zero_iff_norm.mpr (le_antisymm (mem_closedBall_zero_iff.mp u₀.2) (not_lt.mp hu1lt))⟩
    exact hnotBdry ⟨q_att, ((G.C (S1DAY p)).disc.agrees_boundary q_att).symm.trans hu₀⟩

private lemma s1da_flankMap_cont {Sel : Extra05EPunctureSelection G} (p : S2BPuncIdx Sel) (t_p lam : ℝ) :
    Continuous (fun q : (ℝ × ℝ × BoundaryS1) × ℝ => S1DAFlank (sep := sep) p t_p lam q.1.1 q.1.2.1 q.2 q.1.2.2) := by
  have hrot (f : (ℝ × ℝ × BoundaryS1) × ℝ → ℝ) (hf : Continuous f) (v : Euc 2) : Continuous (fun q => rotAngle2D (f q) v) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact ((Real.continuous_cos.comp hf).mul continuous_const).sub ((Real.continuous_sin.comp hf).mul continuous_const)
    · exact ((Real.continuous_sin.comp hf).mul continuous_const).add ((Real.continuous_cos.comp hf).mul continuous_const)
  have hs1 : Continuous (fun q : (ℝ × ℝ × BoundaryS1) × ℝ => q.1.1) := continuous_fst.comp continuous_fst
  have hs2 : Continuous (fun q : (ℝ × ℝ × BoundaryS1) × ℝ => q.1.2.1) := continuous_fst.comp (continuous_snd.comp continuous_fst)
  have hu : Continuous (fun q : (ℝ × ℝ × BoundaryS1) × ℝ => (q.1.2.2 : Euc 2)) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))
  have ht : Continuous (fun q : (ℝ × ℝ × BoundaryS1) × ℝ => (1 : ℝ) + q.2) := continuous_const.add continuous_snd
  dsimp only [S1DAFlank]; split_ifs
  · have hrefl : Continuous (fun q : (ℝ × ℝ × BoundaryS1) × ℝ => tgReflX2D false (q.1.2.2 : Euc 2)) := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hu).neg
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hu
    exact s32c_torusThickMap_continuous.comp
      (((hrot _ (continuous_const.add (continuous_const.mul hs2)) _).prodMk (hrot _ (continuous_const.mul hs1) _)).prodMk (ht.smul hrefl))
  · exact s32c_torusThickMap_continuous.comp
      (((hrot _ (continuous_const.mul hs1) _).prodMk (hrot _ hs2 _)).prodMk (ht.smul hu))

/-- Compact flank-strip tube `K_flank ⊆ W_p` avoiding all cores and all native outer collars. -/
theorem swFinal99B_step1_flank_tube_clear
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, S1DACap R false i} {CB_ext : ∀ i, S1DACap R true i}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (p : S2BPuncIdx Sel) {t_p lam : ℝ} (hlam : 0 < lam ∧ lam ≤ 1 / 4)
    (htp : if ((Sel.partner p.1 p.2).1).2.1.isLeft then
        -(3 / 4 : ℝ) ≤ t_p - lam / 4 ∧ t_p + lam / 4 ≤ -(1 / 4)
      else -(5 / 4 : ℝ) ≤ t_p - lam / 4 ∧ t_p + lam / 4 ≤ -(3 / 4))
    {W_p : Set M} (hWp_open : IsOpen W_p) (hWp_wdg : swFinalGroupA4Wedge Sel p t_p lam ⊆ W_p) :
    ∃ δ_core : ℝ, 0 < δ_core ∧
      ∀ (c : ℝ), 0 < c → c ≤ δ_core →
        ∃ K_flank : Set M, IsCompact K_flank ∧ K_flank ⊆ W_p ∧
          (∀ z, Disjoint (Set.range (G.C z).disc.core) K_flank) ∧
          (∀ z (q : StandardHandle), G.r_col z ≤ ‖(q.1 : Euc 2)‖ → (G.C z).disc.framing q ∉ K_flank) ∧
          ∀ (s₁ s₂ t : ℝ) (u : BoundaryS1), |s₁| ≤ 3 / 16 → 3 / 8 ≤ |s₂| → |s₂| ≤ 5 / 8 →
            0 ≤ t → t ≤ c →
            (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2
              (if swFinalGroupA4IsB Sel p then
                torusThickMap (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
                  (rotAngle2D (lam * s₁) (rotAngle2D t_p torusBaseE0)) ((1 + t) • tgReflX2D false u.1)
              else
                torusThickMap (rotAngle2D (lam * s₁) (rotAngle2D t_p torusBaseE0))
                  (rotAngle2D s₂ torusAntiE0) ((1 + t) • u.1)) ∈ K_flank := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  let Z_allCores : Set M := ⋃ z : S1DAIdx (sep := sep), range (G.C z).disc.core
  have hZcores_cl : IsClosed Z_allCores :=
    (G.lf.subset fun z => (G.C z).disc.range_core_subset).isClosed_iUnion fun z => (isCompact_range (G.C z).disc.core.continuous).isClosed
  let Z_col : Set M := ⋃ z : S1DAIdx (sep := sep), (G.C z).disc.framing '' {q : StandardHandle | G.r_col z ≤ ‖(q.1 : Euc 2)‖}
  have hZcol_cl : IsClosed Z_col :=
    (G.lf.subset fun z => image_subset_range _ _).isClosed_iUnion fun z => by
      have hfc : Continuous (G.C z).disc.framing := by
        rw [show (G.C z).disc.framing = fun q : StandardHandle => (G.C z).disc.extMap (handleToEuc4 q) from funext fun q => ((G.C z).disc.extMap_eq q).symm]
        exact (G.C z).disc.contMDiff_extMap.continuous.comp
          (euc2ProdToEuc4CLM.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))
      exact ((isClosed_le continuous_const (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))).isCompact.image hfc).isClosed
  let K_par : Set (ℝ × ℝ × BoundaryS1) := Icc (-(3 / 16 : ℝ)) (3 / 16) ×ˢ ((Icc (-(5 / 8 : ℝ)) (-(3 / 8)) ∪ Icc (3 / 8) (5 / 8)) ×ˢ univ)
  have hKpar_cpt : IsCompact K_par := isCompact_Icc.prod ((isCompact_Icc.union isCompact_Icc).prod isCompact_univ)
  let G_map : (ℝ × ℝ × BoundaryS1) × ℝ → Euc4 := fun q => S1DAFlank (sep := sep) p t_p lam q.1.1 q.1.2.1 q.2 q.1.2.2
  have hG_cont : Continuous G_map := s1da_flankMap_cont (sep := sep) p t_p lam
  let U_good : Set Euc4 := (S1.t (S1DATor p).1).torusOpenDom (S1DATor p).2 ∩ S1DAMap p ⁻¹' (W_p ∩ (Z_allCores ∪ Z_col)ᶜ)
  have hUgood_open : IsOpen U_good :=
    ((S1.t (S1DATor p).1).htor_cd (S1DATor p).2).continuousOn.isOpen_inter_preimage
      ((S1.t (S1DATor p).1).htor_open (S1DATor p).2) (hWp_open.inter (hZcores_cl.union hZcol_cl).isOpen_compl)
  have hBR := swFinalGroupA6_baseRoom_open_and_Ubase_bridge hFull h04A (Z_extra := ∅) isClosed_empty p
  have hWsub := swFinalGroupA6_wedge_subset_baseRoom hFull h04A (Z_extra := ∅) (fun _ _ => disjoint_empty _) p hlam htp
  have hSub : K_par ×ˢ ({(0 : ℝ)} : Set ℝ) ⊆ G_map ⁻¹' U_good := by
    rintro ⟨⟨s₁, s₂, u⟩, t⟩ ⟨⟨hs₁, hs₂, _⟩, ht0⟩
    rw [mem_singleton_iff] at ht0; subst ht0
    have hs₂_abs : 3 / 8 ≤ |s₂| ∧ |s₂| ≤ 5 / 8 := by
      rcases hs₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith⟩
      · rw [abs_of_pos (by linarith)]; exact ⟨h1, h2⟩
    obtain ⟨hmod, hwdg, hnotBdry, hnotCore⟩ := s1da_flank_pt_clear (sep := sep) p hlam htp (abs_le.mpr hs₁) hs₂_abs.1 hs₂_abs.2 u
    refine ⟨(S1.t (S1DATor p).1).htor_dom (S1DATor p).2 hmod, hWp_wdg hwdg, ?_⟩
    rintro (hC | hZ)
    · rcases mem_iUnion.mp hC with ⟨z, hz⟩
      by_cases hzy : z = S1DAY p
      · subst hzy; exact hnotCore hz
      · exact disjoint_left.mp (hBR.2.2.2.2.2.2.2.2.1 z hzy).1 (hWsub hwdg) hz
    · rcases mem_iUnion.mp hZ with ⟨z, q, hqlo, hqEq⟩
      by_cases hqlt : ‖(q.1 : Euc 2)‖ < 1
      · have hm_T : S1DAMap p (G_map ((s₁, s₂, u), 0)) ∈ (S1.T (S1DATor p).1).stage.toThickened.thickening := by
          rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨(S1DATor p).2, G_map ((s₁, s₂, u), 0), hmod, rfl⟩)
        exact swFinal99B_step1_nativeCollar_clear_anyStage1 hFull h04A z (S1DATor p).1 q hqlo hqlt (hqEq ▸ hm_T)
      · let q_att : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr (le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp hqlt))⟩
        have hmemB : S1DAMap p (G_map ((s₁, s₂, u), 0)) ∈ range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) z).map :=
          ⟨q_att, ((G.C z).disc.agrees_boundary q_att).symm.trans hqEq⟩
        by_cases hzy : z = S1DAY p
        · subst hzy; exact hnotBdry hmemB
        · exact disjoint_left.mp (hBR.2.2.2.2.2.2.2.2.1 z hzy).2 (hWsub hwdg) hmemB
  obtain ⟨U, V, _, hV_open, hKU, h0V, hKV⟩ := generalized_tube_lemma hKpar_cpt isCompact_singleton (hUgood_open.preimage hG_cont) hSub
  obtain ⟨δ, hδ0, hδV⟩ := isOpen_iff.mp hV_open 0 (h0V rfl)
  refine ⟨δ / 2, half_pos hδ0, fun c hc0 hcle => ?_⟩
  have hImg_sub : G_map '' (K_par ×ˢ Icc (0 : ℝ) c) ⊆ U_good := by
    rintro _ ⟨⟨q, t⟩, ⟨hq, ht0, htc⟩, rfl⟩
    have htV : t ∈ V := hδV (by rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht0]; linarith)
    have hmem : ((q, t) : (ℝ × ℝ × BoundaryS1) × ℝ) ∈ G_map ⁻¹' U_good := hKV (mk_mem_prod (hKU hq) htV)
    exact hmem
  have hKf_cpt : IsCompact (S1DAMap p '' (G_map '' (K_par ×ˢ Icc (0 : ℝ) c))) :=
    ((hKpar_cpt.prod isCompact_Icc).image hG_cont).image_of_continuousOn
      (((S1.t (S1DATor p).1).htor_cd (S1DATor p).2).continuousOn.mono (hImg_sub.trans inter_subset_left))
  refine ⟨S1DAMap p '' (G_map '' (K_par ×ˢ Icc (0 : ℝ) c)), hKf_cpt,
    by rintro _ ⟨w, hw, rfl⟩; exact (hImg_sub hw).2.1,
    fun z => disjoint_right.mpr fun _ ⟨w, hw, hwEq⟩ hC => (hImg_sub hw).2.2 (Or.inl (mem_iUnion.mpr ⟨z, hwEq ▸ hC⟩)),
    fun z q hqlo ⟨w, hw, hwEq⟩ => (hImg_sub hw).2.2 (Or.inr (mem_iUnion.mpr ⟨z, q, hqlo, hwEq.symm⟩)),
    fun s₁ s₂ t u hs₁ hs₂_lo hs₂_hi ht0 htc => ?_⟩
  have hs₂_mem : s₂ ∈ Icc (-(5 / 8 : ℝ)) (-(3 / 8)) ∪ Icc (3 / 8) (5 / 8) := by
    rcases le_or_gt 0 s₂ with hnn | hneg
    · rw [abs_of_nonneg hnn] at hs₂_lo hs₂_hi; exact Or.inr ⟨hs₂_lo, hs₂_hi⟩
    · rw [abs_of_neg hneg] at hs₂_lo hs₂_hi; exact Or.inl ⟨by linarith, by linarith⟩
  exact ⟨G_map ((s₁, s₂, u), t), ⟨((s₁, s₂, u), t), ⟨⟨abs_le.mp hs₁, hs₂_mem, mem_univ _⟩, ht0, htc⟩, rfl⟩, rfl⟩

end Step1DocksA

#print axioms Poincare4DModern.Core.swFinal99B_step1_nativeCollar_clear_anyStage1
#print axioms Poincare4DModern.Core.swFinal99B_step1_flank_tube_clear

end Poincare4DModern.Core
