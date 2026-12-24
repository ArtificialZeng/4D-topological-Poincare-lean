/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03C0_WideStraightBaseChart4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Avoid-Disc Seam-Crossing Room & Target Angle (`SwP1Wire_03C1A`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03C1A_AvoidDiscBaseAndRoom4D`)

Compact (`≤ 20 KB`) seam-crossing room for `SwP1Wire_03C`: shrinks `SwP1Wire_03B1`'s seam room
on `{u_seam} × D² ⊆ swP1Wire03C0RetHalfAvoid` so `B_cross × (1, 1 + ε_cross]` clears `Z_ext`
and is fixed identically by `Φ_str`, while exporting `a_tgt` with `|a_tgt 0| ≤ 7/16 ∧ |a_tgt 1| ≤ 7/16`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SeamCrossAvoidDisc

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}

/-- Avoid-disc seam-crossing room clearing `Z_allObs`, fixed by `Φ_str`, with `|a_tgt 0|, |a_tgt 1| ≤ 7/16`. -/
theorem swP1Wire03C1A_seamCross_avoidDisc
    {n_av : ℕ} {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar : oc.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hpar : S1.isParTorus k j)
    (Φ_str : SmoothEucDiffeo 4) (u_fix : Euc 2) {r_fix : ℝ}
    (hufix_punc : ∀ m : Fin (S1.C k).g, (S1.δ k).1 m + r_fix < ‖u_fix - (S1.C k).u m‖)
    (hΦ_out : ∀ u v : Euc 2, ¬ (u ∈ Metric.ball u_fix r_fix ∧ ‖v‖ < 7 / 4) →
      Φ_str.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v))
    (u_av : Fin n_av → Euc 2) (r_av : Fin n_av → ℝ)
    (huav_punc : ∀ (m : Fin (S1.C k).g) (a : Fin n_av), (S1.δ k).1 m + r_av a < ‖(S1.C k).u m - u_av a‖)
    {Z_ext : Set M} (hZext_cl : IsClosed Z_ext)
    (hZext_retAvoid : Disjoint (swP1Wire03C0RetHalfAvoid Φ_str S1 k u_av r_av) Z_ext) :
    let Φ_B := (S1.B.base k).F (S1.ρ k)
    let u_seam : Euc 2 := (S1.C k).u j + (S1.δ k).1 j • torusBaseE0
    let Z_allObs : Set M :=
      (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
        stage3WhitneyObstacle P Qv.Q.S.F' ∪
        (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core) ∪
        v6StepDKbB Qv ∪ Z_ext
    ∃ (b_q : Bool) (η_s r_tor ε_cross : ℝ) (a_tgt : Euc 2) (V_B_own : Set Euc4),
      let B_cross := Metric.closedBall u_seam (2 * η_s * (S1.δ k).1 j)
      let u_in := (S1.C k).u j + ((1 - η_s) * (S1.δ k).1 j) • torusBaseE0
      let u_out := (S1.C k).u j + ((1 + η_s) * (S1.δ k).1 j) • torusBaseE0
      0 < η_s ∧ η_s ≤ 1 / 2048 ∧ 0 < r_tor ∧ 0 < ε_cross ∧ ε_cross < 1 / 8 ∧
      |a_tgt 0| ≤ 7 / 16 ∧ |a_tgt 1| ≤ 7 / 16 ∧
      (1 / 16 : ℝ) < ‖rotAngle2D (a_tgt 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D (a_tgt 1) torusBaseE0 - torusBaseE0‖ ^ 2 ∧
      a_tgt = sub24Prot_chordToAngle (sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j) u_in) ∧
      IsOpen V_B_own ∧ ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_B V_B_own ∧
      (∀ w ∈ V_B_own, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_B w) ∘ Φ_B) w)) ∧
      Set.InjOn Φ_B V_B_own ∧
      Set.InjOn ((S1.t k).torusMap j) (Metric.thickening r_tor modelPuncturedTorus4D) ∧
      (‖u_out‖ < 1 / 2 ∧ (∀ m : Fin (S1.C k).g, (S1.δ k).1 m < ‖u_out - (S1.C k).u m‖) ∧
        (∀ a : Fin n_av, r_av a < ‖u_out - u_av a‖)) ∧
      (∀ u ∈ B_cross, ‖u‖ < 1 / 2 ∧ (∀ m : Fin (S1.C k).g, m ≠ j → (S1.δ k).1 m < ‖u - (S1.C k).u m‖) ∧
        ∀ v : Euc 2, Φ_str.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)) ∧
      (∀ u ∈ B_cross, ∀ v : Euc 2, ‖v‖ ≤ 1 + ε_cross → euc2ProdToEuc4 (u, v) ∈ V_B_own) ∧
      (∀ u ∈ B_cross, ∀ v : Euc 2, 1 < ‖v‖ → ‖v‖ ≤ 1 + ε_cross →
        euc2ProdToEuc4 (u, v) ∈ V_B_own ∧
        (1 - 1 / 128 : ℝ) * (S1.δ k).1 j < ‖u - (S1.C k).u j‖ ∧
        ‖u - (S1.C k).u j‖ < (1 + 1 / 128 : ℝ) * (S1.δ k).1 j ∧
        Φ_B (euc2ProdToEuc4 (u, v)) = (S1.t k).torusMap j (torusChordMap (euc2ProdToEuc4
          (sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j) u, v))) ∧
        torusChordMap (euc2ProdToEuc4 (sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j) u, v)) ∈
          Metric.thickening r_tor modelPuncturedTorus4D ∧
        Φ_B (euc2ProdToEuc4 (u, v)) ∉ Z_allObs) := by
  intro Φ_B u_seam Z_allObs
  have hδj0 : 0 < (S1.δ k).1 j := (S1.C k).size_pos (S1.δ k) j
  obtain ⟨b_q, η_s0, r_tor, ε_cross0, V_B_own, hηs0_pos, hηs0_le, hrtor0, hεc0_pos, hεc0_8,
    hVB_open, hVB_cd, hVB_bij, hVB_inj, hrtor_inj, _, hCross_VB0, hCross_safe0⟩ :=
    swP1Wire03B_seamCross_and_extRoom_openTor (sep := sep) hCar hClear H k j hpar
      isClosed_empty (Set.disjoint_empty _) (Set.disjoint_empty _)
  have huseam_half : ‖u_seam‖ < 1 / 2 := by
    have ht := norm_add_le ((S1.C k).u j) ((S1.δ k).1 j • torusBaseE0)
    rw [norm_smul, Real.norm_of_nonneg hδj0.le, norm_torusBaseE0, mul_one] at ht
    linarith [(S1.C k).size_half (S1.δ k) j]
  have huseam_j : ‖u_seam - (S1.C k).u j‖ = (S1.δ k).1 j := by
    dsimp only [u_seam]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδj0.le, norm_torusBaseE0, mul_one]
  have huseam_oth : ∀ m : Fin (S1.C k).g, m ≠ j → (S1.δ k).1 m < ‖u_seam - (S1.C k).u m‖ := fun m hmj => by
    have ht := norm_add_le ((S1.C k).u j - u_seam) (u_seam - (S1.C k).u m)
    rw [sub_add_sub_cancel, norm_sub_rev ((S1.C k).u j) u_seam] at ht
    linarith [(S1.C k).size_gap (S1.δ k) (Ne.symm hmj), huseam_j]
  have huseam_fix : r_fix < ‖u_seam - u_fix‖ := by
    have ht := norm_add_le (u_fix - u_seam) (u_seam - (S1.C k).u j)
    rw [sub_add_sub_cancel, norm_sub_rev u_fix u_seam] at ht
    linarith [hufix_punc j, huseam_j]
  have huseam_av : ∀ a : Fin n_av, r_av a < ‖u_seam - u_av a‖ := fun a => by
    have ht := norm_add_le ((S1.C k).u j - u_seam) (u_seam - u_av a)
    rw [sub_add_sub_cancel, norm_sub_rev ((S1.C k).u j) u_seam] at ht
    linarith [huav_punc j a, huseam_j]
  let U_seam_open : Set (Euc 2) :=
    {u | ‖u‖ < 1 / 2 ∧ r_fix < ‖u - u_fix‖ ∧
      (∀ m : Fin (S1.C k).g, m ≠ j → (S1.δ k).1 m < ‖u - (S1.C k).u m‖) ∧
      (∀ a : Fin n_av, r_av a < ‖u - u_av a‖)}
  have hUseam_open : IsOpen U_seam_open := by
    have hEq : U_seam_open =
        {u : Euc 2 | ‖u‖ < 1 / 2} ∩ ({u : Euc 2 | r_fix < ‖u - u_fix‖} ∩
          ((⋂ m : {m : Fin (S1.C k).g // m ≠ j}, {u : Euc 2 | (S1.δ k).1 m.1 < ‖u - (S1.C k).u m.1‖}) ∩
           (⋂ a : Fin n_av, {u : Euc 2 | r_av a < ‖u - u_av a‖}))) := by ext u; simp [U_seam_open]
    rw [hEq]
    exact (isOpen_lt continuous_norm continuous_const).inter
      ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
        ((isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
          (isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)))
  obtain ⟨r_open, hropen0, hropen_sub⟩ :=
    Metric.isOpen_iff.mp hUseam_open u_seam ⟨huseam_half, huseam_fix, huseam_oth, huseam_av⟩
  let K_seam_euc : Set Euc4 := euc2ProdToEuc4 '' ({u_seam} ×ˢ ClosedD2)
  have hKseam_cpt : IsCompact K_seam_euc :=
    (isCompact_singleton.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hKseam_sub : K_seam_euc ⊆ V_B_own ∩ Φ_B ⁻¹' Z_extᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; rw [mem_singleton_iff] at hu; subst hu
    refine ⟨hCross_VB0 u_seam (mem_closedBall_self (by positivity)) v (by linarith [mem_closedBall_zero_iff.mp hv]), fun hZ => ?_⟩
    have hfix : Φ_str.toEquiv (euc2ProdToEuc4 (u_seam, v)) = euc2ProdToEuc4 (u_seam, v) :=
      hΦ_out u_seam v fun h => by
        have hlt : ‖u_seam - u_fix‖ < r_fix := by simpa [Metric.mem_ball, dist_eq_norm] using h.1
        linarith [huseam_fix]
    have hret : Φ_B (euc2ProdToEuc4 (u_seam, v)) ∈ swP1Wire03C0RetHalfAvoid Φ_str S1 k u_av r_av := by
      refine ⟨euc2ProdToEuc4 (u_seam, v), ⟨euc2ProdToEuc4 (u_seam, v),
        ⟨(u_seam, v), ⟨⟨huseam_half, fun m => ?_, huseam_av⟩, hv⟩, rfl⟩, hfix⟩, rfl⟩
      by_cases hmj : m = j; · subst hmj; exact huseam_j.ge
      · exact (huseam_oth m hmj).le
    exact Set.disjoint_left.mp hZext_retAvoid hret hZ
  obtain ⟨r_s, hrs0, hrs_sub⟩ := hKseam_cpt.exists_thickening_subset_open
    (hVB_cd.continuousOn.isOpen_inter_preimage hVB_open hZext_cl.isOpen_compl) hKseam_sub
  let η_s : ℝ := min η_s0 (min (r_s / (8 * (S1.δ k).1 j)) (r_open / (8 * (S1.δ k).1 j)))
  let ε_cross : ℝ := min ε_cross0 (r_s / 4)
  have hηs0 : 0 < η_s := lt_min hηs0_pos (lt_min (by positivity) (by positivity))
  have hηs_le0 : η_s ≤ η_s0 := min_le_left _ _
  have hηs2048 : η_s ≤ 1 / 2048 := hηs_le0.trans hηs0_le
  have hεc0 : 0 < ε_cross := lt_min hεc0_pos (by positivity)
  have hεc_le0 : ε_cross ≤ ε_cross0 := min_le_left _ _
  let B_cross : Set (Euc 2) := Metric.closedBall u_seam (2 * η_s * (S1.δ k).1 j)
  have hBcross_sub0 : B_cross ⊆ Metric.closedBall u_seam (2 * η_s0 * (S1.δ k).1 j) :=
    Metric.closedBall_subset_closedBall (by nlinarith)
  have hBcross_open : B_cross ⊆ Metric.ball u_seam r_open := fun u hu => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hu; rw [Metric.mem_ball, dist_eq_norm]
    have h2 : η_s * (8 * (S1.δ k).1 j) ≤ r_open := (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  let u_in : Euc 2 := (S1.C k).u j + ((1 - η_s) * (S1.δ k).1 j) • torusBaseE0
  let u_out : Euc 2 := (S1.C k).u j + ((1 + η_s) * (S1.δ k).1 j) • torusBaseE0
  set q_in : Euc 2 := sub24Prot_collarQInv b_q ((S1.C k).u j) ((S1.δ k).1 j) u_in
  have hqin_n : ‖q_in‖ = 1 / 4 + η_s / 8 := by
    have huin_j : ‖u_in - (S1.C k).u j‖ = (1 - η_s) * (S1.δ k).1 j := by
      dsimp only [u_in]; rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by nlinarith [hηs2048, hδj0]), norm_torusBaseE0, mul_one]
    have hnq := sub24Prot_collarQInv_norm b_q hδj0 (by rw [huin_j]; nlinarith) (by rw [huin_j]; nlinarith)
    change ‖q_in‖ = _ at hnq; rw [hnq, huin_j]; field_simp [hδj0.ne']; ring
  let a_tgt : Euc 2 := sub24Prot_chordToAngle q_in
  have hatgt_b : |a_tgt 0| ≤ 7 / 16 ∧ |a_tgt 1| ≤ 7 / 16 ∧
      (1 / 16 : ℝ) < ‖rotAngle2D (a_tgt 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D (a_tgt 1) torusBaseE0 - torusBaseE0‖ ^ 2 := by
    have hcb := sub24Prot_04C_chordToAngle_bounds (q := q_in) (by rw [hqin_n]; linarith)
    have hcoord : ∀ idx : Fin 2, |a_tgt idx| ≤ 7 / 16 := fun idx => by
      have hqi : |q_in idx| < 1 / 4 + 1 / 1024 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q_in idx).trans_lt (by rw [hqin_n]; linarith)
      have hq_abs : |q_in idx / 2| < 7 / 32 * (3 / 4) := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have hsin_gt : |q_in idx / 2| < Real.sin (7 / 32) := by have := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 7 / 32); linarith
      have hpi := Real.pi_gt_three
      have harc : |Real.arcsin (q_in idx / 2)| < 7 / 32 := abs_lt.mpr ⟨by
        have h1 := Real.arcsin_lt_arcsin (x := Real.sin (-(7 / 32))) (y := q_in idx / 2)
          (Real.neg_one_le_sin _) (by rw [Real.sin_neg]; linarith [(abs_lt.mp hsin_gt).1]) (by linarith [(abs_lt.mp hq_abs).2])
        rwa [Real.arcsin_sin (by linarith) (by linarith)] at h1, by
        have h2 := Real.arcsin_lt_arcsin (by linarith [(abs_lt.mp hq_abs).1]) (abs_lt.mp hsin_gt).2 (Real.sin_le_one _)
        rwa [Real.arcsin_sin (by linarith) (by linarith)] at h2⟩
      have hv : a_tgt idx = 2 * Real.arcsin (q_in idx / 2) := by fin_cases idx <;> rfl
      rw [hv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    exact ⟨hcoord 0, hcoord 1, by rw [hcb.2.2.1, hqin_n]; nlinarith only [hηs0]⟩
  have huout_Bcross : u_out ∈ B_cross := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hd : ‖u_out - u_seam‖ = η_s * (S1.δ k).1 j := by
      dsimp only [u_out, u_seam]
      rw [show (S1.C k).u j + ((1 + η_s) * (S1.δ k).1 j) • torusBaseE0 -
        ((S1.C k).u j + (S1.δ k).1 j • torusBaseE0) = (η_s * (S1.δ k).1 j) • torusBaseE0 by module,
        norm_smul, Real.norm_of_nonneg (by positivity), norm_torusBaseE0, mul_one]
    rw [hd]; nlinarith [mul_pos hηs0 hδj0]
  refine ⟨b_q, η_s, r_tor, ε_cross, a_tgt, V_B_own, hηs0, hηs2048, hrtor0, hεc0, hεc_le0.trans_lt hεc0_8,
    hatgt_b.1, hatgt_b.2.1, hatgt_b.2.2, rfl, hVB_open, hVB_cd, hVB_bij, hVB_inj, hrtor_inj, ?_, ?_, ?_, ?_⟩
  · have h1 := hropen_sub (hBcross_open huout_Bcross)
    refine ⟨h1.1, fun m => ?_, h1.2.2.2⟩
    by_cases hmj : m = j
    · rw [hmj, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), norm_torusBaseE0, mul_one]; nlinarith
    · exact h1.2.2.1 m hmj
  · intro u hu; have h1 := hropen_sub (hBcross_open hu)
    refine ⟨h1.1, h1.2.2.1, fun v => hΦ_out u v fun h => ?_⟩
    have h2 : ‖u - u_fix‖ < r_fix := by simpa [Metric.mem_ball, dist_eq_norm] using h.1
    linarith [h1.2.1]
  · intro u hu v hv; exact hCross_VB0 u (hBcross_sub0 hu) v (hv.trans (by linarith))
  · intro u hu v hv1 hv2
    obtain ⟨h1, _, h3, h4, _, h6, h7, h8⟩ := hCross_safe0 u (hBcross_sub0 hu) v hv1 (hv2.trans (by linarith))
    refine ⟨h1, h3, h4, h6, h7, fun hbad => ?_⟩
    rcases hbad with ((((hS1 | hW) | hM1) | hK) | hZ)
    · exact h8 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hS1)))))
    · exact h8 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hW)))))
    · exact h8 (Or.inl (Or.inr hM1))
    · exact h8 (Or.inl (Or.inl (Or.inr hK)))
    · have hvpos : 0 < ‖v‖ := by linarith
      let v₀ : Euc 2 := ‖v‖⁻¹ • v
      have hv₀1 : ‖v₀‖ = 1 := by dsimp only [v₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
      have hvd : ‖v - v₀‖ ≤ ε_cross := by
        dsimp only [v₀]; rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by module, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hv1.le)), sub_mul, one_mul, inv_mul_cancel₀ hvpos.ne']; linarith
      have hud : ‖u - u_seam‖ ≤ r_s / 4 := by
        have h2' : η_s * (8 * (S1.δ k).1 j) ≤ r_s := (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
        have hu' : ‖u - u_seam‖ ≤ 2 * η_s * (S1.δ k).1 j := by simpa [B_cross, Metric.mem_closedBall, dist_eq_norm] using hu
        linarith
      have hth : euc2ProdToEuc4 (u, v) ∈ Metric.thickening r_s K_seam_euc := by
        refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u_seam, v₀),
          ⟨(u_seam, v₀), ⟨mem_singleton _, mem_closedBall_zero_iff.mpr hv₀1.le⟩, rfl⟩, ?_⟩
        rw [dist_eq_norm, show euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u_seam, v₀) = euc2ProdToEuc4 (u - u_seam, v - v₀) by
          ext i; fin_cases i <;> simp [euc2ProdToEuc4]]
        have hs := swP1Wire03_norm_sq_euc2Prod (u - u_seam) (v - v₀)
        have hv_rs : ‖v - v₀‖ ≤ r_s / 4 := hvd.trans (min_le_right _ _)
        nlinarith only [hs, hud, hv_rs, hrs0, norm_nonneg (u - u_seam), norm_nonneg (v - v₀),
          norm_nonneg (euc2ProdToEuc4 (u - u_seam, v - v₀))]
      exact (hrs_sub hth).2 hZ

/-- Radial projection from `1 < ‖v‖ ≤ 1 + ε` into `thickening r (euc2ProdToEuc4 '' (S ×ˢ ClosedD2))`. -/
theorem swP1Wire03C1A_mem_thickening_radial {S : Set (Euc 2)} {u v : Euc 2} {ε r : ℝ}
    (hu : u ∈ S) (hv1 : 1 < ‖v‖) (hv2 : ‖v‖ ≤ 1 + ε) (hεr : ε < r) :
    euc2ProdToEuc4 (u, v) ∈ Metric.thickening r (euc2ProdToEuc4 '' (S ×ˢ ClosedD2)) := by
  have hvpos : 0 < ‖v‖ := by linarith
  let v₀ : Euc 2 := ‖v‖⁻¹ • v
  have hv₀1 : ‖v₀‖ = 1 := by
    dsimp only [v₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
  have hvd : ‖v - v₀‖ ≤ ε := by
    dsimp only [v₀]; rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by module, norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hv1.le)), sub_mul, one_mul, inv_mul_cancel₀ hvpos.ne']
    linarith
  refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, v₀),
    ⟨(u, v₀), ⟨hu, mem_closedBall_zero_iff.mpr hv₀1.le⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm, show euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (u, v₀) = euc2ProdToEuc4 (0, v - v₀) by
    ext i; fin_cases i <;> simp [euc2ProdToEuc4]]
  have hs := swP1Wire03_norm_sq_euc2Prod 0 (v - v₀); rw [norm_zero, zero_pow two_ne_zero, zero_add] at hs
  have hlt : ‖v - v₀‖ < r := hvd.trans_lt hεr
  nlinarith only [hs, hlt, norm_nonneg (v - v₀), norm_nonneg (euc2ProdToEuc4 (0, v - v₀))]

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Precomposition regularity & ball-preservation for `Φ_B ∘ Φ_str` when `Φ_str` preserves `snd`
and equals `id` outside `ball u_fix r_fix × {‖v‖ < 7/4}`. -/
theorem swP1Wire03C1A_comp_diffeo_regular {Φ_B : Euc4 → M} {V_raw : Set Euc4}
    (hVraw_open : IsOpen V_raw)
    (hVraw_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_B V_raw)
    (hVraw_bij : ∀ w ∈ V_raw, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_B w) ∘ Φ_B) w))
    (hVraw_inj : Set.InjOn Φ_B V_raw)
    (Φ_str : SmoothEucDiffeo 4) (u_fix : Euc 2) {r_fix : ℝ}
    (hΦ_snd : ∀ z : Euc4, euc4SndCLM (Φ_str.toEquiv z) = euc4SndCLM z)
    (hΦ_out : ∀ u v : Euc 2, ¬ (u ∈ Metric.ball u_fix r_fix ∧ ‖v‖ < 7 / 4) →
      Φ_str.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)) :
    let V_base : Set Euc4 := Φ_str.toEquiv ⁻¹' V_raw
    let Φ_eff : Euc4 → M := Φ_B ∘ Φ_str.toEquiv
    IsOpen V_base ∧ ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_eff V_base ∧
    (∀ w ∈ V_base, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_eff w) ∘ Φ_eff) w)) ∧
    Set.InjOn Φ_eff V_base ∧
    (∀ {S : Set (Euc 2)} (u : Euc 2), u ∈ S → ∀ v : Euc 2,
      ∃ u' ∈ S ∪ Metric.closedBall u_fix r_fix,
        Φ_str.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u', v)) := by
  refine ⟨hVraw_open.preimage Φ_str.contDiff_toFun.continuous,
    hVraw_cd.comp Φ_str.contDiff_toFun.contMDiff.contMDiffOn (mapsTo_preimage _ _),
    fun w hw => ?_, fun w₁ hw₁ w₂ hw₂ hEq => Φ_str.toEquiv.injective (hVraw_inj hw₁ hw₂ hEq), ?_⟩
  · have h1 : DifferentiableAt ℝ (chartAt Euc4 (Φ_B (Φ_str.toEquiv w)) ∘ Φ_B) (Φ_str.toEquiv w) := by
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (Φ_B (Φ_str.toEquiv w))) (Φ_B (Φ_str.toEquiv w)) :=
        contMDiffAt_extChartAt (x := Φ_B (Φ_str.toEquiv w))
      exact (contMDiffAt_iff_contDiffAt.mp
        (hch.comp (Φ_str.toEquiv w) (hVraw_cd.contMDiffAt (hVraw_open.mem_nhds hw)))).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ Φ_str.toEquiv w := Φ_str.contDiff_toFun.contDiffAt.differentiableAt (by simp)
    have h3 : DifferentiableAt ℝ Φ_str.toEquiv.symm (Φ_str.toEquiv w) := Φ_str.contDiff_invFun.contDiffAt.differentiableAt (by simp)
    have hcomp_id : (fderiv ℝ Φ_str.toEquiv.symm (Φ_str.toEquiv w)).comp (fderiv ℝ Φ_str.toEquiv w) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp w h3 h2, show Φ_str.toEquiv.symm ∘ Φ_str.toEquiv = id by funext z; exact Φ_str.toEquiv.left_inv z, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ Φ_str.toEquiv w) := fun a b hab => by
      have ha := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T a) hcomp_id
      have hb := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T b) hcomp_id
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb; rw [← ha, hab, hb]
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (Φ_B (Φ_str.toEquiv w)) ∘ Φ_B) ∘ Φ_str.toEquiv) w)
    rw [fderiv_comp w h1 h2]; exact (hVraw_bij (Φ_str.toEquiv w) hw).comp
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  · intro S u hu v
    by_cases hub : u ∈ Metric.ball u_fix r_fix
    · let u' := euc4FstCLM (Φ_str.toEquiv (euc2ProdToEuc4 (u, v)))
      have hEq : Φ_str.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u', v) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod (Φ_str.toEquiv (euc2ProdToEuc4 (u, v)))]
        change euc2ProdToEuc4 (u', euc4SndCLM (Φ_str.toEquiv (euc2ProdToEuc4 (u, v)))) = _
        rw [hΦ_snd]; simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hu'_ball : u' ∈ Metric.ball u_fix r_fix := by
        by_contra hout; have hfix := hΦ_out u' v fun h => hout h.1
        have huu' : u = u' := by
          have := congrArg euc4FstCLM (Φ_str.toEquiv.injective (hEq.trans hfix.symm))
          simpa [euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4] using this
        exact hout (huu' ▸ hub)
      exact ⟨u', Or.inr (Metric.ball_subset_closedBall hu'_ball), hEq⟩
    · exact ⟨u, Or.inl hu, hΦ_out u v fun h => hub h.1⟩

end SeamCrossAvoidDisc

#print axioms swP1Wire03C1A_seamCross_avoidDisc
#print axioms swP1Wire03C1A_mem_thickening_radial
#print axioms swP1Wire03C1A_comp_diffeo_regular

end Poincare4DModern.Core
