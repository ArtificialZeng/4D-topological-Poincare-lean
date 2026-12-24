/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step1SigmaGraphC1_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Step 1 Slice A3c2: Compact Collar Capture (`SwFinal_99B_Step1SigmaGraphC2_4D`)
Zero-`SwFinal_99B`-dependency compactness theorem `s1sg_compact_collar_capture`:
for sufficiently thin radial shell `1 ≤ ‖snd4 w‖ ≤ 1 + s_cpt`, every point of
`range (G.C (y p)).disc.core` in `|w 0| ≤ 5/32, |w 1| ≤ 21/32` lies in the local collar lift `h_core`. -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SigmaGraphGeomC2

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

private lemma s1sg_rotAngle_add (a b : ℝ) (v : Euc 2) :
    rotAngle2D a (rotAngle2D b v) = rotAngle2D (a + b) v := by
  ext i; fin_cases i
  · simp [rotAngle2D, Real.cos_add, Real.sin_add]; ring
  · simp [rotAngle2D, Real.cos_add, Real.sin_add]; ring

private lemma s1sg_rotAngle_neg_cancel (a : ℝ) (v : Euc 2) :
    rotAngle2D (-a) (rotAngle2D a v) = v := by
  rw [s1sg_rotAngle_add, neg_add_cancel, rotAngle2D_zero]

private lemma s1sg_unit_arc_param {L : ℝ} (hL0 : 0 < L) (hLpi : L < Real.pi / 2)
    {v : Euc 2} (hvn : ‖v‖ = 1) (hv0 : Real.cos L < v 0) :
    ∃ α : ℝ, |α| < L ∧ v = rotAngle2D α torusBaseE0 := by
  have hsq : (v 0) ^ 2 + (v 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq v; rw [Fin.sum_univ_two, hvn, one_pow] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hv0_pos : 0 < v 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hLpi⟩).trans hv0
  have hv1_bd : |v 1| ≤ 1 := by
    have : (v 1) ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg (v 0)]
    rw [← sq_abs] at this; nlinarith [abs_nonneg (v 1)]
  let α : ℝ := Real.arcsin (v 1)
  have hsin : Real.sin α = v 1 := Real.sin_arcsin (abs_le.mp hv1_bd).1 (abs_le.mp hv1_bd).2
  have hcos_nn : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
  have hcos : Real.cos α = v 0 := by
    have h1 : (Real.cos α) ^ 2 = (v 0) ^ 2 := by rw [← hsin] at hsq; linarith [Real.cos_sq_add_sin_sq α]
    nlinarith [hv0_pos, hcos_nn]
  have hα_lt : |α| < L := by
    have hα_pi : |α| ≤ Real.pi / 2 := abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    by_contra hge; push Not at hge
    have h1 := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨hL0.le, hLpi.le.trans (by linarith [Real.pi_pos])⟩)
      (Set.mem_Icc.mpr ⟨abs_nonneg α, hα_pi.trans (by linarith [Real.pi_pos])⟩)
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [← Real.cos_abs α, ← heq] at hcos; linarith
    · have := h1 hlt; rw [Real.cos_abs, hcos] at this; linarith
  refine ⟨α, hα_lt, ?_⟩
  ext i; fin_cases i
  · simp [rotAngle2D, torusBaseE0, hcos]
  · simp [rotAngle2D, torusBaseE0, hsin]

/-- Compact collar capture: for thin radial shell `1 ≤ ‖snd4 w‖ ≤ 1 + s_cpt`, any hit of
`(G.C (y p)).disc.core` in `|w 0| ≤ 5/32, |w 1| ≤ 21/32` lies in `h_core` on `|s₁| ≤ 11/64, 1 - δ_col ≤ r ≤ 1`. -/
theorem s1sg_compact_collar_capture
    {Sel : Extra05EPunctureSelection G}
    (t_p lam : S2BPuncIdx Sel → ℝ) (hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4)
    (htp : ∀ p, if ((Sel.partner p.1 p.2).1).2.1.isLeft then
        -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 4)
      else -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4))
    (c_tot : S2BPuncIdx Sel → ℝ) (Φ₀ : S2BPuncIdx Sel → Euc4 → M)
    (hΦ_cd : ∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ₀ p) swFinalGroupA4Usub)
    (hΦ_inj : ∀ p, Set.InjOn (Φ₀ p) swFinalGroupA4Usub)
    (hΦ_mod : ∀ p, ∀ z ∈ swFinalGroupA4Usub,
      Φ₀ p z ∈ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D ↔
        ‖euc4SndCLM z‖ ≤ 1)
    (hΦ_eval : ∀ p (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
      (swFinalGroupA4IsB Sel p = false → Φ₀ p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u))) ∧
      (swFinalGroupA4IsB Sel p = true → Φ₀ p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0) (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
          ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u))))
    (p : S2BPuncIdx Sel) {δ_r δ_col : ℝ} (hδcol0 : 0 < δ_col) (hδcol_lt : δ_col < δ_r) (hδr_le : δ_r ≤ 1 / 4)
    {h_core : Euc 2 → Euc4}
    (hh_eq : ∀ s₁ r : ℝ, |s₁| ≤ 23 / 128 → |r - 1| < δ_r →
      h_core (WithLp.toLp 2 ![s₁, r]) ∈ swFinalGroupA4Usub ∧
      Φ₀ p (h_core (WithLp.toLp 2 ![s₁, r])) =
        (G.C (Sel.partner p.1 p.2).1).disc.extMap
          (euc2ProdToEuc4 (r • rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0), 0))) :
    ∃ s_cpt : ℝ, 0 < s_cpt ∧ s_cpt ≤ 1 / 2 ∧
      ∀ w : Euc4, |w 0| ≤ 5 / 32 → |w 1| ≤ 21 / 32 →
        1 ≤ ‖euc4SndCLM w‖ → ‖euc4SndCLM w‖ ≤ 1 + s_cpt →
        Φ₀ p w ∈ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core →
        ∃ s₁ r : ℝ, |s₁| ≤ 11 / 64 ∧ 1 - δ_col ≤ r ∧ r ≤ 1 ∧ w = h_core (WithLp.toLp 2 ![s₁, r]) := by
  classical
  let y := (Sel.partner p.1 p.2).1
  let L : ℝ := lam p * (11 / 64)
  have hL0 : 0 < L := mul_pos (hlam p).1 (by norm_num)
  have hLpi : L < Real.pi / 2 := by
    have hpi := Real.pi_gt_three; dsimp only [L]; nlinarith [(hlam p).2]
  have hrot_cont : Continuous (fun u : ClosedD2 => (rotAngle2D (-t_p p) u.1) 0) :=
    (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val)).sub
      (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val))
  let K_out : Set ClosedD2 :=
    {u : ClosedD2 | ‖u.1‖ ≤ 1 - δ_col ∨ (rotAngle2D (-t_p p) u.1) 0 ≤ ‖u.1‖ * Real.cos L}
  have hKout_cl : IsClosed K_out :=
    (isClosed_le continuous_subtype_val.norm continuous_const).union
      (isClosed_le hrot_cont (continuous_subtype_val.norm.mul continuous_const))
  have hKout_cpt : IsCompact K_out :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      (isClosed_induced_iff.mp hKout_cl |> fun ⟨_, _, _⟩ => isClosed_closedBall) subset_rfl |> fun _ =>
    (isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1) |> fun _ => hKout_cl.isCompact)
  have hImg_cl : IsClosed ((G.C y).disc.core '' K_out) :=
    (hKout_cpt.image (G.C y).disc.core.continuous).isClosed
  let K_bd : Set Euc4 := {w : Euc4 | |w 0| ≤ 5 / 32 ∧ |w 1| ≤ 21 / 32 ∧ ‖euc4SndCLM w‖ = 1}
  have hKbd_sub : K_bd ⊆ swFinalGroupA4Usub := fun w hw =>
    ⟨hw.1.trans_lt (by norm_num), hw.2.1.trans_lt (by norm_num), by rw [hw.2.2]; norm_num⟩
  have hKbd_cpt : IsCompact K_bd := by
    have hcl : IsClosed K_bd :=
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
        ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
          (isClosed_eq euc4SndCLM.continuous.norm continuous_const))
    have hsub : K_bd ⊆ Metric.closedBall (0 : Euc4) 2 := fun w hw => by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 + ‖euc4SndCLM w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, s1sg_snd_norm_sq]
        simp [Real.norm_eq_abs, sq_abs]; ring
      have h0s : (w 0) ^ 2 ≤ (5 / 32 : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw.1 2
      have h1s : (w 1) ^ 2 ≤ (21 / 32 : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw.2.1 2
      rw [hw.2.2] at hsq; nlinarith [norm_nonneg w]
    exact (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hcl hsub
  have hDisj : K_bd ⊆ swFinalGroupA4Usub ∩ Φ₀ p ⁻¹' ((G.C y).disc.core '' K_out)ᶜ := by
    intro w hw; refine ⟨hKbd_sub hw, ?_⟩
    rintro ⟨u, huK, huEq⟩
    have hun1 : ‖u.1‖ = 1 := by
      have hle : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
      by_contra hne
      have hopen : u.1 ∈ OpenD2 := by rw [OpenD2, Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_ne hle hne
      have hmemT : Φ₀ p w ∈ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D :=
        (hΦ_mod p w (hKbd_sub hw)).mpr hw.2.2.le
      apply G.open_disj y u hopen; left; left
      refine Set.mem_iUnion.mpr ⟨(swFinalGroupA4Tor Sel p).1, ?_⟩
      rw [S1.stage1_thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨(swFinalGroupA4Tor Sel p).2, huEq ▸ hmemT⟩)
    let qa : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hun1⟩
    have hcore_bdy : (G.C y).disc.core u = (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) y).map qa := by
      exact (G.C y).disc.agrees_boundary qa
    rw [hcore_bdy] at huEq
    have hw_eq : w = euc2ProdToEuc4 (WithLp.toLp 2 ![w 0, w 1], (1 : ℝ) • euc4SndCLM w) := by
      rw [one_smul]; ext k; fin_cases k <;> rfl
    have hEqB := swFinalGroupA4_s2bParBdry_eq_torusBasis (oc := oc) (sep := sep) y qa
    have hu_eq : u.1 = rotAngle2D (lam p * w 0) (rotAngle2D (t_p p) torusBaseE0) := by
      have hanti_dist : (1 / 16 : ℝ) ≤ ‖torusAntiE0 - torusBaseE0‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusAntiE0, torusBaseE0, Real.norm_eq_abs, sq_abs]; norm_num
      cases hB : swFinalGroupA4IsB Sel p
      · have hL_ev := (hΦ_eval p (w 0) (w 1) 1 (euc4SndCLM w) (by norm_num) hw.2.2).1 hB
        rw [← hw_eq, ← huEq, hEqB.1 hB] at hL_ev
        have hm1 : torusBasisAMap qa ∈ modelPuncturedTorus4D := by
          refine ⟨((⟨u.1, mem_sphere_zero_iff_norm.mpr hun1⟩, ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩),
            ⟨torusBaseE0, mem_closedBall_zero_iff.mpr norm_torusBaseE0.le⟩), ⟨?_, Set.mem_univ _⟩, by unfold torusBasisAMap; simp [qa, rotAngle2D_zero]⟩
          change (1 / 16 : ℝ) ≤ _; nlinarith [sq_nonneg ‖u.1 - torusBaseE0‖]
        have hm2 : torusThickMap (rotAngle2D (lam p * w 0) (rotAngle2D (t_p p) torusBaseE0)) (rotAngle2D (w 1) torusAntiE0)
            ((1 + c_tot p * (1 - 1)) • euc4SndCLM w) ∈ modelPuncturedTorus4D := by
          let φA : BoundaryS1 := ⟨rotAngle2D (w 1) torusAntiE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
          refine ⟨((⟨rotAngle2D (lam p * w 0) (rotAngle2D (t_p p) torusBaseE0), mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0])⟩, φA),
            ⟨euc4SndCLM w, mem_closedBall_zero_iff.mpr hw.2.2.le⟩), ⟨?_, Set.mem_univ _⟩, by simp [φA]⟩
          have hcosA : (1 / 2 : ℝ) < Real.cos (w 1) := by
            have h1 := Real.one_sub_sq_div_two_le_cos (x := w 1)
            have h2 : (w 1) ^ 2 ≤ (21 / 32 : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw.2.1 2
            linarith
          have h0 : ((φA : Euc 2) - torusBaseE0) 0 = -Real.cos (w 1) - 1 := by simp [φA, rotAngle2D, torusAntiE0, torusBaseE0]
          have hsq := EuclideanSpace.norm_sq_eq ((φA : Euc 2) - torusBaseE0)
          rw [Fin.sum_univ_two, h0] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
          change (1 / 16 : ℝ) ≤ _; nlinarith [sq_nonneg (((φA : Euc 2) - torusBaseE0) 1), sq_nonneg ‖rotAngle2D (lam p * w 0) (rotAngle2D (t_p p) torusBaseE0) - torusBaseE0‖]
        have hmod := (S1.t (swFinalGroupA4Tor Sel p).1).htor_inj (swFinalGroupA4Tor Sel p).2 hm1 hm2 hL_ev
        unfold torusBasisAMap at hmod; simp only [qa, sub_self, mul_zero, add_zero, one_smul] at hmod
        have hinv1 := torusThickInv_leftInverse (θ := u.1) (φ := rotAngle2D ((1 / 8 : ℝ) * (0 : Euc 2) 0) torusAntiE0)
          (v := rotAngle2D ((1 / 8 : ℝ) * (0 : Euc 2) 1) torusBaseE0) hun1
          (by rw [norm_rotAngle2D, norm_torusAntiE0]) (le_of_eq (by rw [norm_rotAngle2D, norm_torusBaseE0]))
        have hinv2 := torusThickInv_leftInverse (θ := rotAngle2D (lam p * w 0) (rotAngle2D (t_p p) torusBaseE0))
          (φ := rotAngle2D (w 1) torusAntiE0) (v := euc4SndCLM w)
          (by rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0])
          (by rw [norm_rotAngle2D, norm_torusAntiE0]) hw.2.2.le
        have hθ := congrArg torusThickInvTheta hmod
        rw [hinv1.1, hinv2.1] at hθ; exact hθ
      · have hL_ev := (hΦ_eval p (w 0) (w 1) 1 (euc4SndCLM w) (by norm_num) hw.2.2).2 hB
        rw [← hw_eq, ← huEq, hEqB.2 hB] at hL_ev
        have hm1 : torusBasisBMap qa ∈ modelPuncturedTorus4D := by
          refine ⟨((⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩, ⟨u.1, mem_sphere_zero_iff_norm.mpr hun1⟩),
            ⟨torusAntiE0, mem_closedBall_zero_iff.mpr norm_torusAntiE0.le⟩), ⟨?_, Set.mem_univ _⟩, by unfold torusBasisBMap; simp [qa, rotAngle2D_zero]⟩
          change (1 / 16 : ℝ) ≤ _; nlinarith [sq_nonneg ‖u.1 - torusBaseE0‖]
        have htn : ‖tgReflX2D false (euc4SndCLM w)‖ = 1 := by
          have hsq : ‖tgReflX2D false (euc4SndCLM w)‖ ^ 2 = ‖euc4SndCLM w‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
            simp [tgReflX2D, Real.norm_eq_abs, sq_abs]
          rw [hw.2.2] at hsq; nlinarith [norm_nonneg (tgReflX2D false (euc4SndCLM w))]
        have hm2 : torusThickMap (rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0)
            (rotAngle2D (lam p * w 0) (rotAngle2D (t_p p) torusBaseE0))
            ((1 + c_tot p * (1 - 1)) • tgReflX2D false (euc4SndCLM w)) ∈ modelPuncturedTorus4D := by
          let φB : BoundaryS1 := ⟨rotAngle2D (lam p * w 0) (rotAngle2D (t_p p) torusBaseE0),
            mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0])⟩
          refine ⟨((⟨rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩, φB),
            ⟨tgReflX2D false (euc4SndCLM w), mem_closedBall_zero_iff.mpr htn.le⟩), ⟨?_, Set.mem_univ _⟩, by simp [φB]⟩
          have htpB : -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4) := by
            have h := htp p; have hL : ((Sel.partner p.1 p.2).1).2.1.isLeft = false := by
              cases hbr : ((Sel.partner p.1 p.2).1).2.1 <;> simp [swFinalGroupA4IsB, hbr] at hB ⊢
            simpa [hL] using h
          have hang : -(5 / 4 : ℝ) ≤ t_p p + lam p * w 0 ∧ t_p p + lam p * w 0 ≤ -(3 / 4) := by
            have hab := abs_le.mp hw.1; constructor <;> nlinarith [(hlam p).1]
          have hφ_eq : φB.1 = rotAngle2D (t_p p + lam p * w 0) torusBaseE0 := by
            dsimp only [φB]; rw [s1sg_rotAngle_add, add_comm]
          have hsin_le : Real.sin (t_p p + lam p * w 0) ≤ -(1 / 2 : ℝ) := by
            have hpos : (3 / 4 : ℝ) ≤ -(t_p p + lam p * w 0) ∧ -(t_p p + lam p * w 0) ≤ 5 / 4 := ⟨by linarith, by linarith⟩
            have hpi : (5 / 4 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
            have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ 3 / 4) (by linarith) hpos.1
            have h34 : (1 / 2 : ℝ) ≤ Real.sin (3 / 4) := by
              rw [← Real.sin_pi_div_six]
              exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_lt_four])
            have hneg : Real.sin (t_p p + lam p * w 0) = -Real.sin (-(t_p p + lam p * w 0)) := by rw [← Real.sin_neg, neg_neg]
            linarith
          have h1 : ((φB : Euc 2) - torusBaseE0) 1 = Real.sin (t_p p + lam p * w 0) := by
            rw [hφ_eq]; simp [rotAngle2D, torusBaseE0]
          have hsq := EuclideanSpace.norm_sq_eq ((φB : Euc 2) - torusBaseE0)
          rw [Fin.sum_univ_two, h1] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
          change (1 / 16 : ℝ) ≤ _; nlinarith [sq_nonneg (((φB : Euc 2) - torusBaseE0) 0), sq_nonneg ‖rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0 - torusBaseE0‖]
        have hmod := (S1.t (swFinalGroupA4Tor Sel p).1).htor_inj (swFinalGroupA4Tor Sel p).2 hm1 hm2 hL_ev
        unfold torusBasisBMap at hmod; simp only [qa, sub_self, mul_zero, add_zero, one_smul] at hmod
        have hinv1 := torusThickInv_leftInverse (θ := rotAngle2D ((1 / 8 : ℝ) * (0 : Euc 2) 0) torusAntiE0)
          (φ := u.1) (v := rotAngle2D ((1 / 8 : ℝ) * (0 : Euc 2) 1) torusAntiE0)
          (by rw [norm_rotAngle2D, norm_torusAntiE0]) hun1 (le_of_eq (by rw [norm_rotAngle2D, norm_torusAntiE0]))
        have hinv2 := torusThickInv_leftInverse (θ := rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0)
          (φ := rotAngle2D (lam p * w 0) (rotAngle2D (t_p p) torusBaseE0)) (v := tgReflX2D false (euc4SndCLM w))
          (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0]) htn.le
        have hφ := congrArg torusThickInvPhi hmod
        rw [hinv1.2.1, hinv2.2.1] at hφ; exact hφ
    rcases huK with hle | hcos
    · linarith [hun1, hδcol0]
    · rw [hun1, one_mul, hu_eq, s1sg_rotAngle_add, s1sg_rotAngle_add,
        show -t_p p + lam p * w 0 + t_p p = lam p * w 0 by ring] at hcos
      have h0 : (rotAngle2D (lam p * w 0) torusBaseE0) 0 = Real.cos (lam p * w 0) := by simp [rotAngle2D, torusBaseE0]
      rw [h0] at hcos
      have hlt : |lam p * w 0| < L := by
        rw [abs_mul, abs_of_pos (hlam p).1]; dsimp only [L]; nlinarith [(hlam p).1, hw.1]
      have hstrict := Real.strictAntiOn_cos (Set.mem_Icc.mpr ⟨abs_nonneg _, hlt.le.trans (hLpi.le.trans (by linarith [Real.pi_pos]))⟩)
        (Set.mem_Icc.mpr ⟨hL0.le, hLpi.le.trans (by linarith [Real.pi_pos])⟩) hlt
      rw [Real.cos_abs] at hstrict; linarith
  have hU_open : IsOpen swFinalGroupA4Usub :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hOpen_pre : IsOpen (swFinalGroupA4Usub ∩ Φ₀ p ⁻¹' ((G.C y).disc.core '' K_out)ᶜ) :=
    (hΦ_cd p).continuousOn.isOpen_inter_preimage hU_open hImg_cl.isOpen_compl
  obtain ⟨s_raw, hsraw0, hsraw_sub⟩ := hKbd_cpt.exists_thickening_subset_open hOpen_pre hDisj
  refine ⟨min (1 / 2) (s_raw / 2), lt_min (by norm_num) (half_pos hsraw0), min_le_left _ _, ?_⟩
  intro w hw0 hw1 hge1 hle_s hmem
  have hmem_th : w ∈ Metric.thickening s_raw K_bd := by
    rw [Metric.mem_thickening_iff]
    let n := ‖euc4SndCLM w‖
    have hn0 : 0 < n := by linarith
    let w_bd : Euc4 := euc2ProdToEuc4 (euc4FstCLM w, n⁻¹ • euc4SndCLM w)
    have hwbd_mem : w_bd ∈ K_bd := ⟨hw0, hw1, by
      have h1 : euc4SndCLM w_bd = n⁻¹ • euc4SndCLM w := by ext i; fin_cases i <;> rfl
      rw [h1, norm_smul, norm_inv, Real.norm_of_nonneg hn0.le, inv_mul_cancel₀ hn0.ne']⟩
    refine ⟨w_bd, hwbd_mem, ?_⟩
    rw [dist_eq_norm]
    have hdiff : w - w_bd = euc2ProdToEuc4 (0, ((n - 1) / n) • euc4SndCLM w) := by
      ext i; fin_cases i
      · simp [w_bd, euc2ProdToEuc4, euc4FstCLM, euc4ToEuc2Prod]
      · simp [w_bd, euc2ProdToEuc4, euc4FstCLM, euc4ToEuc2Prod]
      · simp only [PiLp.sub_apply, w_bd, euc2ProdToEuc4, euc4SndCLM, euc4ToEuc2Prod, PiLp.smul_apply, smul_eq_mul]
        change w 2 - n⁻¹ * w 2 = (n - 1) / n * w 2; field_simp [hn0.ne']
      · simp only [PiLp.sub_apply, w_bd, euc2ProdToEuc4, euc4SndCLM, euc4ToEuc2Prod, PiLp.smul_apply, smul_eq_mul]
        change w 3 - n⁻¹ * w 3 = (n - 1) / n * w 3; field_simp [hn0.ne']
    have hnd : ‖w - w_bd‖ = n - 1 := by
      have hsq : ‖w - w_bd‖ ^ 2 = (n - 1) ^ 2 := by
        rw [hdiff, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        have hsn := s1sg_snd_norm_sq w
        simp only [euc2ProdToEuc4, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
        change 0 ^ 2 + 0 ^ 2 + ((n - 1) / n * w 2) ^ 2 + ((n - 1) / n * w 3) ^ 2 = (n - 1) ^ 2
        have hEq : ((n - 1) / n * w 2) ^ 2 + ((n - 1) / n * w 3) ^ 2 = ((n - 1) / n) ^ 2 * ((w 2) ^ 2 + (w 3) ^ 2) := by ring
        rw [zero_pow (by decide), zero_add, zero_add, hEq, ← hsn]
        change ((n - 1) / n) ^ 2 * n ^ 2 = (n - 1) ^ 2; field_simp [hn0.ne']
      nlinarith [norm_nonneg (w - w_bd), hge1]
    rw [hnd]; have : min (1 / 2) (s_raw / 2) ≤ s_raw / 2 := min_le_right _ _; linarith
  have hnotK := (hsraw_sub hmem_th).2
  have hwU : w ∈ swFinalGroupA4Usub := (hsraw_sub hmem_th).1
  rcases hmem with ⟨u, huEq⟩
  have huNot : u ∉ K_out := fun huK => hnotK ⟨u, huK, huEq⟩
  have hgt : 1 - δ_col < ‖u.1‖ ∧ ‖u.1‖ * Real.cos L < (rotAngle2D (-t_p p) u.1) 0 := by
    by_contra h; push Not at h; exact huNot (by by_cases h1 : ‖u.1‖ ≤ 1 - δ_col; exact Or.inl h1; exact Or.inr (h (lt_of_not_ge h1)))
  have hur0 : 0 < ‖u.1‖ := by linarith [hδcol_lt, hδr_le]
  let v : Euc 2 := ‖u.1‖⁻¹ • rotAngle2D (-t_p p) u.1
  have hvn : ‖v‖ = 1 := by
    dsimp only [v]; rw [norm_smul, norm_inv, Real.norm_of_nonneg hur0.le, norm_rotAngle2D, inv_mul_cancel₀ hur0.ne']
  have hv0 : Real.cos L < v 0 := by
    change Real.cos L < ‖u.1‖⁻¹ * (rotAngle2D (-t_p p) u.1) 0
    rw [← div_eq_inv_mul, lt_div_iff₀ hur0]; linarith [hgt.2]
  obtain ⟨α, hαL, hv_eq⟩ := s1sg_unit_arc_param hL0 hLpi hvn hv0
  let s₁ : ℝ := α / lam p
  have hs₁_lt : |s₁| < 11 / 64 := by
    dsimp only [s₁]; rw [abs_div, abs_of_pos (hlam p).1, div_lt_iff₀ (hlam p).1]; dsimp only [L] at hαL; linarith
  have hu_param : u.1 = ‖u.1‖ • rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0) := by
    have h1 : rotAngle2D (-t_p p) u.1 = ‖u.1‖ • v := by dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ hur0.ne', one_smul]
    have h2 := congrArg (rotAngle2D (t_p p)) h1
    rw [s1sg_rotAngle_add, add_neg_cancel, rotAngle2D_zero] at h2
    have hlin : rotAngle2D (t_p p) (‖u.1‖ • v) = ‖u.1‖ • rotAngle2D (t_p p) v := by
      ext i; fin_cases i <;> simp [rotAngle2D] <;> ring
    rw [hlin, hv_eq, s1sg_rotAngle_add, add_comm, ← s1sg_rotAngle_add] at h2
    rw [h2]; congr 2; dsimp only [s₁]; field_simp [(hlam p).1.ne']
  have hur_le1 : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
  have hh := hh_eq s₁ ‖u.1‖ (hs₁_lt.le.trans (by norm_num)) (abs_lt.mpr ⟨by linarith [hgt.1, hδcol_lt], by linarith [hδcol0, hδcol_lt]⟩)
  have hEqΦ : Φ₀ p w = Φ₀ p (h_core (WithLp.toLp 2 ![s₁, ‖u.1‖])) := by
    rw [← huEq, hh.2, ← hu_param]; exact ((G.C y).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
  exact ⟨s₁, ‖u.1‖, hs₁_lt.le, hgt.1.le, hur_le1, hΦ_inj p hwU hh.1 hEqΦ⟩

end SigmaGraphGeomC2

#print axioms Poincare4DModern.Core.s1sg_compact_collar_capture

end Poincare4DModern.Core
