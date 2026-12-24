/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C7_BackArcClear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0B5F1_Stage1BundleAndCollarHelper4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Group A0C7C1A: Back-Swap Strip/End Domains & Flank Overlap Helpers
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C7C1A_StripAux4D`)

Compact auxiliary definitions (`swA0C7CStripDomEuc`, `swA0C7CEndDomClosed`, `swA0C7CEndDomBFixed`,
`swA0C7CStripMap`) and geometric helpers (`swA0C7C_rotBase_inj`, `swA0C7C_samePartner_of_tor_isB`,
`swA0C7C_stripDom_isCompact`, `swA0C7C_endDom_isCompact`, `swA0C7C_stripPt_far_and_v`,
`swA0C7C_psiBack_flank_eq_phiSub`) for `GroupA0C7C1B / GroupA0C7C1 / GroupA0C7C`.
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

section GroupA0C7C1A

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

/-- Closed Euclidean domain `{|w 0| ≤ 3/16, 3/8 ≤ |w 1| ≤ 5/8, 1 ≤ ‖snd4 w‖ ≤ 17/16}` of `K_strip_bar`. -/
def swA0C7CStripDomEuc : Set Euc4 :=
  {w : Euc4 | |w 0| ≤ 3 / 16 ∧ 3 / 8 ≤ |w 1| ∧ |w 1| ≤ 5 / 8 ∧
    1 ≤ ‖euc4SndCLM w‖ ∧ ‖euc4SndCLM w‖ ≤ 17 / 16}

/-- Closed end-flank domain `{|w 0| ≤ 1/16, 15/32 ≤ |w 1| ≤ 21/32, 1 ≤ ‖snd4 w‖ ≤ 5/4}` inside `Usub`. -/
def swA0C7CEndDomClosed : Set Euc4 :=
  {w : Euc4 | |w 0| ≤ 1 / 16 ∧ 15 / 32 ≤ |w 1| ∧ |w 1| ≤ 21 / 32 ∧
    1 ≤ ‖euc4SndCLM w‖ ∧ ‖euc4SndCLM w‖ ≤ 5 / 4}

/-- Fixed B-partner end-flank domain `{|w 0| ≤ 1/16, 15/32 ≤ |w 1| ≤ 21/32, 1 + δ₀/4 ≤ ‖snd4 w‖², ‖snd4 w‖ ≤ 5/4}`. -/
def swA0C7CEndDomBFixed (δ₀ : ℝ) : Set Euc4 :=
  {w : Euc4 | |w 0| ≤ 1 / 16 ∧ 15 / 32 ≤ |w 1| ∧ |w 1| ≤ 21 / 32 ∧
    1 + δ₀ / 4 ≤ ‖euc4SndCLM w‖ ^ 2 ∧ ‖euc4SndCLM w‖ ≤ 5 / 4}

/-- Strip evaluator on `swA0C7CStripDomEuc` (matches `Φ_sub q` on `swFinalGroupA4Usub`). -/
def swA0C7CStripMap (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G) (t_p lam c_tot : S2BPuncIdx Sel → ℝ)
    (q : S2BPuncIdx Sel) (w : Euc4) : M :=
  swA0B5F1StripPt S1 Sel t_p lam c_tot q (w 0) (w 1) ‖euc4SndCLM w‖ (‖euc4SndCLM w‖⁻¹ • euc4SndCLM w)

lemma swA0C7C_rotBase_inj {a b : ℝ} (ha : |a| < Real.pi) (hb : |b| < Real.pi)
    (h : rotAngle2D a torusBaseE0 = rotAngle2D b torusBaseE0) : a = b := by
  have hdiff : rotAngle2D (a - b) torusBaseE0 = torusBaseE0 := by
    have h1 := congrArg (rotAngle2D (-b)) h
    rw [swA0C7_rotAngle2D_add, swA0C7_rotAngle2D_add, add_neg_cancel, rotAngle2D_zero] at h1
    simpa [sub_eq_add_neg] using h1
  have hcos : Real.cos (a - b) = 1 := by
    have h0 := congrArg (fun v : Euc 2 => v 0) hdiff; simp [rotAngle2D, torusBaseE0] at h0; exact h0
  have hab : |a - b| < 2 * Real.pi := by
    have := abs_lt.mp ha; have := abs_lt.mp hb; rw [abs_lt]; constructor <;> linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpos : 0 < b - a := sub_pos.mpr hlt
    have hlt2 : b - a < 2 * Real.pi := by linarith [(abs_lt.mp hab).1]
    have hcos' : Real.cos (b - a) = 1 := by rw [← Real.cos_neg]; simpa [neg_sub] using hcos
    by_cases hpi : b - a ≤ Real.pi
    · linarith [Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hpi⟩ hpos, Real.cos_zero]
    · push Not at hpi
      have h2 : Real.cos (2 * Real.pi - (b - a)) = 1 := by rw [Real.cos_two_pi_sub, hcos']
      linarith [Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by linarith, by linarith⟩ (by linarith : 0 < 2 * Real.pi - (b - a)), Real.cos_zero]
  · have hpos : 0 < a - b := sub_pos.mpr hgt
    have hlt2 : a - b < 2 * Real.pi := by linarith [(abs_lt.mp hab).2]
    by_cases hpi : a - b ≤ Real.pi
    · linarith [Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hpi⟩ hpos, Real.cos_zero]
    · push Not at hpi
      have h2 : Real.cos (2 * Real.pi - (a - b)) = 1 := by rw [Real.cos_two_pi_sub, hcos]
      linarith [Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨by linarith, by linarith⟩ (by linarith : 0 < 2 * Real.pi - (a - b)), Real.cos_zero]

lemma swA0C7C_samePartner_of_tor_isB {Sel : Extra05EPunctureSelection G}
    {p q : S2BPuncIdx Sel} (htor : swFinalGroupA4Tor Sel p = swFinalGroupA4Tor Sel q)
    (hB : swFinalGroupA4IsB Sel p = swFinalGroupA4IsB Sel q) :
    (Sel.partner p.1 p.2).1 = (Sel.partner q.1 q.2).1 := by
  suffices ∀ yp yq : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      (⟨(s2bParBranchTorusIdx yp).1, (s2bParBranchTorusIdx yp).2.1⟩ : Σ k, Fin (S1.C k).g) =
        ⟨(s2bParBranchTorusIdx yq).1, (s2bParBranchTorusIdx yq).2.1⟩ →
      yp.2.1.isRight = yq.2.1.isRight → yp = yq from this _ _ htor hB
  rintro ⟨kp, ⟨sp, hpp⟩⟩ ⟨kq, ⟨sq, hpq'⟩⟩ hT hR
  have hk : kp = kq := by simpa [s2bParBranchTorusIdx] using congrArg Sigma.fst hT
  subst hk
  have hj : (Sum.elim id id sp).val = (Sum.elim id id sq).val := by
    have := congrArg (fun z : Σ k, Fin (S1.C k).g => z.2.val) hT
    simpa [s2bParBranchTorusIdx] using this
  have hs : sp = sq := by cases sp <;> cases sq <;> simp at hR hj <;> exact congrArg _ (Fin.ext hj)
  subst hs; rfl

lemma swA0C7C_stripDom_isCompact : IsCompact swA0C7CStripDomEuc := by
  have hcl : IsClosed swA0C7CStripDomEuc :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs).inter
        ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
          ((isClosed_le continuous_const euc4SndCLM.continuous.norm).inter
            (isClosed_le euc4SndCLM.continuous.norm continuous_const))))
  refine (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset hcl fun w hw => ?_
  rw [mem_closedBall_zero_iff]
  have hsq : ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 + ‖euc4SndCLM w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
  have h0 : (w 0) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 0), hw.1]
  have h1 : (w 1) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 1), hw.2.2.1]
  nlinarith [norm_nonneg w, norm_nonneg (euc4SndCLM w), hw.2.2.2.2]

lemma swA0C7C_endDom_isCompact : IsCompact swA0C7CEndDomClosed := by
  have hcl : IsClosed swA0C7CEndDomClosed :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs).inter
        ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
          ((isClosed_le continuous_const euc4SndCLM.continuous.norm).inter
            (isClosed_le euc4SndCLM.continuous.norm continuous_const))))
  refine (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset hcl fun w hw => ?_
  rw [mem_closedBall_zero_iff]
  have hsq : ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 + ‖euc4SndCLM w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
  have h0 : (w 0) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 0), hw.1]
  have h1 : (w 1) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 1), hw.2.2.1]
  nlinarith [norm_nonneg w, norm_nonneg (euc4SndCLM w), hw.2.2.2.2]

lemma swA0C7C_stripPt_far_and_v {Sel : Extra05EPunctureSelection G} {t_p lam c_tot : S2BPuncIdx Sel → ℝ}
    (hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4) (hct : ∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16)
    (htp : ∀ p, if swFinalGroupA4IsB Sel p then -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4)
      else -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(11 / 16))
    (q : S2BPuncIdx Sel) {w : Euc4} (hw0 : |w 0| ≤ 3 / 16) (hw1 : |w 1| ≤ 21 / 32)
    (hr1 : 1 ≤ ‖euc4SndCLM w‖) (hr2 : ‖euc4SndCLM w‖ ≤ 5 / 4) :
    let u := ‖euc4SndCLM w‖⁻¹ • euc4SndCLM w
    let v : Euc 2 := if swFinalGroupA4IsB Sel q then (1 + c_tot q * (‖euc4SndCLM w‖ - 1)) • tgReflX2D false u
      else (1 + c_tot q * (‖euc4SndCLM w‖ - 1)) • u
    let θ : BoundaryS1 := if swFinalGroupA4IsB Sel q then
        ⟨rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
      else ⟨rotAngle2D (lam q * w 0) (rotAngle2D (t_p q) torusBaseE0), mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0])⟩
    let φ : BoundaryS1 := if swFinalGroupA4IsB Sel q then
        ⟨rotAngle2D (lam q * w 0) (rotAngle2D (t_p q) torusBaseE0), mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0])⟩
      else ⟨rotAngle2D (w 1) torusAntiE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
    ‖v‖ ≤ 1 + c_tot q ∧ ‖v‖ < 5 / 4 ∧
    (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 ∧
    torusThickMap θ.1 φ.1 v ∈ swarmParTorusOpenDom ∧
    swA0C7CStripMap S1 Sel t_p lam c_tot q w = (S1.t (swFinalGroupA4Tor Sel q).1).torusMap (swFinalGroupA4Tor Sel q).2 (torusThickMap θ.1 φ.1 v) := by
  intro u v θ φ
  have hr0 : 0 < ‖euc4SndCLM w‖ := by linarith
  have hu1 : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), inv_mul_cancel₀ hr0.ne']
  have hnv : ‖v‖ = 1 + c_tot q * (‖euc4SndCLM w‖ - 1) := by
    dsimp only [v]; split_ifs <;> rw [norm_smul, Real.norm_of_nonneg (by nlinarith [(hct q).1])]
    · rw [tgReflX2D_norm, hu1, mul_one]
    · rw [hu1, mul_one]
  have hv_ct : ‖v‖ ≤ 1 + c_tot q := by rw [hnv]; nlinarith [(hct q).1]
  have hv54 : ‖v‖ < 5 / 4 := by linarith [(hct q).2]
  have hopen : torusThickMap θ.1 φ.1 v ∈ swarmParTorusOpenDom := by
    have h0 : |v 0| < 5 / 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans_lt hv54
    have h1 : |v 1| < 5 / 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans_lt hv54
    obtain ⟨_, _, h3, hm⟩ := torusThickInv_leftInverse_open (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
      (h0.trans (by norm_num)) (h1.trans (by norm_num))
    exact ⟨hm, by change |(torusThickInvV _) 0| < _ ∧ _; rw [h3]; exact ⟨h0, h1⟩⟩
  have hfar : (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 := by
    cases hB : swFinalGroupA4IsB Sel q
    · have hcos : (1 / 2 : ℝ) < Real.cos (w 1) := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := w 1)
        have hsq : (w 1) ^ 2 ≤ (21 / 32 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 1)]
        linarith
      have h0 : ((φ : Euc 2) - torusBaseE0) 0 = -Real.cos (w 1) - 1 := by simp [φ, hB, rotAngle2D, torusAntiE0, torusBaseE0]
      have hsq := EuclideanSpace.norm_sq_eq ((φ : Euc 2) - torusBaseE0)
      rw [Fin.sum_univ_two, h0] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
      nlinarith [sq_nonneg (((φ : Euc 2) - torusBaseE0) 1), sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖]
    · have htpB := htp q; rw [hB] at htpB; simp only [↓reduceIte] at htpB
      have hls : |lam q * w 0| ≤ lam q / 4 := by rw [abs_mul, abs_of_pos (hlam q).1]; nlinarith [(hlam q).1]
      have hsin : (1 / 2 : ℝ) ≤ Real.sin (-(t_p q + lam q * w 0)) := by
        rw [← Real.sin_pi_div_six]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
          (by linarith [(abs_le.mp hls).1, htpB.1, Real.pi_gt_three])
          (by linarith [(abs_le.mp hls).2, htpB.2, Real.pi_lt_four])
      have hφ_eq : (φ : Euc 2) = rotAngle2D (t_p q + lam q * w 0) torusBaseE0 := by
        simp only [φ, hB, ↓reduceIte]; exact swA0C7_rotAngle2D_add _ _ _
      have h1 : ((φ : Euc 2) - torusBaseE0) 1 = -Real.sin (-(t_p q + lam q * w 0)) := by
        rw [hφ_eq, Real.sin_neg]; simp [rotAngle2D, torusBaseE0]
      have hsq := EuclideanSpace.norm_sq_eq ((φ : Euc 2) - torusBaseE0)
      rw [Fin.sum_univ_two, h1] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
      nlinarith [sq_nonneg (((φ : Euc 2) - torusBaseE0) 0), sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖]
  refine ⟨hv_ct, hv54, hfar, hopen, ?_⟩
  unfold swA0C7CStripMap swA0B5F1StripPt; cases hB : swFinalGroupA4IsB Sel q <;> simp [θ, φ, v, u, hB]

lemma swA0C7C_psiBack_flank_eq_phiSub
    {Sel : Extra05EPunctureSelection G}
    {t_p lam c_tot : S2BPuncIdx Sel → ℝ} {Φ_sub : S2BPuncIdx Sel → Euc4 → M}
    (hEval : ∀ p (s₁ s₂ r_v : ℝ) (u_d : Euc 2), 3 / 4 ≤ r_v → ‖u_d‖ = 1 →
      (swFinalGroupA4IsB Sel p = false → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_d)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u_d))) ∧
      (swFinalGroupA4IsB Sel p = true → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_d)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0) (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
          ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u_d))))
    (p : S2BPuncIdx Sel) {z : Euc4}
    (hz0 : |z 0| ≤ 1 / 16)
    (hz1_lo : swA0C7BackL (swFinalGroupA4IsB Sel p) - 5 / 32 ≤ |z 1|)
    (hz1_hi : |z 1| ≤ swA0C7BackL (swFinalGroupA4IsB Sel p) + 1 / 32)
    (hr_lo : 1 < ‖euc4SndCLM z‖) (hr_hi : ‖euc4SndCLM z‖ < 145 / 128) :
    let L_p := swA0C7BackL (swFinalGroupA4IsB Sel p)
    let w : Euc4 := if z 1 ≤ 0 then WithLp.toLp 2 ![z 0, 1 / 2 + (z 1 + L_p), z 2, z 3]
      else WithLp.toLp 2 ![z 0, -(1 / 2) + (z 1 - L_p), z 2, z 3]
    w ∈ swFinalGroupA4Usub ∧
    swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) z = Φ_sub p w ∧
    |w 0| ≤ 1 / 16 ∧ 15 / 32 ≤ |w 1| ∧ |w 1| ≤ 21 / 32 ∧
    ‖euc4SndCLM w‖ = ‖euc4SndCLM z‖ ∧
    (|z 1| < L_p - 1 / 8 → 5 / 8 < |w 1|) := by
  intro L_p w
  have hsnd : euc4SndCLM w = euc4SndCLM z := by dsimp only [w]; split_ifs <;> (ext i; fin_cases i <;> rfl)
  have hnr : ‖euc4SndCLM w‖ = ‖euc4SndCLM z‖ := by rw [hsnd]
  have hw0 : |w 0| ≤ 1 / 16 := by dsimp only [w]; split_ifs <;> simpa using hz0
  have hw1 : 15 / 32 ≤ |w 1| ∧ |w 1| ≤ 21 / 32 ∧ (|z 1| < L_p - 1 / 8 → 5 / 8 < |w 1|) := by
    by_cases hle : z 1 ≤ 0
    · rw [abs_of_nonpos hle] at hz1_lo hz1_hi
      have hpos : 0 ≤ 1 / 2 + (z 1 + L_p) := by linarith
      dsimp only [w]; rw [if_pos hle]
      simp only [WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero, abs_of_nonneg hpos]
      refine ⟨by linarith, by linarith, fun hlt => ?_⟩
      rw [abs_of_nonpos hle] at hlt; linarith
    · push Not at hle; rw [abs_of_pos hle] at hz1_lo hz1_hi
      have hneg : -(1 / 2) + (z 1 - L_p) ≤ 0 := by linarith
      dsimp only [w]; rw [if_neg (not_le.mpr hle)]
      simp only [WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero, abs_of_nonpos hneg]
      refine ⟨by linarith, by linarith, fun hlt => ?_⟩
      rw [abs_of_pos hle] at hlt; linarith
  have hwU : w ∈ swFinalGroupA4Usub := ⟨by linarith, by linarith [hw1.2.1], by linarith⟩
  refine ⟨hwU, ?_, hw0, hw1.1, hw1.2.1, hnr, hw1.2.2⟩
  set wv : Euc 2 := euc4SndCLM z
  have hr0 : 0 < ‖wv‖ := by linarith
  let u : Euc 2 := ‖wv‖⁻¹ • wv
  have hu1 : ‖u‖ = 1 := by dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), inv_mul_cancel₀ hr0.ne']
  have hrec (x : ℝ) : (WithLp.toLp 2 ![z 0, x, z 2, z 3] : Euc4) = euc2ProdToEuc4 (WithLp.toLp 2 ![z 0, x], ‖wv‖ • u) := by
    have hwu : ‖wv‖ • u = wv := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
    rw [hwu]; ext i; fin_cases i <;> rfl
  have hv_smul : ((1 + c_tot p * (‖wv‖ - 1)) / ‖wv‖) • wv = (1 + c_tot p * (‖wv‖ - 1)) • u := by
    dsimp only [u]; rw [div_eq_mul_inv, mul_smul]
  have hv_smulB : ((1 + c_tot p * (‖wv‖ - 1)) / ‖wv‖) • tgReflX2D false wv =
      (1 + c_tot p * (‖wv‖ - 1)) • tgReflX2D false u := by
    rw [← map_smul, hv_smul, map_smul]
  by_cases hle : z 1 ≤ 0
  · dsimp only [w]; rw [if_pos hle, hrec]
    have hEv := hEval p (z 0) (1 / 2 + (z 1 + L_p)) ‖wv‖ u (by linarith) hu1
    cases hB : swFinalGroupA4IsB Sel p
    · rw [hEv.1 hB]; unfold swA0C7PsiBack
      simp only [hB, Bool.false_eq_true, ↓reduceIte, hv_smul]
      congr 2; dsimp only [L_p, swA0C7BackL]; rw [hB]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show Real.pi + z 1 = 1 / 2 + (z 1 + (Real.pi - 1 / 2)) by ring]
    · rw [hEv.2 hB]; unfold swA0C7PsiBack
      simp only [hB, ↓reduceIte, hv_smulB]
      congr 2; dsimp only [L_p, swA0C7BackL]; rw [hB]; simp only [↓reduceIte]
      rw [show -(19 / 16 : ℝ) + (25 / 6) * z 1 = swV3BGlue06ThetaAng (1 / 2 + (z 1 + (6 / 25) * (Real.pi - 25 / 12))) - Real.pi by
        unfold swV3BGlue06ThetaAng; ring]
      ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, torusAntiE0, Real.cos_sub_pi, Real.sin_sub_pi]
  · dsimp only [w]; rw [if_neg hle, hrec]
    have hEv := hEval p (z 0) (-(1 / 2) + (z 1 - L_p)) ‖wv‖ u (by linarith) hu1
    cases hB : swFinalGroupA4IsB Sel p
    · rw [hEv.1 hB]; unfold swA0C7PsiBack
      simp only [hB, Bool.false_eq_true, ↓reduceIte, hv_smul]
      congr 2; dsimp only [L_p, swA0C7BackL]; rw [hB]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show Real.pi + z 1 = (-(1 / 2) + (z 1 - (Real.pi - 1 / 2))) + 2 * Real.pi by ring]
      ext i; fin_cases i <;> simp [rotAngle2D, torusAntiE0, Real.cos_add_two_pi, Real.sin_add_two_pi]
    · rw [hEv.2 hB]; unfold swA0C7PsiBack
      simp only [hB, ↓reduceIte, hv_smulB]
      congr 2; dsimp only [L_p, swA0C7BackL]; rw [hB]; simp only [↓reduceIte]
      rw [show -(19 / 16 : ℝ) + (25 / 6) * z 1 = swV3BGlue06ThetaAng (-(1 / 2) + (z 1 - (6 / 25) * (Real.pi - 25 / 12))) + Real.pi by
        unfold swV3BGlue06ThetaAng; ring]
      ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, torusAntiE0, Real.cos_add_pi, Real.sin_add_pi]

end GroupA0C7C1A

#print axioms Poincare4DModern.Core.swA0C7C_stripPt_far_and_v
#print axioms Poincare4DModern.Core.swA0C7C_psiBack_flank_eq_phiSub

end Poincare4DModern.Core
