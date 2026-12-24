/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C7B1_BackArcRooms4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Group A0C7B2: Back-Arc Exterior Shell Disjointness from Own `Φ_sub` Middle Band
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C7B2_BackArcDisjSub4D`)

Zero `SwFinal_99B*` dependency module proving that on `swA0C7BackShellDom` (with `δ ≤ 1/64`),
any point of `swA0C7PsiBack` lying outside the Stage-1 torus misses
`Φ_sub p '' {w ∈ swFinalGroupA4Usub | |w 1| ≤ 5 / 8}`.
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

section GroupA0C7B2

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

lemma swA0C7_backArc_pw_and_lf {Sel : Extra05EPunctureSelection G} {t_p lam c_tot : S2BPuncIdx Sel → ℝ}
    (hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4) (hct : ∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16)
    (htp : ∀ p, if swFinalGroupA4IsB Sel p then -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4)
      else -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 2))
    (hsep : ∀ p q : S2BPuncIdx Sel, p ≠ q →
      (Sel.partner p.1 p.2).1 = (Sel.partner q.1 q.2).1 → lam p / 4 + lam q / 4 < |t_p p - t_p q|) :
    Pairwise (Disjoint on swA0C7BackArc S1 Sel t_p lam c_tot) ∧
      LocallyFinite (swA0C7BackArc S1 Sel t_p lam c_tot) := by
  have hArc_sub_tor := swA0C7_backArc_sub_torus (S1 := S1) (Sel := Sel) hlam hct htp
  constructor
  · intro p q hpq; change Disjoint (swA0C7BackArc S1 Sel t_p lam c_tot p) (swA0C7BackArc S1 Sel t_p lam c_tot q)
    by_cases htor : swFinalGroupA4Tor Sel p = swFinalGroupA4Tor Sel q
    · rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
      have hEq' : (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2
          (sub24Prot_torAngleChart (swA0C7BackCoord (swFinalGroupA4IsB Sel p) (t_p p) (lam p) (c_tot p) z₁)) =
          (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2
          (sub24Prot_torAngleChart (swA0C7BackCoord (swFinalGroupA4IsB Sel q) (t_p q) (lam q) (c_tot q) z₂)) := by
        rw [← swA0C7_psiBack_eq_torAngleChart, ← hEq]
        have h1 := swA0C7_psiBack_eq_torAngleChart Sel q (t_p q) (lam q) (c_tot q) z₂
        rw [htor]; exact h1
      obtain ⟨hdom₁, hnv₁, _, _, hfar₁, _⟩ := swA0C7_backCoord_mem_and_far _ (hlam p) (hct p) (htp p) (swA0C7_backArcDom_sub_Uback _ hz₁)
      obtain ⟨hdom₂, hnv₂, _, _, hfar₂, _⟩ := swA0C7_backCoord_mem_and_far _ (hlam q) (hct q) (htp q) (swA0C7_backArcDom_sub_Uback _ hz₂)
      rw [hz₁.2.2, sub_self, mul_zero, add_zero] at hnv₁; rw [hz₂.2.2, sub_self, mul_zero, add_zero] at hnv₂
      let w₁ := swA0C7BackCoord (swFinalGroupA4IsB Sel p) (t_p p) (lam p) (c_tot p) z₁
      let w₂ := swA0C7BackCoord (swFinalGroupA4IsB Sel q) (t_p q) (lam q) (c_tot q) z₂
      let θ₁ : BoundaryS1 := ⟨rotAngle2D ((euc4ToEuc2Prod w₁).1 0) torusBaseE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      let φ₁ : BoundaryS1 := ⟨rotAngle2D ((euc4ToEuc2Prod w₁).1 1) torusBaseE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      let θ₂ : BoundaryS1 := ⟨rotAngle2D ((euc4ToEuc2Prod w₂).1 0) torusBaseE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      let φ₂ : BoundaryS1 := ⟨rotAngle2D ((euc4ToEuc2Prod w₂).1 1) torusBaseE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      have hm₁ : sub24Prot_torAngleChart w₁ ∈ modelPuncturedTorus4D :=
        ⟨((θ₁, φ₁), ⟨(euc4ToEuc2Prod w₁).2, mem_closedBall_zero_iff.mpr hnv₁.le⟩),
          ⟨by change (1 / 16 : ℝ) ≤ _; linarith [show (1 / 16 : ℝ) ≤ (7 / 16 : ℝ) ^ 2 by norm_num], Set.mem_univ _⟩, rfl⟩
      have hm₂ : sub24Prot_torAngleChart w₂ ∈ modelPuncturedTorus4D :=
        ⟨((θ₂, φ₂), ⟨(euc4ToEuc2Prod w₂).2, mem_closedBall_zero_iff.mpr hnv₂.le⟩),
          ⟨by change (1 / 16 : ℝ) ≤ _; linarith [show (1 / 16 : ℝ) ≤ (7 / 16 : ℝ) ^ 2 by norm_num], Set.mem_univ _⟩, rfl⟩
      have hw_eq := sub24Prot_04B1_torAngleChart_regular.2.2.2 hdom₁ hdom₂
        ((S1.t (swFinalGroupA4Tor Sel p).1).htor_inj (swFinalGroupA4Tor Sel p).2 hm₁ hm₂ hEq')
      have ha0 : (euc4ToEuc2Prod (swA0C7BackCoord (swFinalGroupA4IsB Sel p) (t_p p) (lam p) (c_tot p) z₁)).1 0 =
          (euc4ToEuc2Prod (swA0C7BackCoord (swFinalGroupA4IsB Sel q) (t_p q) (lam q) (c_tot q) z₂)).1 0 :=
        congrArg (fun w : Euc4 => (euc4ToEuc2Prod w).1 0) hw_eq
      have ha1 : (euc4ToEuc2Prod (swA0C7BackCoord (swFinalGroupA4IsB Sel p) (t_p p) (lam p) (c_tot p) z₁)).1 1 =
          (euc4ToEuc2Prod (swA0C7BackCoord (swFinalGroupA4IsB Sel q) (t_p q) (lam q) (c_tot q) z₂)).1 1 :=
        congrArg (fun w : Euc4 => (euc4ToEuc2Prod w).1 1) hw_eq
      have hSameY (hB : swFinalGroupA4IsB Sel p = swFinalGroupA4IsB Sel q) :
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
      cases hBp : swFinalGroupA4IsB Sel p <;> cases hBq : swFinalGroupA4IsB Sel q
      · simp only [swA0C7BackCoord, hBp, hBq, Bool.false_eq_true, ↓reduceIte, euc4ToEuc2Prod_euc2ProdToEuc4,
          Matrix.cons_val_zero] at ha0
        have hsep' := hsep p q hpq (hSameY (by rw [hBp, hBq]))
        have h1 : |lam p * z₁ 0| ≤ lam p / 16 := by rw [abs_mul, abs_of_pos (hlam p).1]; nlinarith [(hlam p).1, hz₁.1]
        have h2 : |lam q * z₂ 0| ≤ lam q / 16 := by rw [abs_mul, abs_of_pos (hlam q).1]; nlinarith [(hlam q).1, hz₂.1]
        have hd : |t_p p - t_p q| ≤ lam p / 16 + lam q / 16 := by
          rw [show t_p p - t_p q = lam q * z₂ 0 - lam p * z₁ 0 by linarith]
          exact (abs_sub _ _).trans (by linarith)
        linarith [(hlam p).1, (hlam q).1]
      · simp only [swA0C7BackCoord, hBp, hBq, Bool.false_eq_true, ↓reduceIte, euc4ToEuc2Prod_euc2ProdToEuc4,
          Matrix.cons_val_zero] at ha0
        have htpA := htp p; rw [hBp] at htpA; simp only [Bool.false_eq_true, ↓reduceIte] at htpA
        have h1 : |lam p * z₁ 0| ≤ lam p / 16 := by rw [abs_mul, abs_of_pos (hlam p).1]; nlinarith [(hlam p).1, hz₁.1]
        have hz2 := abs_le.mp (by simpa [swA0C7BackL, hBq] using hz₂.2.1)
        linarith [(abs_le.mp h1).1, htpA.1, (hlam p).1, Real.pi_lt_d2]
      · simp only [swA0C7BackCoord, hBp, hBq, Bool.false_eq_true, ↓reduceIte, euc4ToEuc2Prod_euc2ProdToEuc4,
          Matrix.cons_val_zero] at ha0
        have htpA := htp q; rw [hBq] at htpA; simp only [Bool.false_eq_true, ↓reduceIte] at htpA
        have h2 : |lam q * z₂ 0| ≤ lam q / 16 := by rw [abs_mul, abs_of_pos (hlam q).1]; nlinarith [(hlam q).1, hz₂.1]
        have hz1 := abs_le.mp (by simpa [swA0C7BackL, hBp] using hz₁.2.1)
        linarith [(abs_le.mp h2).1, htpA.1, (hlam q).1, Real.pi_lt_d2]
      · simp only [swA0C7BackCoord, hBp, hBq, ↓reduceIte, euc4ToEuc2Prod_euc2ProdToEuc4,
          Matrix.cons_val_one, Matrix.cons_val_zero] at ha1
        have hsep' := hsep p q hpq (hSameY (by rw [hBp, hBq]))
        have h1 : |lam p * z₁ 0| ≤ lam p / 16 := by rw [abs_mul, abs_of_pos (hlam p).1]; nlinarith [(hlam p).1, hz₁.1]
        have h2 : |lam q * z₂ 0| ≤ lam q / 16 := by rw [abs_mul, abs_of_pos (hlam q).1]; nlinarith [(hlam q).1, hz₂.1]
        have hd : |t_p p - t_p q| ≤ lam p / 16 + lam q / 16 := by
          rw [show t_p p - t_p q = lam q * z₂ 0 - lam p * z₁ 0 by linarith]
          exact (abs_sub _ _).trans (by linarith)
        linarith [(hlam p).1, (hlam q).1]
    · rcases htp' : swFinalGroupA4Tor Sel p with ⟨kp, jp⟩
      rcases htq' : swFinalGroupA4Tor Sel q with ⟨kq, jq⟩
      have hp_sub := hArc_sub_tor p; rw [htp'] at hp_sub
      have hq_sub := hArc_sub_tor q; rw [htq'] at hq_sub
      by_cases hk : kp = kq
      · subst hk
        have hj : jp ≠ jq := fun h => htor (by rw [htp', htq', h])
        exact ((S1.t kp).htor_pw hj).mono hp_sub hq_sub
      · exact (S1.torus_pw_cross hk).mono
          (hp_sub.trans (Set.subset_iUnion (fun j => (S1.t kp).torusMap j '' modelPuncturedTorus4D) jp))
          (hq_sub.trans (Set.subset_iUnion (fun j => (S1.t kq).torusMap j '' modelPuncturedTorus4D) jq))
  · intro m; obtain ⟨V, hV, hFinK⟩ := s2b_stage1_thickening_lf S1 m
    refine ⟨V, hV, (hFinK.biUnion fun k _ => Set.finite_iUnion fun j =>
      swFinalGroupA4_isFinite_all_perTorus Sel ⟨k, j⟩).subset fun p ⟨y, hyA, hyV⟩ => ?_⟩
    refine Set.mem_iUnion₂.mpr ⟨(swFinalGroupA4Tor Sel p).1, ⟨y, ?_, hyV⟩, Set.mem_iUnion.mpr ⟨(swFinalGroupA4Tor Sel p).2, rfl⟩⟩
    dsimp only; rw [S1.stage1_thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨(swFinalGroupA4Tor Sel p).2, hArc_sub_tor p hyA⟩)

lemma swA0C7_psiBack_disj_phiSub_band
    {Sel : Extra05EPunctureSelection G}
    {t_p lam c_tot : S2BPuncIdx Sel → ℝ} {Φ_sub : S2BPuncIdx Sel → Euc4 → M}
    (hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4)
    (hct : ∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16)
    (htp : ∀ p, if swFinalGroupA4IsB Sel p then -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4)
      else -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 2))
    (hMod : ∀ p, ∀ z ∈ swFinalGroupA4Usub,
      Φ_sub p z ∈ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D ↔
        ‖euc4SndCLM z‖ ≤ 1)
    (hEval : ∀ p (s₁ s₂ r_v : ℝ) (u_d : Euc 2), 3 / 4 ≤ r_v → ‖u_d‖ = 1 →
      (swFinalGroupA4IsB Sel p = false → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_d)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u_d))) ∧
      (swFinalGroupA4IsB Sel p = true → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_d)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
          (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0) (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
          ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u_d))))
    (hParEq : ∀ p (l : Qv.Q.S.κ) (sgn : Bool) (α ρ : ℝ) (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) (hA hB),
      S1.kind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 = .parallelTorus l sgn α ρ hα hρ0 hρ hA hB →
      ∀ (θ φ : BoundaryS1) (v : Euc 2),
        (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2 →
        ‖v‖ ≤ 1 + c_tot p →
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap θ.1 φ.1 v) =
          (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusThickMap θ.1 φ.1 v)))
    (p : S2BPuncIdx Sel) {δ : ℝ} (hδ64 : δ ≤ 1 / 64) {z : Euc4}
    (hz : z ∈ swA0C7BackShellDom (swFinalGroupA4IsB Sel p) δ)
    (hnotTor : swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) z ∉
      (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D) :
    swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) z ∉
      Φ_sub p '' {w ∈ swFinalGroupA4Usub | |w 1| ≤ 5 / 8} := by
  rintro ⟨w, ⟨hwU, hw1_58⟩, hEq⟩
  have hw_gt1 : 1 < ‖euc4SndCLM w‖ := by
    by_contra hle; push Not at hle; exact hnotTor (hEq ▸ (hMod p w hwU).mpr hle)
  have hrw0 : 0 < ‖euc4SndCLM w‖ := by linarith
  let uw : Euc 2 := ‖euc4SndCLM w‖⁻¹ • euc4SndCLM w
  have huw1 : ‖uw‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrw0.le), inv_mul_cancel₀ hrw0.ne']
  have hrec_w : euc2ProdToEuc4 (WithLp.toLp 2 ![w 0, w 1], ‖euc4SndCLM w‖ • uw) = w := by
    have h1 : ‖euc4SndCLM w‖ • uw = euc4SndCLM w := by dsimp only [uw]; rw [smul_smul, mul_inv_cancel₀ hrw0.ne', one_smul]
    rw [h1]; ext i; fin_cases i <;> rfl
  have hEv := hEval p (w 0) (w 1) ‖euc4SndCLM w‖ uw (by linarith) huw1
  rw [hrec_w] at hEv
  have hpar : S1.isParTorus (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 :=
    (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).2.2
  cases hk : S1.kind (swFinalGroupA4Tor Sel p).1 (swFinalGroupA4Tor Sel p).2 with
  | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
  | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
    have hz_U : z ∈ swA0C7Uback (swA0C7BackL (swFinalGroupA4IsB Sel p)) :=
      ⟨by linarith [hz.1], by linarith [hz.2.1], by nlinarith [hz.2.2.1, norm_nonneg (euc4SndCLM z)],
       by nlinarith [hz.2.2.2, hδ64, norm_nonneg (euc4SndCLM z)]⟩
    obtain ⟨_, _, hnvz54, hnvz_ct, hfarz, _⟩ := swA0C7_backCoord_mem_and_far _ (hlam p) (hct p) (htp p) hz_U
    set wz := swA0C7BackCoord (swFinalGroupA4IsB Sel p) (t_p p) (lam p) (c_tot p) z
    let θz : BoundaryS1 := ⟨rotAngle2D ((euc4ToEuc2Prod wz).1 0) torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    let φz : BoundaryS1 := ⟨rotAngle2D ((euc4ToEuc2Prod wz).1 1) torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    have hPsi_par : swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) z =
        (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusThickMap θz.1 φz.1 (euc4ToEuc2Prod wz).2)) := by
      rw [swA0C7_psiBack_eq_torAngleChart]
      exact hParEq p l sgn α ρ hα hρ0 hρ hA hB hk θz φz (euc4ToEuc2Prod wz).2 hfarz hnvz_ct
    have hOpen_of (θ φ : BoundaryS1) (v : Euc 2) (hv54 : ‖v‖ < 5 / 4) : torusThickMap θ.1 φ.1 v ∈ swarmParTorusOpenDom := by
      have h0 : |v 0| < 5 / 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv54
      have h1 : |v 1| < 5 / 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv54
      obtain ⟨_, _, h3, hm⟩ := torusThickInv_leftInverse_open (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
        (h0.trans (by norm_num)) (h1.trans (by norm_num))
      exact ⟨hm, by change |(torusThickInvV _) 0| < _ ∧ _; rw [h3]; exact ⟨h0, h1⟩⟩
    have hmz := hOpen_of θz φz (euc4ToEuc2Prod wz).2 hnvz54
    have hvz0 : |(euc4ToEuc2Prod wz).2 0| < 5 / 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod wz).2 (0 : Fin 2)).trans_lt hnvz54
    have hvz1 : |(euc4ToEuc2Prod wz).2 1| < 5 / 4 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod wz).2 (1 : Fin 2)).trans_lt hnvz54
    cases hB_fl : swFinalGroupA4IsB Sel p
    · let θw : BoundaryS1 := ⟨rotAngle2D (lam p * w 0) (rotAngle2D (t_p p) torusBaseE0),
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0])⟩
      let φw : BoundaryS1 := ⟨rotAngle2D (w 1) torusAntiE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
      have hfarw : (7 / 16 : ℝ) ^ 2 < ‖(θw : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φw : Euc 2) - torusBaseE0‖ ^ 2 := by
        have hcos : (1 / 2 : ℝ) < Real.cos (w 1) := by
          have h1 := Real.one_sub_sq_div_two_le_cos (x := w 1)
          have hsq : (w 1) ^ 2 ≤ (5 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (w 1)]
          linarith
        have h0 : ((φw : Euc 2) - torusBaseE0) 0 = -Real.cos (w 1) - 1 := by simp [φw, rotAngle2D, torusAntiE0, torusBaseE0]
        have hsq := EuclideanSpace.norm_sq_eq ((φw : Euc 2) - torusBaseE0)
        rw [Fin.sum_univ_two, h0] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
        nlinarith [sq_nonneg (((φw : Euc 2) - torusBaseE0) 1), sq_nonneg ‖(θw : Euc 2) - torusBaseE0‖]
      set vw : Euc 2 := (1 + c_tot p * (‖euc4SndCLM w‖ - 1)) • uw
      have hvw_le : ‖vw‖ ≤ 1 + c_tot p := by
        dsimp only [vw]; rw [norm_smul, Real.norm_of_nonneg (by nlinarith [(hct p).1]), huw1, mul_one]; nlinarith [(hct p).1, hwU.2.2]
      have hvw54 : ‖vw‖ < 5 / 4 := by linarith [(hct p).2]
      have hPhi_par : Φ_sub p w = (Qv.Q.cornerChart l).chart.scaledEmbed
          (swarmParTorusMap sgn α ρ (torusThickMap θw.1 φw.1 vw)) := by
        rw [hEv.1 hB_fl]; exact hParEq p l sgn α ρ hα hρ0 hρ hA hB hk θw φw vw hfarw hvw_le
      have hmw := hOpen_of θw φw vw hvw54
      have hpar_eq := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
        (ball_subset_closedBall (swA0C7_swarmParTorusMap_mem_ball4_openDom sgn hα hρ0 hρ hmw))
        (ball_subset_closedBall (swA0C7_swarmParTorusMap_mem_ball4_openDom sgn hα hρ0 hρ hmz))
        (hPhi_par.symm.trans (hEq.trans hPsi_par))
      have hinj := swA0C7_swarmParTorusMap_inj_thick sgn hα hρ0 hρ
        (mem_sphere_zero_iff_norm.mp θw.2) (mem_sphere_zero_iff_norm.mp φw.2)
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vw 0).trans_lt hvw54)
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vw 1).trans_lt hvw54)
        (mem_sphere_zero_iff_norm.mp θz.2) (mem_sphere_zero_iff_norm.mp φz.2) hvz0 hvz1 hpar_eq
      have hφEq : rotAngle2D (w 1) torusAntiE0 = rotAngle2D (z 1) torusBaseE0 := by
        simpa [φw, φz, wz, swA0C7BackCoord, hB_fl] using hinj.2.1
      have hpi_eq : rotAngle2D (z 1) torusBaseE0 = rotAngle2D (z 1 + Real.pi) torusAntiE0 := by
        ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, torusAntiE0, Real.cos_add_pi, Real.sin_add_pi]
      rw [hpi_eq] at hφEq
      have hdiff : rotAngle2D (z 1 - w 1 + Real.pi) torusAntiE0 = torusAntiE0 := by
        have h1 := congrArg (rotAngle2D (-(w 1))) hφEq
        rw [swA0C7_rotAngle2D_add, swA0C7_rotAngle2D_add, add_neg_cancel, rotAngle2D_zero] at h1
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h1.symm
      have hcos : Real.cos (z 1 - w 1) = -1 := by
        have h0 := congrArg (fun v : Euc 2 => v 0) hdiff
        simp [rotAngle2D, torusAntiE0, Real.cos_add_pi] at h0; linarith
      have hz1 := abs_le.mp (by simpa [swA0C7BackL, hB_fl] using hz.2.1)
      have hzw : |z 1 - w 1| < Real.pi := by
        have := abs_le.mp hw1_58; rw [abs_lt]; constructor <;> linarith
      have hlt := Real.strictAntiOn_cos ⟨abs_nonneg _, hzw.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hzw
      rw [Real.cos_abs, Real.cos_pi] at hlt; linarith
    · let θw : BoundaryS1 := ⟨rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusAntiE0])⟩
      let φw : BoundaryS1 := ⟨rotAngle2D (lam p * w 0) (rotAngle2D (t_p p) torusBaseE0),
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_rotAngle2D, norm_torusBaseE0])⟩
      have hfarw : (7 / 16 : ℝ) ^ 2 < ‖(θw : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φw : Euc 2) - torusBaseE0‖ ^ 2 := by
        have htpB := htp p; rw [hB_fl] at htpB; simp only [↓reduceIte] at htpB
        have hls : |lam p * w 0| ≤ lam p / 4 := by rw [abs_mul, abs_of_pos (hlam p).1]; nlinarith [(hlam p).1, hwU.1]
        have hsin : (1 / 2 : ℝ) ≤ Real.sin (-(t_p p + lam p * w 0)) := by
          rw [← Real.sin_pi_div_six]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
            (by linarith [(abs_le.mp hls).1, htpB.1, Real.pi_gt_three])
            (by linarith [(abs_le.mp hls).2, htpB.2, Real.pi_lt_four])
        have hφ_eq : (φw : Euc 2) = rotAngle2D (t_p p + lam p * w 0) torusBaseE0 := swA0C7_rotAngle2D_add _ _ _
        have h1 : ((φw : Euc 2) - torusBaseE0) 1 = -Real.sin (-(t_p p + lam p * w 0)) := by
          rw [hφ_eq, Real.sin_neg]; simp [rotAngle2D, torusBaseE0]
        have hsq := EuclideanSpace.norm_sq_eq ((φw : Euc 2) - torusBaseE0)
        rw [Fin.sum_univ_two, h1] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
        nlinarith [sq_nonneg (((φw : Euc 2) - torusBaseE0) 0), sq_nonneg ‖(θw : Euc 2) - torusBaseE0‖]
      set vw : Euc 2 := (1 + c_tot p * (‖euc4SndCLM w‖ - 1)) • tgReflX2D false uw
      have hvw_le' : ‖vw‖ ≤ 1 + c_tot p := by
        dsimp only [vw]; rw [norm_smul, Real.norm_of_nonneg (by nlinarith [(hct p).1]), tgReflX2D_norm false, huw1, mul_one]
        nlinarith [(hct p).1, hwU.2.2]
      have hvw54' : ‖vw‖ < 5 / 4 := by linarith [(hct p).2]
      have hPhi_par : Φ_sub p w = (Qv.Q.cornerChart l).chart.scaledEmbed
          (swarmParTorusMap sgn α ρ (torusThickMap θw.1 φw.1 vw)) := by
        rw [hEv.2 hB_fl]; exact hParEq p l sgn α ρ hα hρ0 hρ hA hB hk θw φw vw hfarw hvw_le'
      have hmw := hOpen_of θw φw vw hvw54'
      have hpar_eq := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
        (ball_subset_closedBall (swA0C7_swarmParTorusMap_mem_ball4_openDom sgn hα hρ0 hρ hmw))
        (ball_subset_closedBall (swA0C7_swarmParTorusMap_mem_ball4_openDom sgn hα hρ0 hρ hmz))
        (hPhi_par.symm.trans (hEq.trans hPsi_par))
      have hinj := swA0C7_swarmParTorusMap_inj_thick sgn hα hρ0 hρ
        (mem_sphere_zero_iff_norm.mp θw.2) (mem_sphere_zero_iff_norm.mp φw.2)
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vw 0).trans_lt hvw54')
        ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le vw 1).trans_lt hvw54')
        (mem_sphere_zero_iff_norm.mp θz.2) (mem_sphere_zero_iff_norm.mp φz.2) hvz0 hvz1 hpar_eq
      have hθEq : rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0 =
          rotAngle2D (-(19 / 16) + (25 / 6) * z 1) torusBaseE0 := by
        simpa [θw, θz, wz, swA0C7BackCoord, hB_fl] using hinj.1
      have hpi_eq : rotAngle2D (-(19 / 16) + (25 / 6) * z 1) torusBaseE0 =
          rotAngle2D (-(19 / 16) + (25 / 6) * z 1 + Real.pi) torusAntiE0 := by
        ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, torusAntiE0, Real.cos_add_pi, Real.sin_add_pi]
      rw [hpi_eq] at hθEq
      have hdiff : rotAngle2D ((25 / 6) * (z 1 - w 1) + Real.pi) torusAntiE0 = torusAntiE0 := by
        have h1 := congrArg (rotAngle2D (-swV3BGlue06ThetaAng (w 1))) hθEq
        rw [swA0C7_rotAngle2D_add, swA0C7_rotAngle2D_add, add_neg_cancel, rotAngle2D_zero] at h1
        have hsub : -(19 / 16) + (25 / 6) * z 1 + Real.pi + -swV3BGlue06ThetaAng (w 1) =
            (25 / 6) * (z 1 - w 1) + Real.pi := by unfold swV3BGlue06ThetaAng; ring
        rw [hsub] at h1; exact h1.symm
      have hcos : Real.cos ((25 / 6) * (z 1 - w 1)) = -1 := by
        have h0 := congrArg (fun v : Euc 2 => v 0) hdiff
        simp [rotAngle2D, torusAntiE0, Real.cos_add_pi] at h0; linarith
      have hz1 := abs_le.mp (by simpa [swA0C7BackL, hB_fl] using hz.2.1)
      have hzw : |(25 / 6) * (z 1 - w 1)| < Real.pi := by
        have := abs_le.mp hw1_58; rw [abs_lt]; constructor <;> linarith
      have hlt := Real.strictAntiOn_cos ⟨abs_nonneg _, hzw.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hzw
      rw [Real.cos_abs, Real.cos_pi] at hlt; linarith

end GroupA0C7B2

#print axioms Poincare4DModern.Core.swA0C7_psiBack_disj_phiSub_band

end Poincare4DModern.Core
