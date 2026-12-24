/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C6_NativeCollarAndDockClear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_02_SimultaneousTwoFlankShellBridges4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Group A0C7A0: Back-Arc Coordinates & Parallel-Torus Open-Domain Injectivity
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C7A0_BackCoord4D`)

Zero `SwFinal_99B*` dependency helper defining `swA0C7BackL`, `swA0C7Uback`, `swA0C7PsiBack`,
`swA0C7BackCoord`, and proving coordinate regularity, angle/far/good-theta bounds, and
open-domain `swarmParTorusMap` injectivity & `ball 0 4` containment.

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

section GroupA0C7A0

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

/-- Back-arc half-span `L_p` (A-partner: `π - 1/2`; B-partner: `(6/25)*(π - 25/12)`). -/
def swA0C7BackL (isB : Bool) : ℝ :=
  if isB then (6 / 25 : ℝ) * (Real.pi - 25 / 12) else Real.pi - 1 / 2

lemma swA0C7BackL_ge_quarter (isB : Bool) : (1 / 4 : ℝ) ≤ swA0C7BackL isB := by
  unfold swA0C7BackL; cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · linarith [Real.pi_gt_three]
  · linarith [Real.pi_gt_d2]

/-- Open 4D box domain of the back-arc chart `swA0C7PsiBack`. -/
def swA0C7Uback (L : ℝ) : Set Euc4 :=
  {z : Euc4 | |z 0| < 1 / 4 ∧ |z 1| < L + 1 / 16 ∧ 3 / 4 < ‖euc4SndCLM z‖ ∧ ‖euc4SndCLM z‖ < 3 / 2}

lemma swA0C7Uback_isOpen (L : ℝ) : IsOpen (swA0C7Uback L) :=
  (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
    ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt continuous_const euc4SndCLM.continuous.norm).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const)))

/-- Back-arc torus chart `Ψ_back p` in `M`. -/
def swA0C7PsiBack
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (p : S2BPuncIdx Sel) (t_p lam c_tot : ℝ) (z : Euc4) : M :=
  let k := (swFinalGroupA4Tor Sel p).1
  let j := (swFinalGroupA4Tor Sel p).2
  let r_v := ‖euc4SndCLM z‖
  let u := r_v⁻¹ • euc4SndCLM z
  if swFinalGroupA4IsB Sel p then
    (S1.t k).torusMap j (torusThickMap
      (rotAngle2D (-(19 / 16) + (25 / 6) * z 1) torusBaseE0)
      (rotAngle2D (lam * z 0) (rotAngle2D t_p torusBaseE0))
      ((1 + c_tot * (r_v - 1)) • tgReflX2D false u))
  else
    (S1.t k).torusMap j (torusThickMap
      (rotAngle2D (lam * z 0) (rotAngle2D t_p torusBaseE0))
      (rotAngle2D (Real.pi + z 1) torusAntiE0)
      ((1 + c_tot * (r_v - 1)) • u))

/-- Smooth Euclidean angle-normal coordinate map `G_p` factoring `swA0C7PsiBack` through `sub24Prot_torAngleChart`. -/
def swA0C7BackCoord (isB : Bool) (t_p lam c_tot : ℝ) (z : Euc4) : Euc4 :=
  let r_v := ‖euc4SndCLM z‖
  let v_rad := ((1 + c_tot * (r_v - 1)) / r_v) • euc4SndCLM z
  if isB then
    euc2ProdToEuc4 (WithLp.toLp 2 ![-(19 / 16) + (25 / 6) * z 1, t_p + lam * z 0], tgReflX2D false v_rad)
  else
    euc2ProdToEuc4 (WithLp.toLp 2 ![t_p + lam * z 0, z 1], v_rad)

private def a0c7BackCoordInv (isB : Bool) (t_p lam c_tot : ℝ) (w : Euc4) : Euc4 :=
  let r_w := ‖euc4SndCLM w‖
  let v_raw := if isB then tgReflX2D false (euc4SndCLM w) else euc4SndCLM w
  let v_back := ((r_w - (1 - c_tot)) / (c_tot * r_w)) • v_raw
  if isB then
    euc2ProdToEuc4 (WithLp.toLp 2 ![(w 1 - t_p) / lam, (6 / 25 : ℝ) * (w 0 + 19 / 16)], v_back)
  else
    euc2ProdToEuc4 (WithLp.toLp 2 ![(w 0 - t_p) / lam, w 1], v_back)

lemma swA0C7_rotAngle2D_add (a b : ℝ) (v : Euc 2) :
    rotAngle2D a (rotAngle2D b v) = rotAngle2D (b + a) v := by
  ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring

private lemma a0c7_rotAngle2D_pi_add_anti (x : ℝ) :
    rotAngle2D (Real.pi + x) torusAntiE0 = rotAngle2D x torusBaseE0 := by
  ext i; fin_cases i <;> simp [rotAngle2D, torusAntiE0, torusBaseE0, Real.cos_add, Real.sin_add]

lemma swA0C7_psiBack_eq_torAngleChart
    (Sel : Extra05EPunctureSelection G) (p : S2BPuncIdx Sel) (t_p lam c_tot : ℝ) (z : Euc4) :
    swA0C7PsiBack S1 Sel p t_p lam c_tot z =
      (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2
        (sub24Prot_torAngleChart (swA0C7BackCoord (swFinalGroupA4IsB Sel p) t_p lam c_tot z)) := by
  unfold swA0C7PsiBack swA0C7BackCoord sub24Prot_torAngleChart
  cases hB : swFinalGroupA4IsB Sel p
  · simp only [Bool.false_eq_true, ↓reduceIte, euc4ToEuc2Prod_euc2ProdToEuc4, Matrix.cons_val_zero,
      Matrix.cons_val_one, swA0C7_rotAngle2D_add, a0c7_rotAngle2D_pi_add_anti, smul_smul, div_eq_mul_inv]
  · simp only [↓reduceIte, euc4ToEuc2Prod_euc2ProdToEuc4, Matrix.cons_val_zero, Matrix.cons_val_one,
      swA0C7_rotAngle2D_add, map_smul, smul_smul, div_eq_mul_inv]

lemma swA0C7_backCoord_contDiff_bij_inj
    (isB : Bool) {t_p lam c_tot : ℝ} (hlam0 : 0 < lam) (hct0 : 0 < c_tot) (hct16 : c_tot ≤ 1 / 16) :
    ContDiffOn ℝ ∞ (swA0C7BackCoord isB t_p lam c_tot) (swA0C7Uback (swA0C7BackL isB)) ∧
    (∀ z ∈ swA0C7Uback (swA0C7BackL isB),
      Function.Bijective (fderiv ℝ (swA0C7BackCoord isB t_p lam c_tot) z)) ∧
    Set.InjOn (swA0C7BackCoord isB t_p lam c_tot) (swA0C7Uback (swA0C7BackL isB)) := by
  let U := swA0C7Uback (swA0C7BackL isB)
  let V : Set Euc4 := {w : Euc4 | 1 - c_tot < ‖euc4SndCLM w‖}
  have hV_open : IsOpen V := isOpen_lt continuous_const euc4SndCLM.continuous.norm
  have hNorm_cd (x : Euc4) (hx : 0 < ‖euc4SndCLM x‖) :
      ContDiffAt ℝ ∞ (fun y : Euc4 => ‖euc4SndCLM y‖) x :=
    (contDiffAt_norm ℝ (norm_pos_iff.mp hx)).comp x euc4SndCLM.contDiff.contDiffAt
  have hF_cd : ContDiffOn ℝ ∞ (swA0C7BackCoord isB t_p lam c_tot) U := fun z hz => by
    have hr0 : 0 < ‖euc4SndCLM z‖ := lt_trans (by norm_num) hz.2.2.1
    have hr_cd : ContDiffAt ℝ ∞ (fun y : Euc4 => ‖euc4SndCLM y‖) z := hNorm_cd z hr0
    have hrad_cd : ContDiffAt ℝ ∞ (fun y : Euc4 => ((1 + c_tot * (‖euc4SndCLM y‖ - 1)) / ‖euc4SndCLM y‖) • euc4SndCLM y) z :=
      ((contDiffAt_const.add (contDiffAt_const.mul (hr_cd.sub contDiffAt_const))).div hr_cd hr0.ne').smul
        euc4SndCLM.contDiff.contDiffAt
    have hp0 : ContDiffAt ℝ ∞ (fun y : Euc4 => y 0) z := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt
    have hp1 : ContDiffAt ℝ ∞ (fun y : Euc4 => y 1) z := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffAt
    unfold swA0C7BackCoord; cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have hfst : ContDiffAt ℝ ∞ (fun y : Euc4 => (WithLp.toLp 2 ![t_p + lam * y 0, y 1] : Euc 2)) z := by
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp z (contDiffAt_pi.mpr fun i => ?_)
        fin_cases i
        · exact contDiffAt_const.add (contDiffAt_const.mul hp0)
        · exact hp1
      exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z (hfst.prodMk hrad_cd)).contDiffWithinAt
    · have hfst : ContDiffAt ℝ ∞ (fun y : Euc4 => (WithLp.toLp 2 ![-(19 / 16) + (25 / 6) * y 1, t_p + lam * y 0] : Euc 2)) z := by
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp z (contDiffAt_pi.mpr fun i => ?_)
        fin_cases i
        · exact contDiffAt_const.add (contDiffAt_const.mul hp1)
        · exact contDiffAt_const.add (contDiffAt_const.mul hp0)
      exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z (hfst.prodMk ((tgReflX2D false).contDiff.contDiffAt.comp z hrad_cd))).contDiffWithinAt
  have hInv_cd : ContDiffOn ℝ ∞ (a0c7BackCoordInv isB t_p lam c_tot) V := fun w hw => by
    have hr0 : 0 < ‖euc4SndCLM w‖ := lt_trans (by linarith) hw
    have hr_cd : ContDiffAt ℝ ∞ (fun y : Euc4 => ‖euc4SndCLM y‖) w := hNorm_cd w hr0
    have hden : c_tot * ‖euc4SndCLM w‖ ≠ 0 := mul_ne_zero hct0.ne' hr0.ne'
    have hsc_cd : ContDiffAt ℝ ∞ (fun y : Euc4 => (‖euc4SndCLM y‖ - (1 - c_tot)) / (c_tot * ‖euc4SndCLM y‖)) w :=
      (hr_cd.sub contDiffAt_const).div (contDiffAt_const.mul hr_cd) hden
    have hp0 : ContDiffAt ℝ ∞ (fun y : Euc4 => y 0) w := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffAt
    have hp1 : ContDiffAt ℝ ∞ (fun y : Euc4 => y 1) w := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.contDiffAt
    unfold a0c7BackCoordInv; cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have hfst : ContDiffAt ℝ ∞ (fun y : Euc4 => (WithLp.toLp 2 ![(y 0 - t_p) / lam, y 1] : Euc 2)) w := by
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp w (contDiffAt_pi.mpr fun i => ?_)
        fin_cases i
        · exact (hp0.sub contDiffAt_const).div_const lam
        · exact hp1
      exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp w (hfst.prodMk (hsc_cd.smul euc4SndCLM.contDiff.contDiffAt))).contDiffWithinAt
    · have hfst : ContDiffAt ℝ ∞ (fun y : Euc4 => (WithLp.toLp 2 ![(y 1 - t_p) / lam, (6 / 25 : ℝ) * (y 0 + 19 / 16)] : Euc 2)) w := by
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp w (contDiffAt_pi.mpr fun i => ?_)
        fin_cases i
        · exact (hp1.sub contDiffAt_const).div_const lam
        · exact contDiffAt_const.mul (hp0.add contDiffAt_const)
      exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp w
        (hfst.prodMk (hsc_cd.smul ((tgReflX2D false).contDiff.contDiffAt.comp w euc4SndCLM.contDiff.contDiffAt)))).contDiffWithinAt
  have hRefl_idem (v : Euc 2) : tgReflX2D false (tgReflX2D false v) = v := by
    ext i; fin_cases i <;> simp [tgReflX2D]
  have hMap_V (z : Euc4) (hz : z ∈ U) : swA0C7BackCoord isB t_p lam c_tot z ∈ V := by
    have hr0 : 0 < ‖euc4SndCLM z‖ := lt_trans (by norm_num) hz.2.2.1
    have hnum : 0 < 1 + c_tot * (‖euc4SndCLM z‖ - 1) := by nlinarith [hz.2.2.1]
    have hnr : ‖euc4SndCLM (swA0C7BackCoord isB t_p lam c_tot z)‖ = 1 + c_tot * (‖euc4SndCLM z‖ - 1) := by
      have hsnd : euc4SndCLM (swA0C7BackCoord isB t_p lam c_tot z) =
          if isB then tgReflX2D false (((1 + c_tot * (‖euc4SndCLM z‖ - 1)) / ‖euc4SndCLM z‖) • euc4SndCLM z)
          else ((1 + c_tot * (‖euc4SndCLM z‖ - 1)) / ‖euc4SndCLM z‖) • euc4SndCLM z := by
        unfold swA0C7BackCoord; cases isB <;> simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hsnd]; cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte, tgReflX2D_norm, norm_smul,
        Real.norm_of_nonneg (div_pos hnum hr0).le, div_mul_cancel₀ _ hr0.ne']
    change 1 - c_tot < ‖euc4SndCLM (swA0C7BackCoord isB t_p lam c_tot z)‖
    rw [hnr]; nlinarith [hz.2.2.1]
  have hLeftInv (z : Euc4) (hz : z ∈ U) :
      a0c7BackCoordInv isB t_p lam c_tot (swA0C7BackCoord isB t_p lam c_tot z) = z := by
    have hr0 : 0 < ‖euc4SndCLM z‖ := lt_trans (by norm_num) hz.2.2.1
    have hnum : 0 < 1 + c_tot * (‖euc4SndCLM z‖ - 1) := by nlinarith [hz.2.2.1]
    have hsnd : euc4SndCLM (swA0C7BackCoord isB t_p lam c_tot z) =
        if isB then tgReflX2D false (((1 + c_tot * (‖euc4SndCLM z‖ - 1)) / ‖euc4SndCLM z‖) • euc4SndCLM z)
        else ((1 + c_tot * (‖euc4SndCLM z‖ - 1)) / ‖euc4SndCLM z‖) • euc4SndCLM z := by
      unfold swA0C7BackCoord; cases isB <;> simp [euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hnr : ‖euc4SndCLM (swA0C7BackCoord isB t_p lam c_tot z)‖ = 1 + c_tot * (‖euc4SndCLM z‖ - 1) := by
      rw [hsnd]; cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte, tgReflX2D_norm, norm_smul,
        Real.norm_of_nonneg (div_pos hnum hr0).le, div_mul_cancel₀ _ hr0.ne']
    have hcoef : ((1 + c_tot * (‖euc4SndCLM z‖ - 1)) - (1 - c_tot)) / (c_tot * (1 + c_tot * (‖euc4SndCLM z‖ - 1))) *
        ((1 + c_tot * (‖euc4SndCLM z‖ - 1)) / ‖euc4SndCLM z‖) = 1 := by
      field_simp [hct0.ne', hnum.ne', hr0.ne']; ring
    unfold a0c7BackCoordInv; rw [hnr, hsnd]
    cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte, hRefl_idem, smul_smul, hcoef, one_smul]
    · ext i; fin_cases i
      · change ((t_p + lam * z 0) - t_p) / lam = z 0; field_simp [hlam0.ne']; ring
      · rfl
      · rfl
      · rfl
    · ext i; fin_cases i
      · change ((t_p + lam * z 0) - t_p) / lam = z 0; field_simp [hlam0.ne']; ring
      · change (6 / 25 : ℝ) * ((-(19 / 16) + (25 / 6) * z 1) + 19 / 16) = z 1; ring
      · rfl
      · rfl
  refine ⟨hF_cd, fun z hz => ?_, fun z₁ hz₁ z₂ hz₂ hEq => by
    rw [← hLeftInv z₁ hz₁, ← hLeftInv z₂ hz₂, hEq]⟩
  have hF_diff : DifferentiableAt ℝ (swA0C7BackCoord isB t_p lam c_tot) z :=
    (hF_cd.contDiffAt ((swA0C7Uback_isOpen _).mem_nhds hz)).differentiableAt (by simp)
  have hInv_diff : DifferentiableAt ℝ (a0c7BackCoordInv isB t_p lam c_tot) (swA0C7BackCoord isB t_p lam c_tot z) :=
    (hInv_cd.contDiffAt (hV_open.mem_nhds (hMap_V z hz))).differentiableAt (by simp)
  have hEv : a0c7BackCoordInv isB t_p lam c_tot ∘ swA0C7BackCoord isB t_p lam c_tot =ᶠ[𝓝 z] id :=
    Filter.eventually_of_mem ((swA0C7Uback_isOpen _).mem_nhds hz) fun y hy => hLeftInv y hy
  have hcomp : (fderiv ℝ (a0c7BackCoordInv isB t_p lam c_tot) (swA0C7BackCoord isB t_p lam c_tot z)).comp
      (fderiv ℝ (swA0C7BackCoord isB t_p lam c_tot) z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z hInv_diff hF_diff, hEv.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (swA0C7BackCoord isB t_p lam c_tot) z) := fun x y hxy => by
    have h := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L x = L y) hcomp
    simpa [hxy] using h
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

lemma swA0C7_swarmParTorusMap_mem_ball4_openDom (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {z : Euc4} (hz : z ∈ swarmParTorusOpenDom) :
    swarmParTorusMap sgnV1 α ρ z ∈ Metric.ball (0 : Euc4) 4 := by
  have hm : swarmParTorusMap sgnV1 α ρ z ∈ a4TorusAnnulusDom :=
    swarmPsiShift_mem_a4Dom (a4CliffordTwist_mem_dom (swarmParStrip4D_mem_a4Dom sgnV1 hα hρ0 hρ hz.1 hz.2.1 hz.2.2))
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖swarmParTorusMap sgnV1 α ρ z‖ ^ 2 =
      ‖(euc4ToEuc2Prod (swarmParTorusMap sgnV1 α ρ z)).1‖ ^ 2 +
      ‖(euc4ToEuc2Prod (swarmParTorusMap sgnV1 α ρ z)).2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
  have h1 : ‖(euc4ToEuc2Prod (swarmParTorusMap sgnV1 α ρ z)).1‖ < 3 / 2 := hm.2.1
  have h2 : ‖(euc4ToEuc2Prod (swarmParTorusMap sgnV1 α ρ z)).2‖ < 3 / 2 := hm.2.2.2
  nlinarith [norm_nonneg (swarmParTorusMap sgnV1 α ρ z),
    norm_nonneg (euc4ToEuc2Prod (swarmParTorusMap sgnV1 α ρ z)).1,
    norm_nonneg (euc4ToEuc2Prod (swarmParTorusMap sgnV1 α ρ z)).2]

lemma swA0C7_swarmParTorusMap_inj_thick (sgnV1 : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {θ₁ φ₁ v₁ θ₂ φ₂ v₂ : Euc 2}
    (hθ₁ : ‖θ₁‖ = 1) (hφ₁ : ‖φ₁‖ = 1) (hv₁0 : |v₁ 0| < 5 / 4) (hv₁1 : |v₁ 1| < 5 / 4)
    (hθ₂ : ‖θ₂‖ = 1) (hφ₂ : ‖φ₂‖ = 1) (hv₂0 : |v₂ 0| < 5 / 4) (hv₂1 : |v₂ 1| < 5 / 4)
    (hEq : swarmParTorusMap sgnV1 α ρ (torusThickMap θ₁ φ₁ v₁) =
      swarmParTorusMap sgnV1 α ρ (torusThickMap θ₂ φ₂ v₂)) :
    θ₁ = θ₂ ∧ φ₁ = φ₂ ∧ v₁ = v₂ := by
  have hPrep (θ φ v : Euc 2) (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (h0 : |v 0| < 5 / 4) (h1 : |v 1| < 5 / 4) :
      let vf := swarmParFlipV1 sgnV1 v
      torusThickMap θ φ v ∈ swarmParTorusOpenDom ∧
      |vf 0| < 5 / 4 ∧ |vf 1| < 5 / 4 ∧
      swarmParStrip4D sgnV1 α ρ (torusThickMap θ φ v) = torusThickMap
        (swarmNarrowPinchMap (thetaPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv θ))
        (swarmNarrowPinchMap (phiPinchScale ρ vf) (swarmPuncDiskDiffeo2D.toEquiv φ))
        (normalStripMap α ρ vf) := by
    obtain ⟨p1, p2, p3, pm⟩ := torusThickInv_leftInverse_open hθ hφ (h0.trans (by norm_num)) (h1.trans (by norm_num))
    have hvf0 : |(swarmParFlipV1 sgnV1 v) 0| < 5 / 4 := by rw [swarmParFlipV1_apply0]; exact h0
    have hvf1 : |(swarmParFlipV1 sgnV1 v) 1| < 5 / 4 := by rw [swarmParFlipV1_apply1]; split_ifs <;> simp [h1]
    obtain ⟨k1, k2, k3, _⟩ := torusThickInv_leftInverse_open
      (by rw [norm_swarmPuncDiskDiffeo2D, hθ]) (by rw [norm_swarmPuncDiskDiffeo2D, hφ])
      (hvf0.trans (by norm_num)) (hvf1.trans (by norm_num))
    refine ⟨⟨pm, by change |(torusThickInvV _) 0| < _ ∧ _; rw [p3]; exact ⟨h0, h1⟩⟩, hvf0, hvf1, ?_⟩
    unfold swarmParStrip4D swarmNarrowStrip4D swarmParPreMap
    rw [p1, p2, p3, k1, k2, k3]
  obtain ⟨hd₁, hvf₁0, hvf₁1, hst₁⟩ := hPrep θ₁ φ₁ v₁ hθ₁ hφ₁ hv₁0 hv₁1
  obtain ⟨hd₂, hvf₂0, hvf₂1, hst₂⟩ := hPrep θ₂ φ₂ v₂ hθ₂ hφ₂ hv₂0 hv₂1
  have hm1 := swarmParStrip4D_mem_a4Dom sgnV1 hα hρ0 hρ hd₁.1 hd₁.2.1 hd₁.2.2
  have hm2 := swarmParStrip4D_mem_a4Dom sgnV1 hα hρ0 hρ hd₂.1 hd₂.2.1 hd₂.2.2
  have hst : swarmParStrip4D sgnV1 α ρ (torusThickMap θ₁ φ₁ v₁) =
      swarmParStrip4D sgnV1 α ρ (torusThickMap θ₂ φ₂ v₂) :=
    a4CliffordTwist_injOn hm1 hm2 (swarmPsiShift_injOn (a4CliffordTwist_mem_dom hm1) (a4CliffordTwist_mem_dom hm2) hEq)
  rw [hst₁, hst₂] at hst
  set vf₁ := swarmParFlipV1 sgnV1 v₁; set vf₂ := swarmParFlipV1 sgnV1 v₂
  have hvn_bd (vf : Euc 2) (h0 : |vf 0| < 5 / 4) :
      |(normalStripMap α ρ vf) 0| < 2 ∧ |(normalStripMap α ρ vf) 1| < 2 := by
    simp only [normalStripMap, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hsd := stripDeriv_bounds (vf 1)
    have hsq2 : Real.sqrt 2 < 3 / 2 := by
      have : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith [Real.sqrt_nonneg 2]
    have hcos := Real.abs_cos_le_one (α + ρ * stripAngle (vf 1))
    have hsin := Real.abs_sin_le_one (α + ρ * stripAngle (vf 1))
    have hsd_abs : |stripDeriv (vf 1)| = stripDeriv (vf 1) := abs_of_pos (by linarith [hsd.1])
    constructor
    · rw [abs_mul, abs_mul, hsd_abs]
      have h1 : |vf 0| * |Real.cos (α + ρ * stripAngle (vf 1))| ≤ |vf 0| :=
        mul_le_of_le_one_right (abs_nonneg _) hcos
      have h2 : |vf 0| * |Real.cos (α + ρ * stripAngle (vf 1))| * stripDeriv (vf 1) ≤ (5 / 4 : ℝ) * (3 / 2) :=
        mul_le_mul (h1.trans h0.le) (hsd.2.trans hsq2.le) (by linarith [hsd.1]) (by norm_num)
      linarith
    · linarith
  have hn1 := hvn_bd vf₁ hvf₁0; have hn2 := hvn_bd vf₂ hvf₂0
  have hθ₁' : ‖swarmNarrowPinchMap (thetaPinchScale ρ vf₁) (swarmPuncDiskDiffeo2D.toEquiv θ₁)‖ = 1 := by
    rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hθ₁]
  have hφ₁' : ‖swarmNarrowPinchMap (phiPinchScale ρ vf₁) (swarmPuncDiskDiffeo2D.toEquiv φ₁)‖ = 1 := by
    rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hφ₁]
  have hθ₂' : ‖swarmNarrowPinchMap (thetaPinchScale ρ vf₂) (swarmPuncDiskDiffeo2D.toEquiv θ₂)‖ = 1 := by
    rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hθ₂]
  have hφ₂' : ‖swarmNarrowPinchMap (phiPinchScale ρ vf₂) (swarmPuncDiskDiffeo2D.toEquiv φ₂)‖ = 1 := by
    rw [norm_swarmNarrowPinchMap, norm_swarmPuncDiskDiffeo2D, hφ₂]
  obtain ⟨a1, b1, c1, _⟩ := torusThickInv_leftInverse_open hθ₁' hφ₁' hn1.1 hn1.2
  obtain ⟨a2, b2, c2, _⟩ := torusThickInv_leftInverse_open hθ₂' hφ₂' hn2.1 hn2.2
  have hvf_eq : vf₁ = vf₂ := normalStripMap_injOn hα hρ0 hρ
    (show |vf₁ 1| ≤ 3 / 2 by linarith) (show |vf₂ 1| ≤ 3 / 2 by linarith) (by rw [← c1, ← c2, hst])
  have hv12 : v₁ = v₂ := by
    have h := congrArg (swarmParFlipV1 sgnV1) hvf_eq
    rwa [swarmParFlipV1_involutive, swarmParFlipV1_involutive] at h
  have hlamθ := thetaPinchScale_bounds hρ0 (by linarith) vf₁
  have hlamφ := phiPinchScale_bounds hρ0 (by linarith) vf₁
  have hθ12 : θ₁ = θ₂ := swarmPuncDiskDiffeo2D.toEquiv.injective
    (swarmNarrowPinchMap_injOn_sphere (lt_of_lt_of_le hρ0 hlamθ.1) hlamθ.2
      (show ‖swarmPuncDiskDiffeo2D.toEquiv θ₁‖ = 1 by rw [norm_swarmPuncDiskDiffeo2D, hθ₁])
      (show ‖swarmPuncDiskDiffeo2D.toEquiv θ₂‖ = 1 by rw [norm_swarmPuncDiskDiffeo2D, hθ₂])
      (by rw [← a1, hst, a2, hvf_eq]))
  have hφ12 : φ₁ = φ₂ := swarmPuncDiskDiffeo2D.toEquiv.injective
    (swarmNarrowPinchMap_injOn_sphere (lt_of_lt_of_le hρ0 hlamφ.1) hlamφ.2
      (show ‖swarmPuncDiskDiffeo2D.toEquiv φ₁‖ = 1 by rw [norm_swarmPuncDiskDiffeo2D, hφ₁])
      (show ‖swarmPuncDiskDiffeo2D.toEquiv φ₂‖ = 1 by rw [norm_swarmPuncDiskDiffeo2D, hφ₂])
      (by rw [← b1, hst, b2, hvf_eq]))
  exact ⟨hθ12, hφ12, hv12⟩

lemma swA0C7_backCoord_mem_and_far
    (isB : Bool) {t_p lam c_tot : ℝ} (hlam : 0 < lam ∧ lam ≤ 1 / 4) (hct : 0 < c_tot ∧ c_tot ≤ 1 / 16)
    (htp : if isB then -(5 / 4 : ℝ) ≤ t_p - lam / 4 ∧ t_p + lam / 4 ≤ -(3 / 4)
      else -(3 / 4 : ℝ) ≤ t_p - lam / 4 ∧ t_p + lam / 4 ≤ -(1 / 2))
    {z : Euc4} (hz : z ∈ swA0C7Uback (swA0C7BackL isB)) :
    let w := swA0C7BackCoord isB t_p lam c_tot z
    let a := (euc4ToEuc2Prod w).1
    let v := (euc4ToEuc2Prod w).2
    w ∈ sub24Prot_torAngleOpenDom ∧
    ‖v‖ = 1 + c_tot * (‖euc4SndCLM z‖ - 1) ∧
    ‖v‖ < 5 / 4 ∧ ‖v‖ ≤ 1 + c_tot ∧
    (7 / 16 : ℝ) ^ 2 < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
      ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 ∧
    (⟨rotAngle2D (a 0) torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩ : BoundaryS1) ∉
      s31cParTorusBadThetaCl := by
  have hr0 : 0 < ‖euc4SndCLM z‖ := lt_trans (by norm_num) hz.2.2.1
  have hnum : 0 < 1 + c_tot * (‖euc4SndCLM z‖ - 1) := by nlinarith [hz.2.2.1, hct.1, hct.2]
  have hnv : ‖(euc4ToEuc2Prod (swA0C7BackCoord isB t_p lam c_tot z)).2‖ = 1 + c_tot * (‖euc4SndCLM z‖ - 1) := by
    unfold swA0C7BackCoord; cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte, euc4ToEuc2Prod_euc2ProdToEuc4,
      tgReflX2D_norm, norm_smul, Real.norm_of_nonneg (div_pos hnum hr0).le, div_mul_cancel₀ _ hr0.ne']
  have hnv54 : ‖(euc4ToEuc2Prod (swA0C7BackCoord isB t_p lam c_tot z)).2‖ < 5 / 4 := by
    rw [hnv]; nlinarith [hz.2.2.2, hct.1, hct.2]
  have hnv_ct : ‖(euc4ToEuc2Prod (swA0C7BackCoord isB t_p lam c_tot z)).2‖ ≤ 1 + c_tot := by
    rw [hnv]; nlinarith [hz.2.2.2, hct.1]
  have hls : |lam * z 0| ≤ lam / 4 := by
    rw [abs_mul, abs_of_pos hlam.1]; nlinarith [hz.1, hlam.1]
  have hpi3 := Real.pi_gt_three; have hpi2 := Real.pi_lt_d2
  cases isB
  · simp only [Bool.false_eq_true, ↓reduceIte] at htp
    have ha0_lo : -(3 / 4 : ℝ) ≤ t_p + lam * z 0 := by linarith [(abs_le.mp hls).1, htp.1]
    have ha0_hi : t_p + lam * z 0 ≤ -(1 / 2 : ℝ) := by linarith [(abs_le.mp hls).2, htp.2]
    have ha1_lt : |z 1| < Real.pi := by
      have := hz.2.1; unfold swA0C7BackL at this; simp only [Bool.false_eq_true, ↓reduceIte] at this; linarith
    have hsin : (7 / 16 : ℝ) < Real.sin (-(t_p + lam * z 0)) := by
      have h1 : (1 / 2 : ℝ) - (1 / 2) ^ 3 / 6 < Real.sin (1 / 2) := Real.sin_gt_sub_cube (by norm_num)
      have h2 : Real.sin (1 / 2 : ℝ) ≤ Real.sin (-(t_p + lam * z 0)) :=
        Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      linarith
    have hfar : (7 / 16 : ℝ) ^ 2 < ‖rotAngle2D (t_p + lam * z 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D (z 1) torusBaseE0 - torusBaseE0‖ ^ 2 := by
      have h1 : (rotAngle2D (t_p + lam * z 0) torusBaseE0 - torusBaseE0) 1 = -Real.sin (-(t_p + lam * z 0)) := by
        rw [Real.sin_neg]; simp [rotAngle2D, torusBaseE0]
      have hsq := EuclideanSpace.norm_sq_eq (rotAngle2D (t_p + lam * z 0) torusBaseE0 - torusBaseE0)
      rw [Fin.sum_univ_two, h1] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
      nlinarith [sq_nonneg ((rotAngle2D (t_p + lam * z 0) torusBaseE0 - torusBaseE0) 0),
        sq_nonneg ‖rotAngle2D (z 1) torusBaseE0 - torusBaseE0‖]
    refine ⟨⟨by change |t_p + lam * z 0| < Real.pi; rw [abs_lt]; constructor <;> linarith,
      by change |z 1| < Real.pi; exact ha1_lt, by linarith⟩, hnv, hnv54, hnv_ct, hfar,
      swP1Wire02_goodTheta_of_mem_Icc (by change -Real.pi + 3 / 8 ≤ t_p + lam * z 0; linarith)
        (by change t_p + lam * z 0 ≤ 7 / 16; linarith)⟩
  · simp only [↓reduceIte] at htp
    have ha1_lo : -(5 / 4 : ℝ) ≤ t_p + lam * z 0 := by linarith [(abs_le.mp hls).1, htp.1]
    have ha1_hi : t_p + lam * z 0 ≤ -(3 / 4 : ℝ) := by linarith [(abs_le.mp hls).2, htp.2]
    have hz1 := abs_lt.mp (by simpa [swA0C7BackL] using hz.2.1)
    have ha0_lo : -Real.pi + 3 / 8 ≤ -(19 / 16) + (25 / 6) * z 1 := by linarith
    have ha0_hi : -(19 / 16) + (25 / 6) * z 1 ≤ 7 / 16 := by linarith
    have hsin : (1 / 2 : ℝ) ≤ Real.sin (-(t_p + lam * z 0)) := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [Real.pi_lt_four])
    have hfar : (7 / 16 : ℝ) ^ 2 < ‖rotAngle2D (-(19 / 16) + (25 / 6) * z 1) torusBaseE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D (t_p + lam * z 0) torusBaseE0 - torusBaseE0‖ ^ 2 := by
      have h1 : (rotAngle2D (t_p + lam * z 0) torusBaseE0 - torusBaseE0) 1 = -Real.sin (-(t_p + lam * z 0)) := by
        rw [Real.sin_neg]; simp [rotAngle2D, torusBaseE0]
      have hsq := EuclideanSpace.norm_sq_eq (rotAngle2D (t_p + lam * z 0) torusBaseE0 - torusBaseE0)
      rw [Fin.sum_univ_two, h1] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
      nlinarith [sq_nonneg ((rotAngle2D (t_p + lam * z 0) torusBaseE0 - torusBaseE0) 0),
        sq_nonneg ‖rotAngle2D (-(19 / 16) + (25 / 6) * z 1) torusBaseE0 - torusBaseE0‖]
    refine ⟨⟨by change |-(19 / 16) + (25 / 6) * z 1| < Real.pi; rw [abs_lt]; constructor <;> linarith,
      by change |t_p + lam * z 0| < Real.pi; rw [abs_lt]; constructor <;> linarith, by linarith⟩,
      hnv, hnv54, hnv_ct, hfar,
      swP1Wire02_goodTheta_of_mem_Icc (by change -Real.pi + 3 / 8 ≤ -(19 / 16) + (25 / 6) * z 1; exact ha0_lo)
        (by change -(19 / 16) + (25 / 6) * z 1 ≤ 7 / 16; exact ha0_hi)⟩

end GroupA0C7A0

#print axioms Poincare4DModern.Core.swA0C7_backCoord_contDiff_bij_inj
#print axioms Poincare4DModern.Core.swA0C7_swarmParTorusMap_inj_thick

end Poincare4DModern.Core
