import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_CountableCaps4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_BaseTubePrep4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18CapArcCorePushDown4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SingleCrossingPushDown4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18WholeCapThinning4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTube4D_ArcRouting

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 5a): Countable Simultaneous Local-Sheet Cap Push-Off
(`OAI_SwarmP1BDirect_Step1_CapPushOff4D`)

Provides the unified simultaneous local-sheet push-down engine for BOTH BKKPR Lemma 17.4
(pushing countable locally-finite `C_A` off `C_B`, keeping `C_B` IDENTICAL and preserving
full-width `b_A`) AND BKKPR Lemma 17.5 (unembedding countable locally-finite `C_B` into
100% embedded, pairwise framing-disjoint caps on pinched sub-boundaries `(b_B β).subDisc 0 (η β)`):
1. `step1_cap_localNormalSquash` & `step1_cap_localDiffeoReplace`: globally smooth normal-fiber
   squashing and local multi-ball diffeomorphism replacement on a `SmoothCap4D`.
2. `step1_exists_disjoint_exit_arcs_D2`: multi-arc disjoint exit routing in `ClosedD2`.
3. `step1_countable_pushOff_tubes`: constructs pairwise-disjoint compactly-supported local-sheet
   push-down tubes `(Φ c, L c, L_cl c)` for any countable locally-finite triple-free cap family.
4. `step1_countable_push_A_off_B` (Lemma 17.4) & `step1_countable_unembed_caps_to_embedded_disjoint`
   (Lemma 17.5).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff RealInnerProductSpace Topology BigOperators
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — Global Normal Squash & Multi-Ball Local Diffeomorphism Replacement -/

section LocalCapSurgery

private def step1_squashScalar (b : Euc2 → ℝ) (ρ : ℝ) (u w : Euc2) : ℝ :=
  (1 - b u) + b u * ρ / Real.sqrt (1 + ‖w‖ ^ 2)

private lemma step1_contDiff_squashScalar {b : Euc2 → ℝ} (hb : ContDiff ℝ ∞ b) (ρ : ℝ) :
    ContDiff ℝ ∞ (fun z : Euc4 => step1_squashScalar b ρ (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2) := by
  have hu : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) := contDiff_fst.comp contDiff_euc4ToEuc2Prod
  have hw0 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp euc4SndCLM).contDiff
  have hw1 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp euc4SndCLM).contDiff
  have h1w : ContDiff ℝ ∞ (fun z : Euc4 => 1 + ‖(euc4ToEuc2Prod z).2‖ ^ 2) := by
    have hEq : (fun z : Euc4 => 1 + ‖(euc4ToEuc2Prod z).2‖ ^ 2) =
        fun z => 1 + ((euc4ToEuc2Prod z).2 0 ^ 2 + (euc4ToEuc2Prod z).2 1 ^ 2) := by
      funext z; rw [euc2_norm_sq_expand]
    rw [hEq]; exact contDiff_const.add ((hw0.pow 2).add (hw1.pow 2))
  have hsq : ContDiff ℝ ∞ (fun z : Euc4 => Real.sqrt (1 + ‖(euc4ToEuc2Prod z).2‖ ^ 2)) :=
    h1w.sqrt fun z => by positivity
  unfold step1_squashScalar
  exact (contDiff_const.sub (hb.comp hu)).add (((hb.comp hu).mul contDiff_const).div hsq fun z =>
    (Real.sqrt_pos.mpr (by positivity)).ne')

private lemma step1_contDiff_smulEuc2_cp : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => p.1 • p.2) := by
  have hpi : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => fun i : Fin 2 => ![p.1 * p.2 0, p.1 * p.2 1] i) :=
    contDiff_pi.mpr fun i => by
      fin_cases i
      · exact contDiff_fst.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd)
      · exact contDiff_fst.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd)
  have hEq : (fun p : ℝ × Euc2 => p.1 • p.2) = fun p => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1 * p.2 0, p.1 * p.2 1] := by
    funext p; ext i; fin_cases i <;> simp
  rw [hEq]; exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

private lemma step1_squashFiber_bij_fderiv {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hpos : 0 < lam + mu) (w : Euc2) :
    Function.Bijective (fderiv ℝ (fun v : Euc2 => (lam + mu / Real.sqrt (1 + ‖v‖ ^ 2)) • v) w) := by
  let q : ℝ := Real.sqrt (1 + ‖w‖ ^ 2)
  have hq1 : 1 ≤ q := by
    have : (1 : ℝ) ≤ 1 + ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + ‖w‖ ^ 2) := Real.sqrt_le_sqrt this
  have hq0 : 0 < q := by linarith
  have hq2 : q ^ 2 = 1 + ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hnsq : HasFDerivAt (fun v : Euc2 => 1 + ‖v‖ ^ 2) ((2 : ℝ) • innerSL ℝ w) w := by
    have h1 : HasFDerivAt (fun v : Euc2 => ⟪v, v⟫) ((2 : ℝ) • innerSL ℝ w) w := by
      have h := (hasFDerivAt_id w).inner ℝ (hasFDerivAt_id w)
      have hEqL : ((2 : ℝ) • innerSL ℝ w) =
          fderivInnerCLM ℝ (id w, id w) ∘L (ContinuousLinearMap.id ℝ Euc2).prod (ContinuousLinearMap.id ℝ Euc2) := by
        ext ξ; simp [fderivInnerCLM_apply, real_inner_comm, two_mul]
      rwa [hEqL]
    have hEq : (fun v : Euc2 => 1 + ‖v‖ ^ 2) = fun v => 1 + ⟪v, v⟫ := funext fun v => by rw [real_inner_self_eq_norm_sq]
    rw [hEq]
    have hadd := (hasFDerivAt_const (1 : ℝ) w).add h1
    rwa [zero_add] at hadd
  have hsqrt : HasFDerivAt (fun v : Euc2 => Real.sqrt (1 + ‖v‖ ^ 2))
      ((1 / (2 * q)) • ((2 : ℝ) • innerSL ℝ w)) w := by
    have hsd : HasDerivAt Real.sqrt (1 / (2 * q)) (1 + ‖w‖ ^ 2) := by
      have h := Real.hasDerivAt_sqrt (by positivity : (1 + ‖w‖ ^ 2) ≠ 0)
      simpa [q, one_div] using h
    exact hsd.comp_hasFDerivAt w hnsq
  have hinv : HasFDerivAt (fun v : Euc2 => (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹)
      ((-(q ^ 2)⁻¹) • ((1 / (2 * q)) • ((2 : ℝ) • innerSL ℝ w))) w :=
    (hasDerivAt_inv hq0.ne').comp_hasFDerivAt w hsqrt
  have hsc : HasFDerivAt (fun v : Euc2 => lam + mu / Real.sqrt (1 + ‖v‖ ^ 2))
      (mu • ((-(q ^ 2)⁻¹) • ((1 / (2 * q)) • ((2 : ℝ) • innerSL ℝ w)))) w := by
    have hEq : (fun v : Euc2 => lam + mu / Real.sqrt (1 + ‖v‖ ^ 2)) =
        fun v => lam + mu * (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹ := funext fun v => by rw [div_eq_mul_inv]
    rw [hEq]
    have hadd := (hasFDerivAt_const lam w).add (hinv.const_mul mu)
    rwa [zero_add] at hadd
  have hfd : HasFDerivAt (fun v : Euc2 => (lam + mu / Real.sqrt (1 + ‖v‖ ^ 2)) • v)
      ((lam + mu / q) • ContinuousLinearMap.id ℝ Euc2 +
        (mu • ((-(q ^ 2)⁻¹) • ((1 / (2 * q)) • ((2 : ℝ) • innerSL ℝ w)))).smulRight w) w :=
    hsc.smul (hasFDerivAt_id w)
  rw [hfd.fderiv]
  have hinj : Function.Injective ((lam + mu / q) • ContinuousLinearMap.id ℝ Euc2 +
      (mu • ((-(q ^ 2)⁻¹) • ((1 / (2 * q)) • ((2 : ℝ) • innerSL ℝ w)))).smulRight w) := by
    rw [injective_iff_map_eq_zero]; intro ξ hξ
    have hval : (lam + mu / q) • ξ + (-(mu / q ^ 3) * ⟪w, ξ⟫) • w = 0 := by
      have h1 : ((lam + mu / q) • ContinuousLinearMap.id ℝ Euc2 +
          (mu • ((-(q ^ 2)⁻¹) • ((1 / (2 * q)) • ((2 : ℝ) • innerSL ℝ w)))).smulRight w) ξ = 0 := hξ
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul] at h1
      rw [← h1]; congr 1; congr 1; field_simp [hq0.ne']
    have hdot : ⟪(lam + mu / q) • ξ + (-(mu / q ^ 3) * ⟪w, ξ⟫) • w, ξ⟫ = 0 := by rw [hval, inner_zero_left]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hdot
    have hcs : ⟪w, ξ⟫ ^ 2 ≤ ‖w‖ ^ 2 * ‖ξ‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm w ξ
      have h2 := mul_le_mul h1 h1 (abs_nonneg _) (mul_nonneg (norm_nonneg w) (norm_nonneg ξ))
      have hsq : |⟪w, ξ⟫| * |⟪w, ξ⟫| = ⟪w, ξ⟫ ^ 2 := by rw [← sq, sq_abs]
      nlinarith only [h2, hsq]
    have hcoeff_pos : 0 < lam + mu / q ^ 3 := by
      rcases lt_or_eq_of_le hlam with hlp | hl0
      · exact add_pos_of_pos_of_nonneg hlp (by positivity)
      · have hmp : 0 < mu := by linarith
        exact add_pos_of_nonneg_of_pos hlam (by positivity)
    have hstep : (lam + mu / q ^ 3) * ‖ξ‖ ^ 2 ≤ 0 := by
      have hmul : (mu / q ^ 3) * ⟪w, ξ⟫ ^ 2 ≤ (mu / q ^ 3) * (‖w‖ ^ 2 * ‖ξ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (by positivity)
      have hident : (lam + mu / q) * ‖ξ‖ ^ 2 - (mu / q ^ 3) * (‖w‖ ^ 2 * ‖ξ‖ ^ 2) =
          (lam + mu / q ^ 3) * ‖ξ‖ ^ 2 := by
        have hq3 : mu / q - mu * ‖w‖ ^ 2 / q ^ 3 = mu / q ^ 3 := by
          field_simp [hq0.ne']; nlinarith [hq2]
        calc (lam + mu / q) * ‖ξ‖ ^ 2 - (mu / q ^ 3) * (‖w‖ ^ 2 * ‖ξ‖ ^ 2)
            = (lam + (mu / q - mu * ‖w‖ ^ 2 / q ^ 3)) * ‖ξ‖ ^ 2 := by ring
          _ = (lam + mu / q ^ 3) * ‖ξ‖ ^ 2 := by rw [hq3]
      nlinarith only [hdot, hmul, hident]
    have hξ0 : ‖ξ‖ ^ 2 = 0 := by nlinarith only [hstep, hcoeff_pos, sq_nonneg ‖ξ‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hξ0)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- **Multi-Ball Global Normal-Fiber Squash (`step1_cap_localNormalSquash`)**:
Squashes `C`'s normal fibers on each ball `‖u - c k‖ ≤ (4/3) * r k` so that for EVERY `w ∈ Euc2`,
`C_sq.disc.extMap (u, w) = C.disc.extMap (u, w')` with `‖w'‖ < ρ`, while preserving `core`,
`range ⊆`, `open ⊆`, and `extMap` outside `6 * r k`. -/
theorem step1_cap_localNormalSquash
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {m : ℕ} (c : Fin m → Euc2) (r : Fin m → ℝ) (ρ : ℝ)
    (hr0 : ∀ k, 0 < r k) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hc_in : ∀ k, ‖c k‖ + 6 * r k < 1)
    (hc_disj : Pairwise fun k₁ k₂ => 6 * r k₁ + 6 * r k₂ < ‖c k₁ - c k₂‖) :
    ∃ C_sq : SmoothCap4D b,
      (∀ x : ClosedD2, C_sq.disc.core x = C.disc.core x) ∧
      Set.range C_sq.disc.framing ⊆ Set.range C.disc.framing ∧
      C_sq.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ (k : Fin m) (u w : Euc2), ‖u - c k‖ ≤ (4 / 3 : ℝ) * r k →
        ∃ w' : Euc2, ‖w'‖ < ρ ∧ (w = 0 → w' = 0) ∧
          C_sq.disc.extMap (euc2ProdToEuc4 (u, w)) = C.disc.extMap (euc2ProdToEuc4 (u, w'))) ∧
      (∀ (u w : Euc2), (∀ k : Fin m, 6 * r k ≤ ‖u - c k‖) →
        C_sq.disc.extMap (euc2ProdToEuc4 (u, w)) = C.disc.extMap (euc2ProdToEuc4 (u, w))) := by
  let β : Euc2 → ℝ := fun u => ∑ k : Fin m, boxBump2D (c k) (8 * r k) u
  have hβ_cd : ContDiff ℝ ∞ β := ContDiff.sum fun k _ => contDiff_boxBump2D (c k) (8 * r k)
  have hball_disj : ∀ {k₁ k₂ : Fin m}, k₁ ≠ k₂ → ∀ u : Euc2,
      u ∈ Metric.ball (c k₁) (6 * r k₁) → u ∉ Metric.ball (c k₂) (6 * r k₂) := fun {k₁ k₂} hne u h1 h2 => by
    rw [Metric.mem_ball, dist_eq_norm] at h1 h2
    have htri := norm_add_le (c k₁ - u) (u - c k₂)
    rw [show c k₁ - u + (u - c k₂) = c k₁ - c k₂ by abel, norm_sub_rev (c k₁) u] at htri
    linarith [hc_disj hne]
  have hbox_zero : ∀ (k : Fin m) (u : Euc2), 6 * r k ≤ ‖u - c k‖ → boxBump2D (c k) (8 * r k) u = 0 := fun k u hu =>
    boxBump2D_eq_zero_outside (by linarith [hr0 k]) (by rw [Metric.mem_ball, dist_eq_norm]; linarith [hr0 k])
  have hβ_bounds : ∀ u : Euc2, 0 ≤ β u ∧ β u ≤ 1 := fun u => by
    by_cases hEx : ∃ k : Fin m, u ∈ Metric.ball (c k) (6 * r k)
    · obtain ⟨k, hk⟩ := hEx
      have hsum : β u = boxBump2D (c k) (8 * r k) u :=
        Finset.sum_eq_single k (fun j _ hjk => by
          have hnot := hball_disj hjk.symm u hk
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
          exact hbox_zero j u hnot) (fun h => absurd (Finset.mem_univ k) h)
      rw [hsum]; exact boxBump2D_bounds (c k) (8 * r k) u
    · push Not at hEx
      have hsum : β u = 0 := Finset.sum_eq_zero fun j _ => by
        have hnot := hEx j; rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot; exact hbox_zero j u hnot
      rw [hsum]; exact ⟨le_rfl, zero_le_one⟩
  have hβ_one : ∀ (k : Fin m) (u : Euc2), ‖u - c k‖ ≤ (4 / 3 : ℝ) * r k → β u = 1 := fun k u hu => by
    have hk_ball : u ∈ Metric.ball (c k) (6 * r k) := by rw [Metric.mem_ball, dist_eq_norm]; linarith [hr0 k]
    have hsum : β u = boxBump2D (c k) (8 * r k) u :=
      Finset.sum_eq_single k (fun j _ hjk => by
        have hnot := hball_disj hjk.symm u hk_ball
        rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
        exact hbox_zero j u hnot) (fun h => absurd (Finset.mem_univ k) h)
    rw [hsum]; exact boxBump2D_eq_one_on_core (by linarith [hr0 k]) (by linarith)
  have hβ_out : ∀ u : Euc2, (∀ k : Fin m, 6 * r k ≤ ‖u - c k‖) → β u = 0 := fun u hu =>
    Finset.sum_eq_zero fun k _ => hbox_zero k u (hu k)
  have hβ_bdy : ∀ u : Euc2, ‖u‖ = 1 → β u = 0 := fun u hu =>
    hβ_out u fun k => by have h := norm_sub_norm_le u (c k); rw [hu] at h; linarith [hc_in k]
  let G : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, step1_squashScalar β ρ (euc4ToEuc2Prod z).1 (euc4ToEuc2Prod z).2 • (euc4ToEuc2Prod z).2)
  have hG_cd : ContDiff ℝ ∞ G :=
    contDiff_euc2ProdToEuc4.comp ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).prodMk
      (step1_contDiff_smulEuc2_cp.comp ((step1_contDiff_squashScalar hβ_cd ρ).prodMk (contDiff_snd.comp contDiff_euc4ToEuc2Prod))))
  have hG_sc_le1 : ∀ u w : Euc2, 0 < step1_squashScalar β ρ u w ∧ step1_squashScalar β ρ u w ≤ 1 := fun u w => by
    have hb := hβ_bounds u
    have hq1 : 1 ≤ Real.sqrt (1 + ‖w‖ ^ 2) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + ‖w‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [norm_nonneg w])
    have hq0 : 0 < Real.sqrt (1 + ‖w‖ ^ 2) := by linarith
    have hdiv_le1 : ρ / Real.sqrt (1 + ‖w‖ ^ 2) ≤ 1 := (div_le_one hq0).mpr (hρ1.trans hq1)
    have hdiv_pos : 0 < ρ / Real.sqrt (1 + ‖w‖ ^ 2) := div_pos hρ0 hq0
    unfold step1_squashScalar
    refine ⟨?_, ?_⟩
    · have : 0 < (1 - β u) + β u * (ρ / Real.sqrt (1 + ‖w‖ ^ 2)) := by
        rcases eq_or_lt_of_le hb.1 with h0 | hpos
        · rw [← h0]; linarith
        · nlinarith only [hb.1, hb.2, hpos, hdiv_pos]
      rwa [mul_div_assoc]
    · have : (1 - β u) + β u * (ρ / Real.sqrt (1 + ‖w‖ ^ 2)) ≤ 1 := by nlinarith only [hb.1, hb.2, hdiv_le1]
      rwa [mul_div_assoc]
  have hG_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ G z) := fun z => by
    have hinj : Function.Injective (fderiv ℝ G z) := by
      rw [injective_iff_map_eq_zero]; intro ξ hξ
      have h1 : fderiv ℝ (fun x => (euc4ToEuc2Prod (G x)).1) z ξ = 0 := by
        have hEq : (fun x => (euc4ToEuc2Prod (G x)).1) = euc4FstCLM ∘ G := rfl
        rw [hEq, fderiv_comp z euc4FstCLM.differentiableAt (hG_cd.differentiable (by simp) z),
          ContinuousLinearMap.comp_apply, hξ, map_zero]
      have hfst_id : (fun x => (euc4ToEuc2Prod (G x)).1) = euc4FstCLM := funext fun x => by
        simp [G, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hfst_id, euc4FstCLM.fderiv] at h1
      have hξ1 : (euc4ToEuc2Prod ξ).1 = 0 := h1
      let u := (euc4ToEuc2Prod z).1
      let w := (euc4ToEuc2Prod z).2
      let fib : Euc2 → Euc2 := fun v => ((1 - β u) + (β u * ρ) / Real.sqrt (1 + ‖v‖ ^ 2)) • v
      have hfib_eq : (fun v : Euc2 => (euc4ToEuc2Prod (G (euc2ProdToEuc4 (u, v)))).2) = fib := funext fun v => by
        simp [G, fib, step1_squashScalar, euc4ToEuc2Prod_euc2ProdToEuc4]
      let emb : Euc2 → Euc4 := fun v => euc2ProdToEuc4 (u, v)
      have hemb_d : HasFDerivAt emb (euc2ProdToEuc4CLM.comp ((0 : Euc2 →L[ℝ] Euc2).prod (ContinuousLinearMap.id ℝ Euc2))) w :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp w ((hasFDerivAt_const u w).prodMk (hasFDerivAt_id w))
      have hemb_w : emb w = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      have hcomp_d : HasFDerivAt fib (euc4SndCLM.comp ((fderiv ℝ G z).comp
          (euc2ProdToEuc4CLM.comp ((0 : Euc2 →L[ℝ] Euc2).prod (ContinuousLinearMap.id ℝ Euc2))))) w := by
        have hg := (hG_cd.differentiable (by simp) z).hasFDerivAt
        have hg' : HasFDerivAt G (fderiv ℝ G z) (emb w) := by rwa [hemb_w]
        have hcomp : HasFDerivAt (euc4SndCLM ∘ G ∘ emb)
            (euc4SndCLM.comp ((fderiv ℝ G z).comp
              (euc2ProdToEuc4CLM.comp ((0 : Euc2 →L[ℝ] Euc2).prod (ContinuousLinearMap.id ℝ Euc2))))) w :=
          euc4SndCLM.hasFDerivAt.comp w (hg'.comp w hemb_d)
        rwa [show euc4SndCLM ∘ G ∘ emb = fib from hfib_eq] at hcomp
      have hξ_emb : euc2ProdToEuc4CLM ((0 : Euc2 →L[ℝ] Euc2).prod (ContinuousLinearMap.id ℝ Euc2) (euc4ToEuc2Prod ξ).2) = ξ := by
        change euc2ProdToEuc4 (0, (euc4ToEuc2Prod ξ).2) = ξ
        rw [← hξ1, euc2ProdToEuc4_euc4ToEuc2Prod]
      have hfib0 : fderiv ℝ fib w (euc4ToEuc2Prod ξ).2 = 0 := by
        rw [hcomp_d.fderiv]
        simp only [ContinuousLinearMap.comp_apply]
        change euc4SndCLM (fderiv ℝ G z (euc2ProdToEuc4CLM ((0 : Euc2 →L[ℝ] Euc2).prod (ContinuousLinearMap.id ℝ Euc2) (euc4ToEuc2Prod ξ).2))) = 0
        rw [hξ_emb, hξ, map_zero]
      have hb := hβ_bounds u
      have hpos : 0 < (1 - β u) + β u * ρ := by
        rcases eq_or_lt_of_le hb.1 with h0 | hp
        · rw [← h0]; linarith
        · nlinarith only [hb.1, hb.2, hp, hρ0]
      have hfb := step1_squashFiber_bij_fderiv (by linarith [hb.2]) (mul_nonneg hb.1 hρ0.le) hpos w
      have hξ2 : (euc4ToEuc2Prod ξ).2 = 0 := hfb.1 (by rw [hfib0, map_zero])
      have h0p : euc4ToEuc2Prod ξ = (0, 0) := Prod.ext hξ1 hξ2
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod ξ, h0p]
      exact euc2ProdToEuc4CLM.map_zero
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hG_map_handle : ∀ p : StandardHandle, ∃ q : StandardHandle,
      q.1 = p.1 ∧ ((p.2 : Euc2) = 0 → (q.2 : Euc2) = 0) ∧ handleToEuc4 q = G (handleToEuc4 p) := fun p => by
    let s := step1_squashScalar β ρ p.1.1 p.2.1
    have hs := hG_sc_le1 p.1.1 p.2.1
    have hnorm : ‖s • p.2.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]; nlinarith [hs.2, mem_closedBall_zero_iff.mp p.2.2]
    refine ⟨(p.1, ⟨s • p.2.1, mem_closedBall_zero_iff.mpr hnorm⟩), rfl, fun h0 => by simp [h0], ?_⟩
    simp [handleToEuc4, G, s]
  let F : Euc4 → M := C.disc.extMap ∘ G
  have hF_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F := C.disc.contMDiff_extMap.comp hG_cd.contMDiff
  have hF_bij : ∀ p : StandardHandle, Function.Bijective (fderiv ℝ (chartAt Euc4 (F (handleToEuc4 p)) ∘ F) (handleToEuc4 p)) := fun p => by
    obtain ⟨q, _, _, hq⟩ := hG_map_handle p
    have hC_cd : ContDiffAt ℝ ∞ (chartAt Euc4 (C.disc.extMap (handleToEuc4 q)) ∘ C.disc.extMap) (handleToEuc4 q) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := C.disc.extMap (handleToEuc4 q))).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            C.disc.contMDiff_extMap.contMDiffAt)
    have hEq : (chartAt Euc4 (F (handleToEuc4 p)) ∘ F) =
        (chartAt Euc4 (C.disc.extMap (handleToEuc4 q)) ∘ C.disc.extMap) ∘ G := by
      funext z; change chartAt Euc4 (C.disc.extMap (G (handleToEuc4 p))) (C.disc.extMap (G z)) = _; rw [← hq]; rfl
    rw [hEq, fderiv_comp (handleToEuc4 p) (hq ▸ hC_cd.differentiableAt (by simp)) (hG_cd.differentiable (by simp) _), ← hq]
    exact (C.bij_fderiv q).comp (hG_bij (handleToEuc4 p))
  have hF_loc_inj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p, Set.InjOn (fun q : StandardHandle => F (handleToEuc4 q)) U := fun p => by
    obtain ⟨q, _, _, hq⟩ := hG_map_handle p
    obtain ⟨U₀, hU₀_open, hU₀_sub, hU₀_bij⟩ := C.exists_open_bij_fderiv
    obtain ⟨W, _, hWo, hpW, _, hWinj, _, _, _, _⟩ :=
      exists_open_diffeo_of_compact_injOn isOpen_univ isCompact_singleton (subset_univ _)
        hG_cd.contMDiff.contMDiffOn (fun z _ => by simpa using hG_bij z) (injOn_singleton G (handleToEuc4 p))
    obtain ⟨V, _, hVo, hqV, _, hVinj, _, _, _, _⟩ :=
      exists_open_diffeo_of_compact_injOn hU₀_open isCompact_singleton
        (singleton_subset_iff.mpr (hU₀_sub ⟨by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.1.2,
          by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp q.2.2⟩))
        C.disc.contMDiff_extMap.contMDiffOn hU₀_bij (injOn_singleton C.disc.extMap (handleToEuc4 q))
    let U_euc : Set Euc4 := W ∩ G ⁻¹' V
    have hUeuc_open : IsOpen U_euc := hWo.inter (hVo.preimage hG_cd.continuous)
    refine ⟨handleToEuc4 ⁻¹' U_euc, (hUeuc_open.preimage isEmbedding_handleToEuc4.continuous).mem_nhds
      ⟨hpW rfl, by change G (handleToEuc4 p) ∈ V; rw [← hq]; exact hqV rfl⟩, ?_⟩
    intro p₁ hp₁ p₂ hp₂ hEq
    exact isEmbedding_handleToEuc4.injective (hWinj hp₁.1 hp₂.1 (hVinj hp₁.2 hp₂.2 hEq))
  let disc' : CInfFramedDisc b :=
    { framing := ⟨fun p => F (handleToEuc4 p), hF_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun p => by
        change C.disc.extMap (G (handleToEuc4 p.1)) = b.map p
        have hb0 : β p.1.1.1 = 0 := hβ_bdy p.1.1.1 (mem_sphere_zero_iff_norm.mp p.2)
        have hGp : G (handleToEuc4 p.1) = handleToEuc4 p.1 := by simp [G, step1_squashScalar, hb0, handleToEuc4]
        rw [hGp, C.disc.extMap_eq, C.disc.agrees_boundary p]
      disjoint_K := by
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
        obtain ⟨q, _, _, hq⟩ := hG_map_handle p
        exact Set.disjoint_left.mp C.disc.disjoint_K ⟨q, by change C.disc.framing q = F (handleToEuc4 p); rw [← C.disc.extMap_eq, hq]; rfl⟩ hK
      locally_injective := hF_loc_inj
      extMap := F
      contMDiff_extMap := hF_cd
      extMap_eq := fun _ => rfl }
  let C_sq : SmoothCap4D b :=
    { disc := disc'
      bij_fderiv := hF_bij
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hb
        obtain ⟨q, hq1, _, hq⟩ := hG_map_handle p
        exact Set.disjoint_left.mp C.open_disj_bdy
          ⟨q, by change (q.1 : Euc2) ∈ OpenD2; rw [hq1]; exact hp,
            by change C.disc.framing q = F (handleToEuc4 p); rw [← C.disc.extMap_eq, hq]; rfl⟩ hb }
  refine ⟨C_sq, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change C.disc.extMap (G (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩))) = C.disc.core x
    have hG0 : G (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) = handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      simp [G, handleToEuc4]
    rw [hG0, C.disc.extMap_eq]; rfl
  · rintro _ ⟨p, rfl⟩
    obtain ⟨q, _, _, hq⟩ := hG_map_handle p
    exact ⟨q, by change C.disc.framing q = F (handleToEuc4 p); rw [← C.disc.extMap_eq, hq]; rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq1, _, hq⟩ := hG_map_handle p
    exact ⟨q, by change (q.1 : Euc2) ∈ OpenD2; rw [hq1]; exact hp,
      by change C.disc.framing q = F (handleToEuc4 p); rw [← C.disc.extMap_eq, hq]; rfl⟩
  · intro k u w hu
    have h1 : β u = 1 := hβ_one k u hu
    let w' : Euc2 := (ρ / Real.sqrt (1 + ‖w‖ ^ 2)) • w
    refine ⟨w', ?_, fun hw0 => by simp [w', hw0], ?_⟩
    · dsimp [w']
      have hq0 : 0 < Real.sqrt (1 + ‖w‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hρ0 hq0), div_mul_eq_mul_div, div_lt_iff₀ hq0]
      have hlt : ‖w‖ < Real.sqrt (1 + ‖w‖ ^ 2) := by
        have hsq : ‖w‖ ^ 2 < 1 + ‖w‖ ^ 2 := by linarith
        calc ‖w‖ = Real.sqrt (‖w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg w)).symm
          _ < Real.sqrt (1 + ‖w‖ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      exact mul_lt_mul_of_pos_left hlt hρ0
    · change C.disc.extMap (G (euc2ProdToEuc4 (u, w))) = _
      simp [G, step1_squashScalar, h1, w']
  · intro u w hu
    have h0 : β u = 0 := hβ_out u hu
    change C.disc.extMap (G (euc2ProdToEuc4 (u, w))) = _
    simp [G, step1_squashScalar, h0]

/-- **Multi-Ball Local Diffeomorphism Replacement (`step1_cap_localDiffeoReplace`)**:
Replaces `C.disc.extMap` by `Φ k ∘ C.disc.extMap` inside `m` pairwise-disjoint open balls
`ball (c k) (r k) ⊆ OpenD2` whenever `Φ k` fixes `C.disc.extMap` identically on the outer collar
`r k / 2 ≤ ‖u - c k‖ ≤ r k` (for all `w ∈ Euc2`), producing a valid `SmoothCap4D b`. -/
theorem step1_cap_localDiffeoReplace
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {m : ℕ} (c : Fin m → Euc2) (r : Fin m → ℝ) (Φ : Fin m → SmoothDiffeo4D M)
    (hr0 : ∀ k, 0 < r k)
    (hc_in : ∀ k, Metric.closedBall (c k) (r k) ⊆ OpenD2)
    (hc_pw : Pairwise fun k₁ k₂ => Disjoint (Metric.closedBall (c k₁) (r k₁)) (Metric.closedBall (c k₂) (r k₂)))
    (hFixCollar : ∀ (k : Fin m) (z : Euc4),
      r k / 2 ≤ ‖(euc4ToEuc2Prod z).1 - c k‖ → ‖(euc4ToEuc2Prod z).1 - c k‖ ≤ r k →
      Φ k (C.disc.extMap z) = C.disc.extMap z)
    (hAvoidK : ∀ (k : Fin m) (p : StandardHandle), ‖(p.1 : Euc2) - c k‖ < r k →
      Φ k (C.disc.framing p) ∉ K)
    (hAvoidBdy : ∀ (k : Fin m) (p : StandardHandle), ‖(p.1 : Euc2) - c k‖ < r k →
      Φ k (C.disc.framing p) ∉ Set.range b.map) :
    ∃ C' : SmoothCap4D b,
      (∀ (k : Fin m) (z : Euc4), (euc4ToEuc2Prod z).1 ∈ Metric.ball (c k) (r k) →
        C'.disc.extMap z = Φ k (C.disc.extMap z)) ∧
      (∀ z : Euc4, (∀ k : Fin m, (euc4ToEuc2Prod z).1 ∉ Metric.ball (c k) (r k)) →
        C'.disc.extMap z = C.disc.extMap z) := by
  classical
  let F : Euc4 → M := fun z =>
    if h : ∃ k : Fin m, (euc4ToEuc2Prod z).1 ∈ Metric.ball (c k) (r k) then
      Φ h.choose (C.disc.extMap z)
    else
      C.disc.extMap z
  have hF_in : ∀ (k : Fin m) (z : Euc4), (euc4ToEuc2Prod z).1 ∈ Metric.ball (c k) (r k) →
      F z = Φ k (C.disc.extMap z) := fun k z hz => by
    have hEx : ∃ j : Fin m, (euc4ToEuc2Prod z).1 ∈ Metric.ball (c j) (r j) := ⟨k, hz⟩
    dsimp only [F]; rw [dite_eq_left hEx]
    have hEq : hEx.choose = k := by
      by_contra hne
      exact Set.disjoint_left.mp (hc_pw hne) (Metric.ball_subset_closedBall hEx.choose_spec)
        (Metric.ball_subset_closedBall hz)
    rw [hEq]
  have hF_out : ∀ z : Euc4, (∀ k : Fin m, (euc4ToEuc2Prod z).1 ∉ Metric.ball (c k) (r k)) →
      F z = C.disc.extMap z := fun z hz => by
    dsimp only [F]; rw [dite_eq_right (by push Not; exact hz)]
  have hF_ev_in : ∀ (k : Fin m) (z : Euc4), (euc4ToEuc2Prod z).1 ∈ Metric.ball (c k) (r k) →
      F =ᶠ[𝓝 z] (fun w => Φ k (C.disc.extMap w)) := fun k z hz => by
    have ho : IsOpen {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ Metric.ball (c k) (r k)} :=
      Metric.isOpen_ball.preimage euc4FstCLM.continuous
    filter_upwards [ho.mem_nhds hz] with w hw; exact hF_in k w hw
  have hF_ev_out : ∀ z : Euc4, (∀ k : Fin m, 3 * r k / 4 < ‖(euc4ToEuc2Prod z).1 - c k‖) →
      F =ᶠ[𝓝 z] C.disc.extMap := fun z hz => by
    have ho : IsOpen {w : Euc4 | ∀ k : Fin m, r k / 2 < ‖(euc4ToEuc2Prod w).1 - c k‖} := by
      rw [show {w : Euc4 | ∀ k : Fin m, r k / 2 < ‖(euc4ToEuc2Prod w).1 - c k‖} =
          ⋂ k : Fin m, {w : Euc4 | r k / 2 < ‖(euc4ToEuc2Prod w).1 - c k‖} by ext w; simp]
      exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm
    filter_upwards [ho.mem_nhds fun k => by linarith [hr0 k, hz k]] with w hw
    by_cases hEx : ∃ k : Fin m, (euc4ToEuc2Prod w).1 ∈ Metric.ball (c k) (r k)
    · obtain ⟨k, hk⟩ := hEx
      rw [hF_in k w hk]
      rw [Metric.mem_ball, dist_eq_norm] at hk
      exact hFixCollar k w (hw k).le hk.le
    · push Not at hEx; exact hF_out w hEx
  have hF_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F := fun z => by
    by_cases hEx : ∃ k : Fin m, (euc4ToEuc2Prod z).1 ∈ Metric.ball (c k) (r k)
    · obtain ⟨k, hk⟩ := hEx
      exact ((Φ k).contMDiff_fwd.comp C.disc.contMDiff_extMap).contMDiffAt.congr_of_eventuallyEq (hF_ev_in k z hk)
    · push Not at hEx
      exact C.disc.contMDiff_extMap.contMDiffAt.congr_of_eventuallyEq
        (hF_ev_out z fun k => by have h := hEx k; rw [Metric.mem_ball, dist_eq_norm, not_lt] at h; linarith [hr0 k])
  have hF_bij : ∀ p : StandardHandle, Function.Bijective (fderiv ℝ (chartAt Euc4 (F (handleToEuc4 p)) ∘ F) (handleToEuc4 p)) := fun p => by
    by_cases hEx : ∃ k : Fin m, (p.1 : Euc2) ∈ Metric.ball (c k) (r k)
    · obtain ⟨k, hk⟩ := hEx
      have hk4 : (euc4ToEuc2Prod (handleToEuc4 p)).1 ∈ Metric.ball (c k) (r k) := by simpa [handleToEuc4] using hk
      have hEv : (chartAt Euc4 (F (handleToEuc4 p)) ∘ F) =ᶠ[𝓝 (handleToEuc4 p)]
          ((chartAt Euc4 (Φ k (C.disc.extMap (handleToEuc4 p))) ∘ Φ k) ∘ C.disc.extMap) := by
        filter_upwards [hF_ev_in k (handleToEuc4 p) hk4] with w hw
        change chartAt Euc4 (F (handleToEuc4 p)) (F w) = _
        rw [hF_in k (handleToEuc4 p) hk4, hw]; rfl
      rw [hEv.fderiv_eq]
      let chC := chartAt Euc4 (C.disc.extMap (handleToEuc4 p))
      let chΦ := chartAt Euc4 (Φ k (C.disc.extMap (handleToEuc4 p)))
      have hEv2 : ((chΦ ∘ Φ k) ∘ C.disc.extMap) =ᶠ[𝓝 (handleToEuc4 p)]
          ((chΦ ∘ Φ k ∘ chC.symm) ∘ (chC ∘ C.disc.extMap)) := by
        filter_upwards [(chC.open_source.preimage C.disc.contMDiff_extMap.continuous).mem_nhds (mem_chart_source Euc4 _)] with w hw
        change chΦ (Φ k (C.disc.extMap w)) = chΦ (Φ k (chC.symm (chC (C.disc.extMap w))))
        rw [chC.left_inv hw]
      rw [hEv2.fderiv_eq]
      have hΦ_bij : Function.Bijective (fderiv ℝ (chΦ ∘ Φ k ∘ chC.symm) (chC (C.disc.extMap (handleToEuc4 p)))) := by
        have hf : ContDiffAt ℝ ∞ (chΦ ∘ Φ k ∘ chC.symm) (chC (C.disc.extMap (handleToEuc4 p))) := by
          have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chΦ ∘ Φ k) (C.disc.extMap (handleToEuc4 p)) :=
            ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ k (C.disc.extMap (handleToEuc4 p)))).contMDiffAt
              (chΦ.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ (Φ k).contMDiff_fwd.contMDiffAt
          have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chC.symm (chC (C.disc.extMap (handleToEuc4 p))) :=
            (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := C.disc.extMap (handleToEuc4 p))).contMDiffAt
              (chC.open_target.mem_nhds (mem_chart_target Euc4 _))
          rw [← chC.left_inv (mem_chart_source Euc4 _)] at h1
          exact contMDiffAt_iff_contDiffAt.mp (h1.comp _ h2)
        have hg : ContDiffAt ℝ ∞ (chC ∘ (Φ k).symm ∘ chΦ.symm) (chΦ (Φ k (C.disc.extMap (handleToEuc4 p)))) := by
          have hsym_eq : (Φ k).symm (Φ k (C.disc.extMap (handleToEuc4 p))) = C.disc.extMap (handleToEuc4 p) :=
            (Φ k).toHomeomorph.symm_apply_apply _
          have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chC ∘ (Φ k).symm) (Φ k (C.disc.extMap (handleToEuc4 p))) :=
            ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := C.disc.extMap (handleToEuc4 p))).contMDiffAt
              (chC.open_source.mem_nhds (by rw [hsym_eq]; exact mem_chart_source Euc4 _))).comp _
                (Φ k).contMDiff_bwd.contMDiffAt
          have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chΦ.symm (chΦ (Φ k (C.disc.extMap (handleToEuc4 p)))) :=
            (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := Φ k (C.disc.extMap (handleToEuc4 p)))).contMDiffAt
              (chΦ.open_target.mem_nhds (mem_chart_target Euc4 _))
          rw [← chΦ.left_inv (mem_chart_source Euc4 _)] at h1
          exact contMDiffAt_iff_contDiffAt.mp (h1.comp _ h2)
        have hcomp_id : ((chC ∘ (Φ k).symm ∘ chΦ.symm) ∘ (chΦ ∘ Φ k ∘ chC.symm)) =ᶠ[𝓝 (chC (C.disc.extMap (handleToEuc4 p)))] id := by
          have ho : IsOpen (chC.target ∩ chC.symm ⁻¹' ((Φ k) ⁻¹' chΦ.source)) :=
            chC.continuousOn_symm.isOpen_inter_preimage chC.open_target (chΦ.open_source.preimage (Φ k).contMDiff_fwd.continuous)
          have hmem : chC (C.disc.extMap (handleToEuc4 p)) ∈ chC.target ∩ chC.symm ⁻¹' ((Φ k) ⁻¹' chΦ.source) :=
            ⟨mem_chart_target Euc4 _, by
              change Φ k (chC.symm (chC (C.disc.extMap (handleToEuc4 p)))) ∈ chΦ.source
              rw [chC.left_inv (mem_chart_source Euc4 _)]; exact mem_chart_source Euc4 _⟩
          filter_upwards [ho.mem_nhds hmem] with y hy
          change chC ((Φ k).symm (chΦ.symm (chΦ (Φ k (chC.symm y))))) = y
          rw [chΦ.left_inv hy.2]
          have hsym_y : (Φ k).symm (Φ k (chC.symm y)) = chC.symm y := (Φ k).toHomeomorph.symm_apply_apply _
          rw [hsym_y, chC.right_inv hy.1]
        have hfd_id : (fderiv ℝ (chC ∘ (Φ k).symm ∘ chΦ.symm) (chΦ (Φ k (C.disc.extMap (handleToEuc4 p))))).comp
            (fderiv ℝ (chΦ ∘ Φ k ∘ chC.symm) (chC (C.disc.extMap (handleToEuc4 p)))) = ContinuousLinearMap.id ℝ Euc4 := by
          have h0 : (chΦ ∘ Φ k ∘ chC.symm) (chC (C.disc.extMap (handleToEuc4 p))) = chΦ (Φ k (C.disc.extMap (handleToEuc4 p))) := by
            change chΦ (Φ k (chC.symm (chC (C.disc.extMap (handleToEuc4 p))))) = _; rw [chC.left_inv (mem_chart_source Euc4 _)]
          rw [← h0, ← fderiv_comp _ (h0 ▸ hg.differentiableAt (by simp)) (hf.differentiableAt (by simp)), hcomp_id.fderiv_eq, fderiv_id]
        have hinj : Function.Injective (fderiv ℝ (chΦ ∘ Φ k ∘ chC.symm) (chC (C.disc.extMap (handleToEuc4 p)))) := fun a c hac => by
          have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hfd_id
          have hc := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L c) hfd_id
          calc a = _ := by simpa using ha.symm
            _ = _ := by rw [hac]
            _ = c := by simpa using hc
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      have h1d : DifferentiableAt ℝ (chΦ ∘ Φ k ∘ chC.symm) (chC (C.disc.extMap (handleToEuc4 p))) := by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chΦ ∘ Φ k) (C.disc.extMap (handleToEuc4 p)) :=
          ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ k (C.disc.extMap (handleToEuc4 p)))).contMDiffAt
            (chΦ.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ (Φ k).contMDiff_fwd.contMDiffAt
        have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chC.symm (chC (C.disc.extMap (handleToEuc4 p))) :=
          (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := C.disc.extMap (handleToEuc4 p))).contMDiffAt
            (chC.open_target.mem_nhds (mem_chart_target Euc4 _))
        rw [← chC.left_inv (mem_chart_source Euc4 _)] at h1
        exact (contMDiffAt_iff_contDiffAt.mp (h1.comp _ h2)).differentiableAt (by simp)
      have h2d : DifferentiableAt ℝ (chC ∘ C.disc.extMap) (handleToEuc4 p) :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := C.disc.extMap (handleToEuc4 p))).contMDiffAt
            (chC.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      rw [fderiv_comp (handleToEuc4 p) h1d h2d]
      exact hΦ_bij.comp (C.bij_fderiv p)
    · push Not at hEx
      have hEv : (chartAt Euc4 (F (handleToEuc4 p)) ∘ F) =ᶠ[𝓝 (handleToEuc4 p)]
          (chartAt Euc4 (C.disc.extMap (handleToEuc4 p)) ∘ C.disc.extMap) := by
        have h4 : ∀ k : Fin m, 3 * r k / 4 < ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - c k‖ := fun k => by
          have h := hEx k; rw [Metric.mem_ball, dist_eq_norm, not_lt] at h; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hr0 k]
        filter_upwards [hF_ev_out (handleToEuc4 p) h4] with w hw
        change chartAt Euc4 (F (handleToEuc4 p)) (F w) = _
        rw [hF_out (handleToEuc4 p) (by simpa [handleToEuc4] using hEx), hw]; rfl
      rw [hEv.fderiv_eq]; exact C.bij_fderiv p
  have hF_loc_inj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p, Set.InjOn (fun q : StandardHandle => F (handleToEuc4 q)) U := fun p => by
    obtain ⟨U₀, hU₀_mem, hU₀_inj⟩ := C.disc.locally_injective p
    by_cases hEx : ∃ k : Fin m, (p.1 : Euc2) ∈ Metric.ball (c k) (r k)
    · obtain ⟨k, hk⟩ := hEx
      let W : Set StandardHandle := {q | (q.1 : Euc2) ∈ Metric.ball (c k) (r k)}
      have hWo : IsOpen W := Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_fst)
      refine ⟨U₀ ∩ W, Filter.inter_mem hU₀_mem (hWo.mem_nhds hk), fun p₁ hp₁ p₂ hp₂ hEq => ?_⟩
      have h1 : F (handleToEuc4 p₁) = Φ k (C.disc.framing p₁) := by
        rw [hF_in k (handleToEuc4 p₁) (by simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using (show (p₁.1 : Euc2) ∈ Metric.ball (c k) (r k) from hp₁.2)), C.disc.extMap_eq]
      have h2 : F (handleToEuc4 p₂) = Φ k (C.disc.framing p₂) := by
        rw [hF_in k (handleToEuc4 p₂) (by simpa only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using (show (p₂.1 : Euc2) ∈ Metric.ball (c k) (r k) from hp₂.2)), C.disc.extMap_eq]
      change F (handleToEuc4 p₁) = F (handleToEuc4 p₂) at hEq
      rw [h1, h2] at hEq
      exact hU₀_inj hp₁.1 hp₂.1 ((Φ k).injective hEq)
    · push Not at hEx
      have h4 : ∀ k : Fin m, 3 * r k / 4 < ‖(euc4ToEuc2Prod (handleToEuc4 p)).1 - c k‖ := fun k => by
        have h := hEx k; rw [Metric.mem_ball, dist_eq_norm, not_lt] at h; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith [hr0 k]
      have hEv_h : (fun q : StandardHandle => F (handleToEuc4 q)) =ᶠ[𝓝 p] C.disc.framing := by
        have hmem := isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds (hF_ev_out (handleToEuc4 p) h4)
        filter_upwards [hmem] with q hq
        exact (show F (handleToEuc4 q) = C.disc.extMap (handleToEuc4 q) from hq).trans (C.disc.extMap_eq q)
      obtain ⟨V, hV_mem, hV_eq⟩ := Filter.eventually_iff_exists_mem.mp hEv_h
      refine ⟨U₀ ∩ V, Filter.inter_mem hU₀_mem hV_mem, fun p₁ hp₁ p₂ hp₂ hEq => ?_⟩
      rw [hV_eq p₁ hp₁.2, hV_eq p₂ hp₂.2] at hEq
      exact hU₀_inj hp₁.1 hp₂.1 hEq
  let disc' : CInfFramedDisc b :=
    { framing := ⟨fun p => F (handleToEuc4 p), hF_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun p => by
        have hnot : ∀ k : Fin m, (euc4ToEuc2Prod (handleToEuc4 p.1)).1 ∉ Metric.ball (c k) (r k) := fun k hmem => by
          have hopen : (p.1.1 : Euc2) ∈ OpenD2 := hc_in k (Metric.ball_subset_closedBall (by simpa [handleToEuc4] using hmem))
          rw [OpenD2, mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp p.2] at hopen; exact lt_irrefl 1 hopen
        change F (handleToEuc4 p.1) = b.map p
        rw [hF_out _ hnot, C.disc.extMap_eq, C.disc.agrees_boundary p]
      disjoint_K := by
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
        by_cases hEx : ∃ k : Fin m, (p.1 : Euc2) ∈ Metric.ball (c k) (r k)
        · obtain ⟨k, hk⟩ := hEx
          have hEq : F (handleToEuc4 p) = Φ k (C.disc.framing p) := by
            rw [hF_in k _ (by simpa [handleToEuc4] using hk), C.disc.extMap_eq]
          change F (handleToEuc4 p) ∈ K at hK
          rw [hEq] at hK; exact hAvoidK k p (by simpa [Metric.mem_ball, dist_eq_norm] using hk) hK
        · push Not at hEx
          have hEq : F (handleToEuc4 p) = C.disc.framing p := by
            rw [hF_out _ (by simpa [handleToEuc4] using hEx), C.disc.extMap_eq]
          change F (handleToEuc4 p) ∈ K at hK
          rw [hEq] at hK; exact Set.disjoint_left.mp C.disc.disjoint_K ⟨p, rfl⟩ hK
      locally_injective := hF_loc_inj
      extMap := F
      contMDiff_extMap := hF_cd
      extMap_eq := fun _ => rfl }
  let C' : SmoothCap4D b :=
    { disc := disc'
      bij_fderiv := hF_bij
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hb
        by_cases hEx : ∃ k : Fin m, (p.1 : Euc2) ∈ Metric.ball (c k) (r k)
        · obtain ⟨k, hk⟩ := hEx
          have hEq : F (handleToEuc4 p) = Φ k (C.disc.framing p) := by
            rw [hF_in k _ (by simpa [handleToEuc4] using hk), C.disc.extMap_eq]
          change F (handleToEuc4 p) ∈ Set.range b.map at hb
          rw [hEq] at hb; exact hAvoidBdy k p (by simpa [Metric.mem_ball, dist_eq_norm] using hk) hb
        · push Not at hEx
          have hEq : F (handleToEuc4 p) = C.disc.framing p := by
            rw [hF_out _ (by simpa [handleToEuc4] using hEx), C.disc.extMap_eq]
          change F (handleToEuc4 p) ∈ Set.range b.map at hb
          rw [hEq] at hb; exact Set.disjoint_left.mp C.open_disj_bdy ⟨p, hp, rfl⟩ hb }
  exact ⟨C', hF_in, hF_out⟩

end LocalCapSurgery

/-! ## Section 2 — Multi-Arc Disjoint Exit Routing in `ClosedD2` -/

section DisjointExitArcs

lemma step1_exists_disjoint_exit_arcs_D2
    (m : ℕ) (a : Fin m → Euc2) {Bad : Set Euc2} (hBad : Bad.Finite)
    (ha_open : ∀ k, ‖a k‖ < 1) (ha_inj : Function.Injective a) (ha_bad : ∀ k, a k ∉ Bad) :
    ∃ (γ : Fin m → ℝ → Euc2) (t_bdy : Fin m → ℝ),
      (∀ k, ContDiff ℝ ∞ (γ k)) ∧
      (∀ k, Function.Injective (γ k)) ∧
      (∀ k t, deriv (γ k) t ≠ 0) ∧
      (∀ k, γ k 0 = a k) ∧
      (∀ k, 0 < t_bdy k ∧ t_bdy k < 1) ∧
      (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) (t_bdy k), ‖γ k t‖ ≤ 1) ∧
      (∀ k, ∀ δ > 0, ∃ t_ex ∈ Set.Ioo (t_bdy k) (min 1 (t_bdy k + δ)), 1 < ‖γ k t_ex‖) ∧
      (Pairwise fun k₁ k₂ => Disjoint (γ k₁ '' Set.Icc (0 : ℝ) 1) (γ k₂ '' Set.Icc (0 : ℝ) 1)) ∧
      (∀ k, Disjoint (γ k '' Set.Icc (0 : ℝ) 1) Bad) := by
  classical
  let circ : ℝ → Euc2 := fun t => (5 / 4 : ℝ) • rotAngle2D t torusBaseE0
  have hcirc_norm : ∀ t : ℝ, ‖circ t‖ = 5 / 4 := fun t => by
    dsimp [circ]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_rotAngle2D, norm_torusBaseE0, mul_one]
  have hcirc_inj : Set.InjOn circ (Set.Ioo (0 : ℝ) 1) := fun t₁ ht₁ t₂ ht₂ hEq => by
    have hrot : rotAngle2D t₁ torusBaseE0 = rotAngle2D t₂ torusBaseE0 := smul_right_injective Euc2 (by norm_num) hEq
    have hcos : Real.cos t₁ = Real.cos t₂ := by
      have := congrArg (fun u : Euc2 => u 0) hrot; simpa [rotAngle2D, torusBaseE0] using this
    exact Real.injOn_cos ⟨ht₁.1.le, ht₁.2.le.trans (by linarith [Real.two_le_pi])⟩
      ⟨ht₂.1.le, ht₂.2.le.trans (by linarith [Real.two_le_pi])⟩ hcos
  have hGood_inf : (circ '' Set.Ioo (0 : ℝ) 1 \ Bad).Infinite :=
    ((Set.Ioo_infinite zero_lt_one).image hcirc_inj).sdiff hBad
  have hb_ex : ∀ n : ℕ, ∃ f : Fin n → Euc2, Function.Injective f ∧ ∀ i, f i ∈ circ '' Set.Ioo (0 : ℝ) 1 \ Bad := by
    intro n; induction n with
    | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ k ih =>
      obtain ⟨f, hfinj, hfmem⟩ := ih
      obtain ⟨y, hy⟩ := (hGood_inf.sdiff (Set.finite_range f)).nonempty
      refine ⟨Fin.cons y f, ?_, fun i => Fin.cases hy.1 hfmem i⟩
      intro i j hEq
      refine Fin.cases (Fin.cases (fun _ => rfl) (fun j' h => absurd ⟨j', h.symm⟩ hy.2) j)
        (fun i' => Fin.cases (fun h => absurd ⟨i', h⟩ hy.2) (fun j' h => congrArg Fin.succ (hfinj h)) j) i hEq
  obtain ⟨b, hb_inj, hb_mem⟩ := hb_ex m
  have hb_norm : ∀ k, ‖b k‖ = 5 / 4 := fun k => by
    rcases (hb_mem k).1 with ⟨t, _, ht⟩; rw [← ht, hcirc_norm]
  obtain ⟨Φ, ε, K_st, hε0, _, hΦ_cd, hΦ_inv, hΦ_a, hΦ_b, _, _, hK_bad, hK_pw, hStrip⟩ :=
    exists_disjoint_2d_strips_in_ball (R := 3 / 2) (by norm_num) m a b hBad
      (fun k => ⟨mem_ball_zero_iff.mpr ((ha_open k).trans (by norm_num)),
        mem_ball_zero_iff.mpr (by rw [hb_norm k]; norm_num)⟩)
      (fun k => ⟨ha_bad k, (hb_mem k).2⟩)
      (fun k₁ k₂ hEq => by have h1 := ha_open k₁; have h2 := hb_norm k₂; rw [hEq] at h1; linarith)
      (fun k₁ k₂ hne => ⟨fun h => hne (ha_inj h), fun h => hne (hb_inj h)⟩)
  let γ : Fin m → ℝ → Euc2 := fun k t => Φ k (WithLp.toLp 2 ![t, 0])
  have hγ_cd : ∀ k, ContDiff ℝ ∞ (γ k) := fun k => by
    have hline : ContDiff ℝ ∞ (fun t : ℝ => (WithLp.toLp 2 ![t, 0] : Euc2)) := by
      have hpi : ContDiff ℝ ∞ (fun t : ℝ => fun i : Fin 2 => ![t, (0 : ℝ)] i) :=
        contDiff_pi.mpr fun i => by fin_cases i; exact contDiff_id; exact contDiff_const
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi
    exact (hΦ_cd k).comp hline
  have hγ_inj : ∀ k, Function.Injective (γ k) := fun k t₁ t₂ hEq => by
    have h1 := (Φ k).injective hEq
    simpa using congrArg (fun u : Euc2 => u 0) h1
  have hγ_imm : ∀ k t, deriv (γ k) t ≠ 0 := fun k t => by
    let e0 : Euc2 := WithLp.toLp 2 ![1, 0]
    let line : ℝ → Euc2 := fun s => s • e0
    have hline_eq : (fun s : ℝ => (WithLp.toLp 2 ![s, 0] : Euc2)) = line := funext fun s => by
      ext i; fin_cases i <;> simp [line, e0]
    have hline_d : HasDerivAt line e0 t := by simpa [line] using (hasDerivAt_id t).smul_const e0
    have hγ_d : HasDerivAt (γ k) (fderiv ℝ (Φ k) (line t) e0) t := by
      have h1 : γ k = (Φ k) ∘ line := funext fun s => by dsimp [γ]; rw [← hline_eq]
      rw [h1]; exact ((hΦ_cd k).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hline_d
    rw [hγ_d.deriv]; intro h0
    have hcomp_id : (Φ k).symm ∘ (Φ k) = id := funext (Φ k).symm_apply_apply
    have hfd_id : (fderiv ℝ (Φ k).symm (Φ k (line t))).comp (fderiv ℝ (Φ k) (line t)) = ContinuousLinearMap.id ℝ Euc2 := by
      rw [← fderiv_comp _ ((hΦ_inv k).differentiable (by simp) _) ((hΦ_cd k).differentiable (by simp) _), hcomp_id, fderiv_id]
    have he0_0 : e0 = 0 := by
      have h := congrArg (fun L : Euc2 →L[ℝ] Euc2 => L e0) hfd_id
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, h0, map_zero] at h
      exact h.symm
    have := congrArg (fun u : Euc2 => u 0) he0_0; norm_num [e0] at this
  have hγ_sub_K : ∀ k, γ k '' Set.Icc (0 : ℝ) 1 ⊆ K_st k := fun k => by
    rintro _ ⟨t, ht, rfl⟩
    exact hStrip k (WithLp.toLp 2 ![t, 0]) ⟨by simp; linarith [ht.1, hε0], by simp; linarith [ht.2, hε0]⟩
      (by simp; exact hε0.le)
  have htbdy_ex : ∀ k : Fin m, ∃ t_b : ℝ, 0 < t_b ∧ t_b < 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) t_b, ‖γ k t‖ ≤ 1) ∧
      (∀ δ > 0, ∃ t_ex ∈ Set.Ioo t_b (min 1 (t_b + δ)), 1 < ‖γ k t_ex‖) := fun k => by
    let S_gt : Set ℝ := {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧ 1 < ‖γ k t‖}
    have h1_mem : (1 : ℝ) ∈ S_gt := ⟨⟨zero_le_one, le_rfl⟩, by
      have h1 : γ k 1 = b k := hΦ_b k; rw [h1, hb_norm k]; norm_num⟩
    have hS_ne : S_gt.Nonempty := ⟨1, h1_mem⟩
    have hS_bdd : BddBelow S_gt := ⟨0, fun t ht => ht.1.1⟩
    let t_b : ℝ := sInf S_gt
    have hcont : Continuous (fun t => ‖γ k t‖) := (hγ_cd k).continuous.norm
    have htb_pos : 0 < t_b := by
      have hO : IsOpen {t : ℝ | ‖γ k t‖ < 1} := isOpen_lt hcont continuous_const
      obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.mp hO 0 (by change ‖γ k 0‖ < 1; dsimp [γ]; rw [hΦ_a k]; exact ha_open k)
      have hle : min r 1 ≤ t_b := le_csInf hS_ne fun t ht => by
        by_contra hlt; push Not at hlt
        have hd : dist t 0 < r := by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.1]; exact hlt.trans_le (min_le_left _ _)
        linarith [show ‖γ k t‖ < 1 from hr_sub hd, ht.2]
      exact lt_of_lt_of_le (lt_min hr0 zero_lt_one) hle
    have htb_lt1 : t_b < 1 := by
      have hO : IsOpen {t : ℝ | 1 < ‖γ k t‖} := isOpen_lt continuous_const hcont
      obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.mp hO 1 (by change 1 < ‖γ k 1‖; dsimp [γ]; rw [hΦ_b k, hb_norm k]; norm_num)
      let t' := 1 - min (r / 2) (1 / 2)
      have ht'_mem : t' ∈ S_gt := ⟨⟨by linarith [min_le_right (r / 2) (1 / 2 : ℝ)], by linarith [lt_min (half_pos hr0) (by norm_num : (0 : ℝ) < 1 / 2)]⟩,
        hr_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [lt_min (half_pos hr0) (by norm_num : (0 : ℝ) < 1 / 2)])]; linarith [min_le_left (r / 2) (1 / 2 : ℝ)])⟩
      exact (csInf_le hS_bdd ht'_mem).trans_lt (by linarith [lt_min (half_pos hr0) (by norm_num : (0 : ℝ) < 1 / 2)])
    have hle_bdy : ∀ t ∈ Set.Icc (0 : ℝ) t_b, ‖γ k t‖ ≤ 1 := fun t ht => by
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · by_contra hgt; push Not at hgt
        have : t_b ≤ t := csInf_le hS_bdd ⟨⟨ht.1, hlt.le.trans htb_lt1.le⟩, hgt⟩; linarith
      · by_contra hgt; push Not at hgt
        have hO : IsOpen {s : ℝ | 1 < ‖γ k s‖} := isOpen_lt continuous_const hcont
        obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.mp hO t_b hgt
        let t' := t_b - min (r / 2) (t_b / 2)
        have ht'_mem : t' ∈ S_gt := ⟨⟨by linarith [min_le_right (r / 2) (t_b / 2)], by linarith [htb_lt1, lt_min (half_pos hr0) (half_pos htb_pos)]⟩,
          hr_sub (by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [lt_min (half_pos hr0) (half_pos htb_pos)])]; linarith [min_le_left (r / 2) (t_b / 2)])⟩
        have := csInf_le hS_bdd ht'_mem; linarith [lt_min (half_pos hr0) (half_pos htb_pos)]
    refine ⟨t_b, htb_pos, htb_lt1, hle_bdy, fun δ hδ => ?_⟩
    have hlt_tb : t_b < min 1 (t_b + δ) := lt_min htb_lt1 (by linarith)
    obtain ⟨t_ex, htex_mem, htex_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hlt_tb
    have htex_gt : t_b < t_ex := lt_of_le_of_ne (csInf_le hS_bdd htex_mem) fun h => by
      have := hle_bdy t_b ⟨htb_pos.le, le_rfl⟩; rw [h] at this; linarith [htex_mem.2]
    exact ⟨t_ex, ⟨htex_gt, htex_lt⟩, htex_mem.2⟩
  choose t_bdy htb_pos htb_lt1 htb_le htb_ex using htbdy_ex
  exact ⟨γ, t_bdy, hγ_cd, hγ_inj, hγ_imm, hΦ_a, fun k => ⟨htb_pos k, htb_lt1 k⟩, htb_le, htb_ex,
    fun k₁ k₂ hne => (hK_pw hne).mono (hγ_sub_K k₁) (hγ_sub_K k₂),
    fun k => (hK_bad k).mono_left (hγ_sub_K k)⟩

end DisjointExitArcs


end Poincare4DModern.Core
