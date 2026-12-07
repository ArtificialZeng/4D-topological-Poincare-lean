import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_03A2_ShiftedTowerLift4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_02_Prop181Interface4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_04C1_Step0PatchAndDual4D

/-!
# Pillar 1B Direct V2 Step 3A — Prop. 18.1 Step 0 Part 3C1:
# Germ-Preserving Cap Normal Thinner, Height-4 `extCollar` Lift of `dec.h₁ i₁d`, & `r₂` Collar Cover
(`OAI_SwarmP1BDirect_Step3_Sub1DClose_03C1_Step0DualTowerLift4D`)

Provides the three modular geometric engines feeding `03C_Step0Close4D`:
1. **`p1bStep3_smoothCap_thinNormal_preserveGerm`**: smoothly compresses the normal `D²` fiber of
   any `C : SmoothCap4D b` into `ball 0 r₁` while remaining identically equal to the identity on
   `{‖v‖ < r₀}` (hence preserving the exact OAI collar germ on `𝓝ˢ attachingCircle`!).
2. **`p1bStep3_step0_lift_h1d_extCollar`**: climbs Stages 6 → 5 → 4 → 3 → 2 on `dec.h₁ i₁d` via
   `03A1.p1bStep3_shiftedOuter_stage6_base`, 3× `03A2.p1bStep3_shiftedOuter_tower_step`, and
   `03A2.p1bStep3_shiftedOuter_extCollar_step` against `Z_avoid := T6.baseCarrier ∪ Z_forBase`,
   producing the height-4 `extCollar` grope `G_A` together with its `Z_avoid`-avoiding rotated
   sub-grope factory `G_sh` (`capsCarrier ⊆ Room0 \ OG.obstacleWExt`,
   `Disjoint G_sh.openCapsCarrier G_A.bodyCarrier`).
3. **`p1bStep3_step0_r2_collar_cover`**: partitions `T6.Φ '' (dec.r₂ i₁).surface.image` into a
   compact inner part `K_r2_cut` (disjoint from `S.torusMap j '' modelPuncturedTorus4D`),
   `S_B.toThickened.coreSurface`, and `S.toThickened.thickening`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Germ-Preserving Normal-Fiber Thinner (`p1bStep3_smoothCap_thinNormal_preserveGerm`) -/

section ThinNormalCap

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma p1bStep3_1d_thin_map {r₁ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ ≤ 1) :
    ∃ (F : ℝ → ℝ) (r₀ : ℝ),
      0 < r₀ ∧ r₀ < r₁ / 2 ∧
      ContDiff ℝ ∞ F ∧
      (∀ t : ℝ, 0 < deriv F t) ∧
      StrictMono F ∧
      (∀ t : ℝ, |t| ≤ r₀ → F t = t) ∧
      (∀ t : ℝ, |t| ≤ 1 → |F t| < r₁ / 2) := by
  let r₀ : ℝ := r₁ / 8
  have hr₀0 : 0 < r₀ := by dsimp [r₀]; positivity
  let a : ℝ := r₁ / 8
  have ha0 : 0 < a := by dsimp [a]; positivity
  have ha1 : a < 1 := by dsimp [a]; linarith
  let w : ℝ → ℝ := fun t => 1 - (1 - a) * Real.smoothTransition ((t ^ 2 - r₀ ^ 2) / r₀ ^ 2)
  have hw_cd : ContDiff ℝ ∞ w := by
    have harg : ContDiff ℝ ∞ (fun t : ℝ => (t ^ 2 - r₀ ^ 2) / r₀ ^ 2) :=
      ((contDiff_id.pow 2).sub contDiff_const).div_const _
    exact contDiff_const.sub (contDiff_const.mul (Real.contDiff_smoothTransition.comp harg))
  have hw_bounds : ∀ t : ℝ, a ≤ w t ∧ w t ≤ 1 := fun t => by
    have h0 := Real.smoothTransition.nonneg ((t ^ 2 - r₀ ^ 2) / r₀ ^ 2)
    have h1 := Real.smoothTransition.le_one ((t ^ 2 - r₀ ^ 2) / r₀ ^ 2)
    dsimp only [w]; constructor <;> nlinarith
  have hw_one : ∀ t : ℝ, |t| ≤ r₀ → w t = 1 := fun t ht => by
    have hle : (t ^ 2 - r₀ ^ 2) / r₀ ^ 2 ≤ 0 := by
      have hsq : t ^ 2 ≤ r₀ ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg r₀)
    dsimp only [w]; rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero, sub_zero]
  have hw_a : ∀ t : ℝ, 2 * r₀ ≤ |t| → w t = a := fun t ht => by
    have hge : 1 ≤ (t ^ 2 - r₀ ^ 2) / r₀ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hr₀0)]
      have hsq : (2 * r₀) ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
      nlinarith [sq_pos_of_pos hr₀0]
    dsimp only [w]; rw [Real.smoothTransition.one_of_one_le hge, mul_one]; ring
  let F : ℝ → ℝ := fun t => ∫ τ in (0 : ℝ)..t, w τ
  have hF_hd : ∀ t : ℝ, HasDerivAt F (w t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hw_cd.continuous.intervalIntegrable 0 t)
      (hw_cd.continuous.stronglyMeasurableAtFilter _ _) hw_cd.continuous.continuousAt
  have hF_cd : ContDiff ℝ ∞ F := by
    rw [contDiff_infty]; intro n
    cases n with
    | zero =>
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun t => (hF_hd t).continuousAt
    | succ m =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun t => (hF_hd t).differentiableAt, by simp, ?_⟩
      have hEq : deriv F = w := funext fun t => (hF_hd t).deriv
      rw [hEq]; exact hw_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hF_pos : ∀ t : ℝ, 0 < deriv F t := fun t => by
    rw [(hF_hd t).deriv]; linarith [(hw_bounds t).1]
  have hF_sm : StrictMono F := strictMono_of_deriv_pos hF_pos
  have hF_zero : F 0 = 0 := intervalIntegral.integral_same
  have hF_id : ∀ t : ℝ, |t| ≤ r₀ → F t = t := fun t ht => by
    have hcongr : ∀ τ ∈ uIcc (0 : ℝ) t, w τ = 1 := fun τ hτ => by
      apply hw_one
      rcases le_total 0 t with h0t | ht0
      · rw [uIcc_of_le h0t] at hτ
        rw [abs_of_nonneg hτ.1]; exact hτ.2.trans (le_trans (le_abs_self t) ht)
      · rw [uIcc_of_ge ht0] at hτ
        rw [abs_of_nonpos hτ.2]; have := (abs_le.mp ht).1; linarith [hτ.1]
    change ∫ τ in (0 : ℝ)..t, w τ = t
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  have hF_le_pos : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → F t < r₁ / 2 := fun t ht0 ht1 => by
    by_cases h2r : t ≤ 2 * r₀
    · have hle : ∫ τ in (0 : ℝ)..t, w τ ≤ ∫ τ in (0 : ℝ)..t, (1 : ℝ) :=
        intervalIntegral.integral_mono_on ht0 (hw_cd.continuous.intervalIntegrable 0 t)
          intervalIntegrable_const fun τ _ => (hw_bounds τ).2
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hle
      dsimp only [r₀] at h2r; linarith
    · push Not at h2r
      have hsplit : F t = (∫ τ in (0 : ℝ)..(2 * r₀), w τ) + (∫ τ in (2 * r₀)..t, w τ) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hw_cd.continuous.intervalIntegrable 0 (2 * r₀))
          (hw_cd.continuous.intervalIntegrable (2 * r₀) t)).symm
      have h1 : ∫ τ in (0 : ℝ)..(2 * r₀), w τ ≤ 2 * r₀ := by
        have h := intervalIntegral.integral_mono_on (by linarith : (0 : ℝ) ≤ 2 * r₀)
          (hw_cd.continuous.intervalIntegrable 0 (2 * r₀)) intervalIntegrable_const fun τ _ => (hw_bounds τ).2
        simpa using h
      have h2 : ∫ τ in (2 * r₀)..t, w τ = a * (t - 2 * r₀) := by
        have hcongr : ∀ τ ∈ uIcc (2 * r₀) t, w τ = a := fun τ hτ => by
          rw [uIcc_of_le h2r.le] at hτ
          exact hw_a τ (by rw [abs_of_nonneg (by linarith [hτ.1])]; exact hτ.1)
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [hsplit, h2]
      have ha_bd : a * (t - 2 * r₀) ≤ a := by nlinarith [ha0, hr₀0, ht1]
      dsimp only [r₀, a] at *; linarith
  have hF_odd : ∀ t : ℝ, F (-t) = -F t := fun t => by
    have heven : ∀ τ : ℝ, w (-τ) = w τ := fun τ => by dsimp only [w]; rw [neg_sq]
    change (∫ τ in (0 : ℝ)..(-t), w τ) = -(∫ τ in (0 : ℝ)..t, w τ)
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := t) w
    rw [neg_zero] at hcomp
    calc ∫ τ in (0 : ℝ)..(-t), w τ = -(∫ τ in (-t)..(0 : ℝ), w τ) :=
            intervalIntegral.integral_symm (-t) 0
      _ = -(∫ τ in (0 : ℝ)..t, w (-τ)) := by rw [hcomp]
      _ = -(∫ τ in (0 : ℝ)..t, w τ) := by
            congr 1; exact intervalIntegral.integral_congr fun τ _ => heven τ
  refine ⟨F, r₀, hr₀0, by dsimp [r₀]; linarith, hF_cd, hF_pos, hF_sm, hF_id, fun t ht => ?_⟩
  rcases le_total 0 t with ht0 | ht0
  · rw [abs_of_nonneg (by rw [← hF_zero]; exact hF_sm.monotone ht0)]
    exact hF_le_pos t ht0 (le_trans (le_abs_self t) ht)
  · have hnt0 : 0 ≤ -t := neg_nonneg.mpr ht0
    have hnt1 : -t ≤ 1 := by linarith [(abs_le.mp ht).1]
    have hFn : 0 ≤ F (-t) := by rw [← hF_zero]; exact hF_sm.monotone hnt0
    have hEq : F t = -F (-t) := by rw [hF_odd, neg_neg]
    rw [hEq, abs_neg, abs_of_nonneg hFn]
    exact hF_le_pos (-t) hnt0 hnt1

/-- **Germ-Preserving Normal-Fiber Thinner (`p1bStep3_smoothCap_thinNormal_preserveGerm`)**:
Smoothly compresses the normal `D²` fiber of any `C : SmoothCap4D b` into `ball 0 r₁` while
remaining identically equal to `C.disc.extMap` on `{‖v‖ < r₀}` (so it preserves the exact OAI
collar germ on `𝓝ˢ attachingCircle`!). -/
theorem p1bStep3_smoothCap_thinNormal_preserveGerm
    {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) {r₁ : ℝ} (hr₁0 : 0 < r₁) (hr₁1 : r₁ ≤ 1) :
    ∃ (b_thin : FramedDiskBoundary M K) (C_thin : SmoothCap4D b_thin) (r₀ : ℝ),
      0 < r₀ ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).2‖ < r₀ → C_thin.disc.extMap z = C.disc.extMap z) ∧
      (∀ p : StandardHandle, ∃ v' : ClosedD2, ‖(v' : Euc2)‖ < r₁ ∧
        C_thin.disc.framing p = C.disc.framing (p.1, v')) := by
  classical
  obtain ⟨F, r₀, hr₀0, _, hF_cd, hF_pos, hF_sm, hF_id, hF_bd⟩ := p1bStep3_1d_thin_map hr₁0 hr₁1
  let H : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, WithLp.toLp 2 ![F ((euc4ToEuc2Prod z).2 0), F ((euc4ToEuc2Prod z).2 1)])
  have hH_cd : ContDiff ℝ ∞ H := by
    have hf0 : ContDiff ℝ ∞ (fun z : Euc4 => F ((euc4ToEuc2Prod z).2 0)) :=
      hF_cd.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff)
    have hf1 : ContDiff ℝ ∞ (fun z : Euc4 => F ((euc4ToEuc2Prod z).2 1)) :=
      hF_cd.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff)
    have h2 : ContDiff ℝ ∞ (fun z : Euc4 => (WithLp.toLp 2 ![F ((euc4ToEuc2Prod z).2 0), F ((euc4ToEuc2Prod z).2 1)] : Euc2)) := by
      refine (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp ?_
      exact contDiff_pi.mpr fun i => by fin_cases i; exact hf0; exact hf1
    exact contDiff_euc2ProdToEuc4.comp (euc4FstCLM.contDiff.prodMk h2)
  have hH_inj : Function.Injective H := by
    intro z₁ z₂ hEq
    have h1 := congrArg (fun w => (euc4ToEuc2Prod w).1) hEq
    have h2 := congrArg (fun w => (euc4ToEuc2Prod w).2) hEq
    simp only [H, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
    have hv0 : (euc4ToEuc2Prod z₁).2 0 = (euc4ToEuc2Prod z₂).2 0 :=
      hF_sm.injective (congrFun (congrArg (fun w : Euc2 => (w : Fin 2 → ℝ)) h2) 0)
    have hv1 : (euc4ToEuc2Prod z₁).2 1 = (euc4ToEuc2Prod z₂).2 1 :=
      hF_sm.injective (congrFun (congrArg (fun w : Euc2 => (w : Fin 2 → ℝ)) h2) 1)
    have hv : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by ext i; fin_cases i <;> assumption
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext h1 hv]
  have hH_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ H z) := fun z => by
    suffices hinj : Function.Injective (fderiv ℝ H z) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hH_apply : ∀ w : Euc4, ∀ i : Fin 4,
        H w i = match i with
          | ⟨0, _⟩ => w 0
          | ⟨1, _⟩ => w 1
          | ⟨2, _⟩ => F (w 2)
          | ⟨3, _⟩ => F (w 3) := fun w i => by
      fin_cases i <;> simp [H, euc2ProdToEuc4, euc4ToEuc2Prod]
    have hcoord : ∀ (i : Fin 4) (w : Euc4), (fderiv ℝ H z w) i =
        match i with
          | ⟨0, _⟩ => w 0
          | ⟨1, _⟩ => w 1
          | ⟨2, _⟩ => deriv F (z 2) * w 2
          | ⟨3, _⟩ => deriv F (z 3) * w 3 := fun i w => by
      have hfd_i : HasFDerivAt (fun x : Euc4 => H x i)
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ H z)) z :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z (hH_cd.differentiable (by simp) z).hasFDerivAt
      have hEq_fun : (fun x : Euc4 => H x i) =
          match i with
          | ⟨0, _⟩ => fun x : Euc4 => x 0
          | ⟨1, _⟩ => fun x : Euc4 => x 1
          | ⟨2, _⟩ => fun x : Euc4 => F (x 2)
          | ⟨3, _⟩ => fun x : Euc4 => F (x 3) := funext fun x => hH_apply x i
      rw [hEq_fun] at hfd_i
      fin_cases i
      · exact congrArg (fun L : Euc4 →L[ℝ] ℝ => L w)
          (hfd_i.unique (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt)
      · exact congrArg (fun L : Euc4 →L[ℝ] ℝ => L w)
          (hfd_i.unique (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt)
      · have hd := ((hF_cd.differentiable (by simp) (z 2)).hasDerivAt.hasFDerivAt).comp z
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt
        have h := congrArg (fun L : Euc4 →L[ℝ] ℝ => L w) (hfd_i.unique hd)
        simpa [ContinuousLinearMap.smulRight_apply] using h
      · have hd := ((hF_cd.differentiable (by simp) (z 3)).hasDerivAt.hasFDerivAt).comp z
          (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt
        have h := congrArg (fun L : Euc4 →L[ℝ] ℝ => L w) (hfd_i.unique hd)
        simpa [ContinuousLinearMap.smulRight_apply] using h
    intro w₁ w₂ hEq
    have h0 : fderiv ℝ H z (w₁ - w₂) = 0 := by rw [map_sub, hEq, sub_self]
    ext i
    have hi := congrArg (fun u : Euc4 => u i) h0
    rw [hcoord i (w₁ - w₂)] at hi
    fin_cases i
    · exact sub_eq_zero.mp hi
    · exact sub_eq_zero.mp hi
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (hF_pos (z 2)).ne')
    · exact sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (hF_pos (z 3)).ne')
  have hH_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).2‖ < r₀ → H z = z := fun z hz => by
    have h0 : |(euc4ToEuc2Prod z).2 0| ≤ r₀ :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 0).trans hz.le)
    have h1 : |(euc4ToEuc2Prod z).2 1| ≤ r₀ :=
      ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 1).trans hz.le)
    have hv : (WithLp.toLp 2 ![F ((euc4ToEuc2Prod z).2 0), F ((euc4ToEuc2Prod z).2 1)] : Euc2) =
        (euc4ToEuc2Prod z).2 := by
      ext i; fin_cases i
      · simp [hF_id _ h0]
      · simp [hF_id _ h1]
    dsimp only [H]; rw [hv, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hH_v_norm : ∀ p : StandardHandle,
      ‖(WithLp.toLp 2 ![F (p.2.1 0), F (p.2.1 1)] : Euc2)‖ < r₁ := fun p => by
    have hv0 : |p.2.1 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc2) 0).trans (mem_closedBall_zero_iff.mp p.2.2)
    have hv1 : |p.2.1 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc2) 1).trans (mem_closedBall_zero_iff.mp p.2.2)
    have hsq : ‖(WithLp.toLp 2 ![F (p.2.1 0), F (p.2.1 1)] : Euc2)‖ ^ 2 =
        |F (p.2.1 0)| ^ 2 + |F (p.2.1 1)| ^ 2 := by
      rw [euc2_norm_sq_expand, sq_abs, sq_abs]; simp
    have hlt : |F (p.2.1 0)| ^ 2 + |F (p.2.1 1)| ^ 2 < r₁ ^ 2 := by
      have h0 := hF_bd _ hv0; have h1 := hF_bd _ hv1
      nlinarith [abs_nonneg (F (p.2.1 0)), abs_nonneg (F (p.2.1 1))]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![F (p.2.1 0), F (p.2.1 1)] : Euc2)]
  let vOf : StandardHandle → ClosedD2 := fun p =>
    ⟨WithLp.toLp 2 ![F (p.2.1 0), F (p.2.1 1)], mem_closedBall_zero_iff.mpr ((hH_v_norm p).le.trans hr₁1)⟩
  have hH_handle : ∀ p : StandardHandle, H (handleToEuc4 p) = handleToEuc4 (p.1, vOf p) := fun p => by
    simp [H, handleToEuc4, vOf, euc4ToEuc2Prod_euc2ProdToEuc4]
  let hMap : attachingRegion → attachingRegion := fun q => ⟨(q.1.1, vOf q.1), q.2⟩
  have hhMap_cont : Continuous hMap := by
    refine Continuous.subtype_mk (Continuous.prodMk (continuous_fst.comp continuous_subtype_val) ?_) _
    refine Continuous.subtype_mk ?_ _
    refine (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp ?_
    exact continuous_pi fun i => by
      fin_cases i
      · exact hF_cd.continuous.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
      · exact hF_cd.continuous.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
  have hhMap_inj : Function.Injective hMap := fun q₁ q₂ hEq => by
    have h1 := congrArg (fun q : attachingRegion => handleToEuc4 q.1) hEq
    dsimp only [hMap] at h1
    rw [← hH_handle q₁.1, ← hH_handle q₂.1] at h1
    exact Subtype.ext (isEmbedding_handleToEuc4.injective (hH_inj h1))
  have : CompactSpace attachingRegion := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact isCompact_iff_compactSpace.mp
      (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  let b_thin : FramedDiskBoundary M K :=
    { map := b.map ∘ hMap
      isEmbedding := b.isEmbedding.comp (hhMap_cont.isClosedEmbedding hhMap_inj).isEmbedding
      disjoint_K := b.disjoint_K.mono_left (range_comp_subset_range hMap b.map) }
  let E_thin : Euc4 → M := C.disc.extMap ∘ H
  have hEthin_md : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_thin :=
    C.disc.contMDiff_extMap.comp hH_cd.contMDiff
  have hEthin_eq : ∀ p : StandardHandle, E_thin (handleToEuc4 p) = C.disc.framing (p.1, vOf p) := fun p => by
    change C.disc.extMap (H (handleToEuc4 p)) = _
    rw [hH_handle p, C.disc.extMap_eq]
  have hEthin_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_thin (handleToEuc4 p)) ∘ E_thin) (handleToEuc4 p)) := fun p => by
    let q : StandardHandle := (p.1, vOf p)
    have hq_eq : H (handleToEuc4 p) = handleToEuc4 q := hH_handle p
    let e := chartAt Euc4 (E_thin (handleToEuc4 p))
    have he_eq : e = chartAt Euc4 (C.disc.extMap (handleToEuc4 q)) := by
      dsimp only [e, E_thin]; rw [Function.comp_apply, hq_eq]
    have hC_cd : ContDiffAt ℝ ∞ (e ∘ C.disc.extMap) (handleToEuc4 q) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (by rw [he_eq]; exact mem_chart_source Euc4 _))).comp
            (handleToEuc4 q) C.disc.contMDiff_extMap.contMDiffAt)
    change Function.Bijective (fderiv ℝ ((e ∘ C.disc.extMap) ∘ H) (handleToEuc4 p))
    rw [fderiv_comp (handleToEuc4 p) (by rw [hq_eq]; exact hC_cd.differentiableAt (by simp))
      (hH_cd.differentiable (by simp) _)]
    rw [hq_eq, he_eq]
    exact (C.bij_fderiv q).comp (hH_bij (handleToEuc4 p))
  let D_thin : CInfFramedDisc b_thin :=
    { framing := ⟨fun p => C.disc.framing (p.1, vOf p),
        by
          have hEq : (fun p : StandardHandle => C.disc.framing (p.1, vOf p)) = fun p => E_thin (handleToEuc4 p) :=
            funext fun p => (hEthin_eq p).symm
          rw [hEq]; exact hEthin_md.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun q => by
        change C.disc.framing (hMap q).1 = b.map (hMap q)
        exact C.disc.agrees_boundary (hMap q)
      disjoint_K := C.disc.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨(p.1, vOf p), rfl⟩)
      locally_injective := fun p => by
        obtain ⟨U, hU_nhds, hU_inj⟩ := C.disc.locally_injective (p.1, vOf p)
        let φ : StandardHandle → StandardHandle := fun a => (a.1, vOf a)
        have hφ_cont : Continuous φ := Continuous.prodMk continuous_fst (by
          refine Continuous.subtype_mk ?_ _
          refine (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp ?_
          exact continuous_pi fun i => by
            fin_cases i
            · exact hF_cd.continuous.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
                (continuous_subtype_val.comp continuous_snd))
            · exact hF_cd.continuous.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
                (continuous_subtype_val.comp continuous_snd)))
        have hφ_inj : Function.Injective φ := fun a₁ a₂ hEq => by
          have h1 := congrArg handleToEuc4 hEq
          rw [← hH_handle a₁, ← hH_handle a₂] at h1
          exact isEmbedding_handleToEuc4.injective (hH_inj h1)
        exact ⟨φ ⁻¹' U, hφ_cont.continuousAt.preimage_mem_nhds hU_nhds,
          fun a ha b hb hEq => hφ_inj (hU_inj ha hb hEq)⟩
      extMap := E_thin
      contMDiff_extMap := hEthin_md
      extMap_eq := hEthin_eq }
  have hopen_disj : Disjoint (D_thin.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (Set.range b_thin.map) :=
    C.open_disj_bdy.mono (by rintro _ ⟨p, hp, rfl⟩; exact ⟨(p.1, vOf p), hp, rfl⟩)
      (range_comp_subset_range hMap b.map)
  exact ⟨b_thin, ⟨D_thin, hEthin_bij, hopen_disj⟩, r₀, hr₀0,
    fun z hz => by change C.disc.extMap (H z) = C.disc.extMap z; rw [hH_id z hz],
    fun p => ⟨vOf p, hH_v_norm p, rfl⟩⟩

end ThinNormalCap

/-! ## Section 2 — Height-4 `extCollar` Shifted Lift of `dec.h₁ i₁d` -/

section Step0DualTowerLift

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Every point of `range (S0.cap7_gp k t).disc.disc.framing` lies inside `Room0 \ OG.obstacleWExt`. -/
lemma p1bStep3_step0_cap7_framing_sub_Room0
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (S0 : P1BStep3Stage0Data C1) (k : OG.κ) (t : (C1.T6 k).tower.Terminal) :
    range (S0.cap7_gp k t).disc.disc.framing ⊆
      {x : M | P1BStep3MixedChain r ε 1 4 x ((C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt)} \
        OG.obstacleWExt := by
  intro x hx_fr
  refine ⟨?_, Set.disjoint_left.mp (S0.cap7_obs k t) hx_fr⟩
  let z1 : BoundaryS1 := ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp⟩
  let p1 : complexTwoSpace := (complexToEuc2CLE_A8.symm z1.1, 0)
  have hp1_att : p1 ∈ attachingCircle := attachingCircle_iff.mpr
    ⟨by simp [p1, complexToEuc2CLE_A8_symm_norm, mem_sphere_zero_iff_norm.mp z1.2], rfl⟩
  have hp1_euc : complexTwoToEuc4CLE_A8 p1 =
      handleToEuc4 (boundaryS1ToD2 z1, ⟨0, mem_closedBall_self zero_le_one⟩) := by
    simp [p1, boundaryS1ToD2, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
  let y_bdy : M := (S0.cap7_gp k t).disc.disc.core (boundaryS1ToD2 z1)
  have hyb_fr : y_bdy ∈ range (S0.cap7_gp k t).disc.disc.framing :=
    (S0.cap7_gp k t).disc.disc.range_core_subset (mem_range_self _)
  have hyb_U : y_bdy ∈ H5.U k := by
    have hcol := (S0.cap7_gp k t).collar.self_of_nhdsSet hp1_att
    change (C1.T6 k).Φ (((C1.T6 k).tower.terminalBoundary t).chart p1) =
      (S0.cap7_gp k t).disc.disc.extMap (complexTwoToEuc4CLE_A8 p1) at hcol
    rw [hp1_euc, (S0.cap7_gp k t).disc.disc.extMap_eq] at hcol
    rw [show y_bdy = (C1.T6 k).Φ (((C1.T6 k).tower.terminalBoundary t).chart p1) from hcol.symm]
    exact (C1.T6 k).image_sub
      ⟨_, (C1.T6 k).base_sub (Or.inl ((C1.T6 k).tower.outlet_subset t ⟨p1, hp1_att, rfl⟩)), rfl⟩
  have h1 : P1BStep3MixedChain r ε 1 0 x y_bdy :=
    p1bStep3_mixedChain_singleEps
      (S0.cap7_small k t x hx_fr y_bdy hyb_fr)
      (S0.cap7_small k t y_bdy hyb_fr x hx_fr)
  have h2 : P1BStep3MixedChain r ε 0 1 y_bdy ((C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt) :=
    p1bStep3_mixedChain_of_mem_H5U (C1.T6 k) hyb_U
  exact p1bStep3_mixedChain_mono (by omega) (by omega) (p1bStep3_mixedChain_trans h1 h2)

private lemma p1bStep3_child_int_sub {m : StageType} {r_p : TowerStage m} {h_p : r_p.Outlet → Tower}
    (ha : (Tower.attach r_p h_p).Admissible) (o : r_p.Outlet) :
    (h_p o).interiorSupport ⊆ (Tower.attach r_p h_p).interiorSupport := fun x hx => by
  refine ⟨Tower.child_subset h_p o hx.1, fun hb => ?_⟩
  have hr : x ∈ r_p.support := subset_union_left (r_p.surface.attachingBoundary_subset_image hb)
  exact hx.2 (ha.contact o ▸ ⟨hr, hx.1⟩)

private lemma p1bStep3_stage6_support_eq
    (r₆ : TowerStage .partiallyCapped) (h₆ : r₆.Outlet → Tower)
    (ha₆ : (Tower.attach r₆ h₆).Admissible)
    (hleaf : ∀ o, h₆ o = Tower.terminal (h₆ o).attachingBoundary) :
    (Tower.attach r₆ h₆).support = r₆.support ∧
    (Tower.attach r₆ h₆).interiorSupport = r₆.interiorSupport := by
  have hsupp : (Tower.attach r₆ h₆).support = r₆.support := by
    apply Subset.antisymm
    · refine union_subset Subset.rfl (iUnion_subset fun o => ?_)
      have hterm : (h₆ o).support = (h₆ o).attachingBoundary.support := by
        conv_lhs => rw [hleaf o]; rfl
      rw [hterm, (ha₆.entry o).framedCircle_image_eq]
      exact ((r₆.surface.outgoingBoundary_subset_interior o.1).trans sdiff_subset).trans subset_union_left
    · exact Tower.stage h₆
  refine ⟨hsupp, ?_⟩
  change (Tower.attach r₆ h₆).support \ (Tower.attach r₆ h₆).attachingBoundary.support =
    r₆.support \ r₆.surface.attachingBoundary.support
  rw [hsupp]; rfl

/-- Given a terminal `t` of `C1.T6 k` and a closed compact subset `B ⊆ T6.tower.support` disjoint from
`(T6.tower.terminalBoundary t).support`, thins `(S0.cap7_gp k t).disc` into a `SmoothCap4D b_t` with
the EXACT same OAI collar germ on `𝓝ˢ attachingCircle`, whose entire closed range avoids `T6.Φ '' B`,
whose open interior avoids `T6.baseCarrier ∪ Z_forBase`, and whose range lies inside
`Room0 \ (OG.obstacleWExt ∪ Z_forBase)`. -/
private lemma p1bStep3_step0_thin_cap7_avoid_closed
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (S0 : P1BStep3Stage0Data C1) (k : OG.κ) (t : (C1.T6 k).tower.Terminal)
    {B : Set complexTwoSpace} (hB_cl : IsClosed B) (hB_tow : B ⊆ (C1.T6 k).tower.support)
    (hB_disj : Disjoint ((C1.T6 k).tower.terminalBoundary t).support B) :
    ∃ (b_t : FramedDiskBoundary M OG.obstacleWExt) (C_t : SmoothCap4D b_t),
      ((C_t.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        ((C1.T6 k).Φ ∘ ((C1.T6 k).tower.terminalBoundary t).chart)) ∧
      range C_t.disc.framing ⊆ range (S0.cap7_gp k t).disc.disc.framing ∧
      C_t.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S0.cap7_gp k t).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      Disjoint (range C_t.disc.framing) ((C1.T6 k).Φ '' B) := by
  classical
  let T6 := C1.T6 k
  let g := T6.tower.terminalBoundary t
  let C := (S0.cap7_gp k t).disc
  have hg_W : g.support ⊆ T6.W :=
    (T6.tower.outlet_subset t).trans (subset_union_left.trans T6.base_sub)
  have hB_W : B ⊆ T6.W := hB_tow.trans (subset_union_left.trans T6.base_sub)
  obtain ⟨e_g, hg_src, _, hg_eq⟩ := g.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
  obtain ⟨V_col, hVcol_nhds, hVcol_eq⟩ := Filter.eventually_iff_exists_mem.mp (S0.cap7_gp k t).collar.symm
  obtain ⟨V_col', hVcol'_o, hVcol'_sub, hVcol'_mem⟩ := _root_.mem_nhdsSet_iff_exists.mp hVcol_nhds
  let U_ok : Set complexTwoSpace := V_col' ∩ (e_g.source ∩ g.chart ⁻¹' (T6.W ∩ Bᶜ))
  have hUok_o : IsOpen U_ok :=
    hVcol'_o.inter ((hg_eq ▸ e_g.continuousOn).isOpen_inter_preimage e_g.open_source (T6.openW.inter hB_cl.isOpen_compl))
  have hUok_sub : attachingCircle ⊆ U_ok := fun w hw =>
    ⟨hVcol'_sub hw, hg_src hw, hg_W ⟨w, hw, rfl⟩, Set.disjoint_left.mp hB_disj ⟨w, hw, rfl⟩⟩
  obtain ⟨ε₀, hε₀_pos, hε₀_th⟩ := isCompact_attachingCircle.exists_thickening_subset_open hUok_o hUok_sub
  let r₁ : ℝ := min (ε₀ / 2) 1
  have hr₁0 : 0 < r₁ := lt_min (by positivity) (by norm_num)
  have hr₁1 : r₁ ≤ 1 := min_le_right _ _
  obtain ⟨b_t, C_t, r₀, hr₀0, hCt_germ, hCt_pt⟩ := p1bStep3_smoothCap_thinNormal_preserveGerm C hr₁0 hr₁1
  have hCollar : (C_t.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle] (T6.Φ ∘ g.chart) := by
    have hEq_C : (C_t.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8) := by
      let U_r0 : Set complexTwoSpace := {w : complexTwoSpace | ‖w.2‖ < r₀}
      have hUr0_o : IsOpen U_r0 := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
      have hUr0_sub : attachingCircle ⊆ U_r0 := fun w hw => by
        change ‖w.2‖ < r₀; rw [(attachingCircle_iff.mp hw).2, norm_zero]; exact hr₀0
      refine Filter.eventually_of_mem (hUr0_o.mem_nhdsSet.mpr hUr0_sub) fun w hw => ?_
      change C_t.disc.extMap (complexTwoToEuc4CLE_A8 w) = C.disc.extMap (complexTwoToEuc4CLE_A8 w)
      exact hCt_germ _ (by simpa [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4] using hw)
    exact hEq_C.trans (S0.cap7_gp k t).collar.symm
  refine ⟨b_t, C_t, hCollar, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩; obtain ⟨v', _, hEq⟩ := hCt_pt p; exact ⟨(p.1, v'), hEq.symm⟩
  · rintro _ ⟨p, hp, rfl⟩; obtain ⟨v', _, hEq⟩ := hCt_pt p; exact ⟨(p.1, v'), hp, hEq.symm⟩
  · rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨x, hxB, hEq⟩
    obtain ⟨v', hv'_lt, hp_eq⟩ := hCt_pt p
    rw [hp_eq] at hEq
    by_cases hp1 : (p.1 : Euc2) ∈ OpenD2
    · exact Set.disjoint_left.mp (S0.cap7_open_base k t k) ⟨(p.1, v'), hp1, rfl⟩
        (Or.inl ⟨x, Or.inl (hB_tow hxB), hEq.symm⟩)
    · have hnorm1 : ‖(p.1 : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp fun hlt => hp1 (mem_ball_zero_iff.mpr hlt))
      let w : complexTwoSpace := (euc2ToComplex_A9 p.1.1, euc2ToComplex_A9 v'.1)
      have hw_euc : complexTwoToEuc4CLE_A8 w = handleToEuc4 (p.1, v') := by
        simp [w, complexTwoToEuc4CLE_A8_apply, handleToEuc4, complexToEuc2CLE_A8_euc2ToComplex_A9]
      have hw_Uok : w ∈ U_ok := hε₀_th (Metric.mem_thickening_iff.mpr ⟨(w.1, 0),
        attachingCircle_iff.mpr ⟨by simp [w, hnorm1], rfl⟩, by
          rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)]
          change ‖euc2ToComplex_A9 v'.1‖ < ε₀
          rw [euc2ToComplex_A9.norm_map]; linarith [min_le_left (ε₀ / 2) (1 : ℝ)]⟩)
      have hcol_w := hVcol_eq w (hVcol'_mem hw_Uok.1)
      change C.disc.extMap (complexTwoToEuc4CLE_A8 w) = T6.Φ (g.chart w) at hcol_w
      rw [hw_euc, C.disc.extMap_eq] at hcol_w
      have hEq_x : g.chart w = x := T6.injective hw_Uok.2.2.1 (hB_W hxB) (hcol_w.symm.trans hEq.symm)
      exact hw_Uok.2.2.2 (hEq_x.symm ▸ hxB)

set_option maxHeartbeats 2800000 in
/-- **Complete Height-4 `extCollar` Shifted Lift of Dual Stage-1 Child `dec.h₁ i₁d`**:
Climbs Stages 6 → 5 → 4 → 3 → 2 on `dec.h₁ i₁d` against `Z_avoid := T6.baseCarrier ∪ Z_forBase`,
returning the height-4 `extCollar` grope `G_A` and its `Z_avoid`-avoiding rotated-shifted factory
`G_sh` whose caps stay inside `Room0 \ OG.obstacleWExt` and whose open caps avoid `G_A.bodyCarrier`! -/
theorem p1bStep3_step0_lift_h1d_extCollar
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1)
    (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) :
    let T6 := C1.T6 k
    let dec := S0.dec k
    let i₁d := fplus_dualStage1Outlet dec i₁
    let Z_forBase : Set M := ⋃ l : {l : OG.κ // l ≠ k}, (C1.T6 l.1).baseCarrier
    let Z_avoid : Set M := T6.baseCarrier ∪ Z_forBase
    let Room0 : Set M := {x : M | P1BStep3MixedChain r ε 1 4 x
      (T6.collar.collarMap p1bStep3_t6_anchorCollarPt)}
    ∃ (U_h1d : Set complexTwoSpace) (E_caps_h1d E_open_h1d : Set M)
      (η_A δ_A Λ_A ρ_max_A : ℝ) (K_body_A : Set complexTwoSpace) (K_ext_A : Set M),
      IsOpen U_h1d ∧ U_h1d ⊆ T6.W ∧ (dec.h₁ i₁d).interiorSupport ⊆ U_h1d ∧
      Disjoint U_h1d dec.r₁.support ∧
      (∀ i₁' : dec.r₁.Outlet, i₁' ≠ i₁d → Disjoint U_h1d (dec.h₁ i₁').support) ∧
      IsCompact K_body_A ∧ K_body_A ⊆ U_h1d ∧
      IsCompact K_ext_A ∧ K_ext_A ⊆ E_open_h1d ∧
      E_caps_h1d ⊆ (Room0 \ OG.obstacleWExt) \ Z_forBase ∧
      Disjoint E_open_h1d T6.baseCarrier ∧
      Disjoint (T6.Φ '' K_body_A ∪ K_ext_A) (T6.Φ '' dec.r₁.surface.image) ∧
      0 < η_A ∧ η_A < 1 / 2 ∧
      (∀ p ∈ (dec.r₂ i₁d).surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η_A) ∧
      0 < δ_A ∧ δ_A ≤ η_A / 8 ∧ δ_A ≤ 1 / 8 ∧
      0 < Λ_A ∧ Λ_A ≤ 1 / 2 ∧ 0 < ρ_max_A ∧
      ∀ (ρ_base : ℝ), 0 < ρ_base → ρ_base < ρ_max_A →
        ∀ {b : FramedDiskBoundary M OG.obstacleWExt} {TW : Euc4 → Euc4}
          (_hTW_cd : ContDiff ℝ ∞ TW)
          (_hTW_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ TW z))
          (_hTW_inj : Function.Injective TW)
          (_hTW_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod (TW z)).1‖ = ‖(euc4ToEuc2Prod z).1‖)
          (_hTW_snd : ∀ z : Euc4, (euc4ToEuc2Prod (TW z)).2 = (euc4ToEuc2Prod z).2)
          (_hTW_id : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - η_A / 2 → TW z = z)
          {sgn : ℝ} (_hsgn : |sgn| = 1),
          (∀ p : attachingRegion,
            b.map p = T6.Φ ((dec.r₂ i₁d).surface.attachingBoundary.chart
              (p1bStep3A_extPolarCollarMap η_A δ_A ρ_base Λ_A sgn (TW (handleToEuc4 p.1))))) →
          ∃ (G_A : SmoothModelGrope4D b 4) (η_col : ℝ),
            0 < η_col ∧ η_col ≤ δ_A / 4 ∧
            (∀ p : StandardHandle, 1 - η_col ≤ ‖(p.1 : Euc2)‖ →
              G_A.stage.baseMap (handleToEuc4 p) =
                T6.Φ ((dec.r₂ i₁d).surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η_A δ_A ρ_base Λ_A sgn (TW (handleToEuc4 p))))) ∧
            SmoothModelGrope4D.bodyCarrier G_A ⊆ T6.Φ '' T6.W ∧
            (∀ y ∈ SmoothModelGrope4D.bodyCarrier G_A,
              y ∈ T6.Φ '' K_body_A ∨
              ∃ p : StandardHandle, 1 - η_A / 8 ≤ ‖(p.1 : Euc2)‖ ∧
                y = T6.Φ ((dec.r₂ i₁d).surface.attachingBoundary.chart
                  (p1bStep3A_extPolarCollarMap η_A δ_A ρ_base Λ_A sgn (TW (handleToEuc4 p))))) ∧
            (∀ {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 32)
              {β ρ_s : ℝ} (hβ0 : β ≠ 0) (hβ : |β| ≤ gropeShiftBound 4)
              (hρs0 : 0 < ρ_s) (hρs : ρ_s ≤ |Real.sin β| / 8),
              have hβ16 : |β| ≤ 1 / 16 := (hβ.trans (gropeShiftBound_le_200 4)).trans (by norm_num)
              have hρ32 : ρ_s ≤ 1 / 32 := by
                have h1 : |Real.sin β| ≤ 1 / 200 :=
                  Real.abs_sin_le_abs.trans (hβ.trans (gropeShiftBound_le_200 4))
                linarith
              ∃ G_sh : SmoothModelGrope4D
                  ((p1bStep3_gropeBdry (G_A.shrinkOuterCollar hc0 hc).1).subDiscRot hβ16 hρs0 hρ32) 4,
                SmoothModelGrope4D.bodyCarrier G_sh =
                  SmoothModelGrope4D.bodyCarrier ((G_A.shrinkOuterCollar hc0 hc).1.subGropeRot hβ hρs0 hρ32).1 ∧
                SmoothModelGrope4D.capsCarrier G_sh ⊆ T6.Φ '' K_body_A ∪ E_caps_h1d ∧
                SmoothModelGrope4D.openCapsCarrier G_sh ⊆ T6.Φ '' K_body_A ∪ K_ext_A ∧
                Disjoint G_sh.carrier Z_avoid ∧
                Disjoint (SmoothModelGrope4D.openCapsCarrier G_sh) (SmoothModelGrope4D.bodyCarrier G_A)) := by
  classical
  intro T6 dec i₁d Z_forBase Z_avoid Room0
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hW_K : Disjoint (T6.Φ '' T6.W) OG.obstacleWExt :=
    disjoint_compl_left.mono_left (T6.image_sub.trans (H5.U_sub_ext k))
  have ha₂ : (Tower.attach (dec.r₂ i₁d) (dec.h₂ i₁d)).Admissible := dec.eq₂ i₁d ▸ ha₁.sub i₁d
  have hs₂ : (Tower.attach (dec.r₂ i₁d) (dec.h₂ i₁d)).support ⊆ T6.W :=
    dec.eq₂ i₁d ▸ (Tower.child_subset dec.h₁ i₁d).trans hs₁
  have hBase_cl : IsClosed T6.baseCarrier :=
    (((T6.tower.compact_support.union T6.compactL).image_of_continuousOn
      (T6.smooth.continuousOn.mono T6.base_sub)).union
      (isCompact_range T6.collar.isEmbedding.continuous)).isClosed
  obtain ⟨hZfor_cl, _, hKcolL_cl, _, _, _, hZfor_base, _, _, _, _, hKcolL_h1d, _⟩ :=
    routeB_step0_obstacles C1 hCol S0 k i₁
  have hZ_cl : IsClosed Z_avoid := hBase_cl.union hZfor_cl
  -- Step 1: Build side-separated box `U_h1d` for `dec.h₁ i₁d` + `hZ_in_U` + `hZ_strict` for `Z_avoid`.
  obtain ⟨U_c1, _, _, hUc1_o, hUc1_sub, hUc1_int, hUc1_disj_r1, hUc1_pw, _⟩ :=
    p1bStep3_oai_child_sideSeparatedBoxes ha₁ T6.openW hs₁ T6.openW
      (subset_union_left.trans T6.base_sub |> fun h => sdiff_subset.trans (dec.eq₁ ▸ h))
  let K_colL : Set M := T6.Φ '' T6.L ∪ range T6.collar.collarMap
  let U_h1d : Set complexTwoSpace := U_c1 i₁d ∩ (T6.W ∩ T6.Φ ⁻¹' K_colLᶜ)
  have hUh1d_o : IsOpen U_h1d :=
    (hUc1_o i₁d).inter (T6.smooth.continuousOn.isOpen_inter_preimage T6.openW hKcolL_cl.isOpen_compl)
  have hUh1d_W : U_h1d ⊆ T6.W := inter_subset_left.trans (hUc1_sub i₁d)
  have hUh1d_int : (dec.h₁ i₁d).interiorSupport ⊆ U_h1d := fun x hx =>
    ⟨hUc1_int i₁d hx, hs₁ (Tower.child_subset dec.h₁ i₁d hx.1),
      Set.disjoint_right.mp hKcolL_h1d ⟨x, hx.1, rfl⟩⟩
  have hUh1d_disj_r1 : Disjoint U_h1d dec.r₁.support :=
    (hUc1_disj_r1 i₁d).mono_left inter_subset_left
  have hUh1d_disj_sib : ∀ i₁' : dec.r₁.Outlet, i₁' ≠ i₁d → Disjoint U_h1d (dec.h₁ i₁').support := by
    intro i₁' hne; rw [Set.disjoint_left]; intro x hxU hx1'
    by_cases hb : x ∈ (dec.h₁ i₁').attachingBoundary.support
    · exact Set.disjoint_left.mp hUh1d_disj_r1 hxU
        (((ha₁.entry i₁').framedCircle_image_eq ▸ (dec.r₁.tips i₁').trans dec.r₁.nostrict) hb)
    · exact Set.disjoint_left.mp (hUc1_pw hne.symm) hxU.1 (hUc1_int i₁' ⟨hx1', hb⟩)
  let Z_tow0 : Set M := T6.Φ '' (Tower.attach dec.r₁ dec.h₁).support ∪ Z_forBase
  have hZtow0_in_W : Z_tow0 ∩ T6.Φ '' T6.W ⊆ T6.Φ '' (Tower.attach dec.r₁ dec.h₁).support := by
    rintro y ⟨ht | hfor, hyW⟩
    · exact ht
    · exfalso
      have hyU : y ∈ H5.U k := T6.image_sub hyW
      rcases mem_iUnion.mp hfor with ⟨⟨l, hlk⟩, hyl⟩
      have hylU : y ∈ H5.U l := by
        rcases hyl with ⟨z, hz, rfl⟩ | hcol
        · exact (C1.T6 l).image_sub ⟨z, (C1.T6 l).base_sub hz, rfl⟩
        · exact p1bStep3_t6_baseCarrier_sub_H5U (C1.T6 l) (Or.inr hcol)
      exact Set.disjoint_left.mp (H5.U_disj hlk.symm) hyU hylU
  obtain ⟨hZtow0_in_Uc, _, ⟨δ_z0, hδz0_pos, hZtow0_strict⟩⟩ :=
    p1bStep3_shiftedOuter_child_hZ_collar dec.r₁ dec.h₁ ha₁ T6.openW T6.injective hs₁
      T6.openW Subset.rfl (sdiff_subset.trans hs₁) hZtow0_in_W i₁d
      (hUc1_sub i₁d) (hUc1_disj_r1 i₁d) (fun o' hne => by
        rw [Set.disjoint_left]; intro x hxU hx1'
        by_cases hb : x ∈ (dec.h₁ o').attachingBoundary.support
        · exact Set.disjoint_left.mp (hUc1_disj_r1 i₁d) hxU
            (((ha₁.entry o').framedCircle_image_eq ▸ (dec.r₁.tips o').trans dec.r₁.nostrict) hb)
        · exact Set.disjoint_left.mp (hUc1_pw hne.symm) hxU (hUc1_int o' ⟨hx1', hb⟩))
  -- Also separate `(dec.h₁ i₁d).attachingBoundary.support` from closed `K_colL`:
  obtain ⟨e_h1d, hh1d_src, _, hh1d_eq⟩ :=
    (dec.h₁ i₁d).attachingBoundary.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
  have hOcol_o : IsOpen (e_h1d.source ∩ (dec.h₁ i₁d).attachingBoundary.chart ⁻¹' (T6.W ∩ T6.Φ ⁻¹' K_colLᶜ)) :=
    (hh1d_eq ▸ e_h1d.continuousOn).isOpen_inter_preimage e_h1d.open_source
      (T6.smooth.continuousOn.isOpen_inter_preimage T6.openW hKcolL_cl.isOpen_compl)
  have hOcol_sub : attachingCircle ⊆ e_h1d.source ∩ (dec.h₁ i₁d).attachingBoundary.chart ⁻¹' (T6.W ∩ T6.Φ ⁻¹' K_colLᶜ) := by
    intro w hw
    have hm : (dec.h₁ i₁d).attachingBoundary.chart w ∈ (dec.h₁ i₁d).support :=
      (dec.h₁ i₁d).attachingBoundary_subset_support ⟨w, hw, rfl⟩
    exact ⟨hh1d_src hw, hs₁ (Tower.child_subset dec.h₁ i₁d hm), Set.disjoint_right.mp hKcolL_h1d ⟨_, hm, rfl⟩⟩
  obtain ⟨δ_col, hδcol_pos, hδcol_th⟩ := isCompact_attachingCircle.exists_thickening_subset_open hOcol_o hOcol_sub
  let δ_z_top : ℝ := min δ_z0 δ_col
  have hδzt_pos : 0 < δ_z_top := lt_min hδz0_pos hδcol_pos
  have hZ_in_Uh1d : Z_avoid ∩ T6.Φ '' U_h1d ⊆ T6.Φ '' (Tower.attach (dec.r₂ i₁d) (dec.h₂ i₁d)).support := by
    rw [← dec.eq₂ i₁d]
    rintro y ⟨hZ, ⟨x, hxU, rfl⟩⟩
    have hnotCol : T6.Φ x ∉ K_colL := hxU.2.2
    have hZ0 : T6.Φ x ∈ Z_tow0 := by
      rcases hZ with hbase | hfor
      · rcases hbase with ⟨x', hxT | hxL, hEq⟩ | hcol
        · exact Or.inl ⟨x', dec.eq₁ ▸ hxT, hEq⟩
        · exact absurd (Or.inl ⟨x', hxL, hEq⟩) hnotCol
        · exact absurd (Or.inr hcol) hnotCol
      · exact Or.inr hfor
    exact hZtow0_in_Uc ⟨hZ0, ⟨x, hxU.1, rfl⟩⟩
  have hZ_strict_top : ∀ w : complexTwoSpace,
      1 - δ_z_top < ‖w.1‖ → ‖w.1‖ < 1 → ‖w.2‖ < δ_z_top → w.2 ≠ 0 →
      T6.Φ ((dec.r₂ i₁d).surface.attachingBoundary.chart w) ∉ Z_avoid := by
    intro w hlo hhi h2 hwne hyZ
    have hch_eq : (dec.r₂ i₁d).surface.attachingBoundary.chart w = (dec.h₁ i₁d).attachingBoundary.chart w := by
      rw [dec.eq₂ i₁d]; rfl
    rw [hch_eq] at hyZ
    have hnotCol : T6.Φ ((dec.h₁ i₁d).attachingBoundary.chart w) ∉ K_colL := by
      have hw_mem := hδcol_th (Metric.mem_thickening_iff.mpr ⟨((radialDirection w.1).val, 0),
        attachingCircle_iff.mpr ⟨unitSphere.unit _, rfl⟩, by
          rw [Prod.dist_eq, dist_zero_right, dist_eq_norm]
          have hsub : w.1 - (radialDirection w.1).val = (‖w.1‖ - 1) • (radialDirection w.1).val := by
            rw [sub_smul, one_smul, scale_radialDirection]
          rw [hsub, norm_smul, Real.norm_eq_abs, unitSphere.unit, mul_one]
          have hδ_le : δ_z_top ≤ δ_col := min_le_right _ _
          exact max_lt (abs_lt.mpr ⟨by linarith, by linarith⟩) (by linarith)⟩)
      exact hw_mem.2.2
    have hZ0 : T6.Φ ((dec.h₁ i₁d).attachingBoundary.chart w) ∈ Z_tow0 := by
      rcases hyZ with hbase | hfor
      · rcases hbase with ⟨x', hxT | hxL, hEq⟩ | hcol
        · exact Or.inl ⟨x', dec.eq₁ ▸ hxT, hEq⟩
        · exact absurd (Or.inl ⟨x', hxL, hEq⟩) hnotCol
        · exact absurd (Or.inr hcol) hnotCol
      · exact Or.inr hfor
    have hδ0_le : δ_z_top ≤ δ_z0 := min_le_left _ _
    exact hZtow0_strict w (by linarith) hhi (by linarith) hwne hZ0
  -- Step 2: Thin every Stage-6 terminal cap inside `dec.h₁ i₁d` to avoid all ancestors & siblings!
  let T_anc (i₂ : (dec.r₂ i₁d).Outlet) (i₃ : (dec.r₃ i₁d i₂).Outlet)
      (i₄ : (dec.r₄ i₁d i₂ i₃).Outlet) (i₅ : (dec.r₅ i₁d i₂ i₃ i₄).Outlet) : Set complexTwoSpace :=
    dec.r₁.surface.image ∪
    (dec.r₂ i₁d).surface.image ∪ (⋃ i₂' : {x : (dec.r₂ i₁d).Outlet // x ≠ i₂}, (dec.h₂ i₁d i₂'.1).support) ∪
    (dec.r₃ i₁d i₂).surface.image ∪ (⋃ i₃' : {x : (dec.r₃ i₁d i₂).Outlet // x ≠ i₃}, (dec.h₃ i₁d i₂ i₃'.1).support) ∪
    (dec.r₄ i₁d i₂ i₃).surface.image ∪ (⋃ i₄' : {x : (dec.r₄ i₁d i₂ i₃).Outlet // x ≠ i₄}, (dec.h₄ i₁d i₂ i₃ i₄'.1).support) ∪
    (dec.r₅ i₁d i₂ i₃ i₄).surface.image ∪ (⋃ i₅' : {x : (dec.r₅ i₁d i₂ i₃ i₄).Outlet // x ≠ i₅}, (dec.h₅ i₁d i₂ i₃ i₄ i₅'.1).support)
  have hThin_ex : ∀ (i₂ : (dec.r₂ i₁d).Outlet) (i₃ : (dec.r₃ i₁d i₂).Outlet)
      (i₄ : (dec.r₄ i₁d i₂ i₃).Outlet) (i₅ : (dec.r₅ i₁d i₂ i₃ i₄).Outlet)
      (o : (dec.r₆ i₁d i₂ i₃ i₄ i₅).Outlet),
      let t := dec.terminalToSigma.symm ⟨⟨i₁d, i₂, i₃, i₄, i₅⟩, o⟩
      ∃ (b_t : FramedDiskBoundary M OG.obstacleWExt) (C_t : SmoothCap4D b_t),
        ((C_t.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (T6.Φ ∘ ((dec.r₆ i₁d i₂ i₃ i₄ i₅).outletCircle o).chart)) ∧
        range C_t.disc.framing ⊆ range (S0.cap7_gp k t).disc.disc.framing ∧
        C_t.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
          (S0.cap7_gp k t).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
        Disjoint (range C_t.disc.framing) (T6.Φ '' T_anc i₂ i₃ i₄ i₅) := by
    intro i₂ i₃ i₄ i₅ o t
    have ha₃ : (Tower.attach (dec.r₃ i₁d i₂) (dec.h₃ i₁d i₂)).Admissible := dec.eq₃ i₁d i₂ ▸ ha₂.sub i₂
    have ha₄ : (Tower.attach (dec.r₄ i₁d i₂ i₃) (dec.h₄ i₁d i₂ i₃)).Admissible := dec.eq₄ i₁d i₂ i₃ ▸ ha₃.sub i₃
    have ha₅ : (Tower.attach (dec.r₅ i₁d i₂ i₃ i₄) (dec.h₅ i₁d i₂ i₃ i₄)).Admissible := dec.eq₅ i₁d i₂ i₃ i₄ ▸ ha₄.sub i₄
    have ha₆ : (Tower.attach (dec.r₆ i₁d i₂ i₃ i₄ i₅) (dec.h₆ i₁d i₂ i₃ i₄ i₅)).Admissible :=
      dec.eq₆ i₁d i₂ i₃ i₄ i₅ ▸ ha₅.sub i₅
    have hB_cl : IsClosed (T_anc i₂ i₃ i₄ i₅) := by
      have _ : Finite {x : (dec.r₂ i₁d).Outlet // x ≠ i₂} := inferInstance
      have _ : Finite {x : (dec.r₃ i₁d i₂).Outlet // x ≠ i₃} := inferInstance
      have _ : Finite {x : (dec.r₄ i₁d i₂ i₃).Outlet // x ≠ i₄} := inferInstance
      have _ : Finite {x : (dec.r₅ i₁d i₂ i₃ i₄).Outlet // x ≠ i₅} := inferInstance
      exact (((((((dec.r₁.surface.isCompact_image.isClosed.union
        (dec.r₂ i₁d).surface.isCompact_image.isClosed).union
        (isClosed_iUnion_of_finite fun x => (dec.h₂ i₁d x.1).compact_support.isClosed)).union
        (dec.r₃ i₁d i₂).surface.isCompact_image.isClosed).union
        (isClosed_iUnion_of_finite fun x => (dec.h₃ i₁d i₂ x.1).compact_support.isClosed)).union
        (dec.r₄ i₁d i₂ i₃).surface.isCompact_image.isClosed).union
        (isClosed_iUnion_of_finite fun x => (dec.h₄ i₁d i₂ i₃ x.1).compact_support.isClosed)).union
        (dec.r₅ i₁d i₂ i₃ i₄).surface.isCompact_image.isClosed).union
        (isClosed_iUnion_of_finite fun x => (dec.h₅ i₁d i₂ i₃ i₄ x.1).compact_support.isClosed)
    have hB_tow : T_anc i₂ i₃ i₄ i₅ ⊆ T6.tower.support := by
      have h1_t : (dec.h₁ i₁d).support ⊆ T6.tower.support := dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁d
      have h2_t : (dec.h₂ i₁d i₂).support ⊆ T6.tower.support :=
        (dec.eq₂ i₁d ▸ Tower.child_subset (dec.h₂ i₁d) i₂).trans h1_t
      have h3_t : (dec.h₃ i₁d i₂ i₃).support ⊆ T6.tower.support :=
        (dec.eq₃ i₁d i₂ ▸ Tower.child_subset (dec.h₃ i₁d i₂) i₃).trans h2_t
      have h4_t : (dec.h₄ i₁d i₂ i₃ i₄).support ⊆ T6.tower.support :=
        (dec.eq₄ i₁d i₂ i₃ ▸ Tower.child_subset (dec.h₄ i₁d i₂ i₃) i₄).trans h3_t
      refine union_subset (union_subset (union_subset (union_subset (union_subset (union_subset
        (union_subset (union_subset ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
      · exact dec.eq₁ ▸ subset_union_left.trans (Tower.stage dec.h₁)
      · exact (dec.eq₂ i₁d ▸ subset_union_left.trans (Tower.stage (dec.h₂ i₁d))).trans h1_t
      · exact iUnion_subset fun x => (dec.eq₂ i₁d ▸ Tower.child_subset (dec.h₂ i₁d) x.1).trans h1_t
      · exact (dec.eq₃ i₁d i₂ ▸ subset_union_left.trans (Tower.stage (dec.h₃ i₁d i₂))).trans h2_t
      · exact iUnion_subset fun x => (dec.eq₃ i₁d i₂ ▸ Tower.child_subset (dec.h₃ i₁d i₂) x.1).trans h2_t
      · exact (dec.eq₄ i₁d i₂ i₃ ▸ subset_union_left.trans (Tower.stage (dec.h₄ i₁d i₂ i₃))).trans h3_t
      · exact iUnion_subset fun x => (dec.eq₄ i₁d i₂ i₃ ▸ Tower.child_subset (dec.h₄ i₁d i₂ i₃) x.1).trans h3_t
      · exact (dec.eq₅ i₁d i₂ i₃ i₄ ▸ subset_union_left.trans (Tower.stage (dec.h₅ i₁d i₂ i₃ i₄))).trans h4_t
      · exact iUnion_subset fun x => (dec.eq₅ i₁d i₂ i₃ i₄ ▸ Tower.child_subset (dec.h₅ i₁d i₂ i₃ i₄) x.1).trans h4_t
    have htb_in_h5 : (T6.tower.terminalBoundary t).support ⊆ (dec.h₅ i₁d i₂ i₃ i₄ i₅).interiorSupport := by
      rintro _ ⟨p, hp, rfl⟩
      rw [dec.terminalBoundary_symm ⟨i₁d, i₂, i₃, i₄, i₅⟩ o]
      have hm6 : (dec.h₆ i₁d i₂ i₃ i₄ i₅ o).attachingBoundary.chart p ∈ ((dec.r₆ i₁d i₂ i₃ i₄ i₅).outletCircle o).support := by
        rw [← (ha₆.entry o).framedCircle_image_eq]; exact ⟨p, hp, rfl⟩
      have h6int := (dec.r₆ i₁d i₂ i₃ i₄ i₅).surface.outgoingBoundary_subset_interior o.1 hm6
      rw [dec.eq₆ i₁d i₂ i₃ i₄ i₅]; exact ⟨Tower.stage _ (Or.inl h6int.1), h6int.2⟩
    have htb_in_h4 : (T6.tower.terminalBoundary t).support ⊆ (dec.h₄ i₁d i₂ i₃ i₄).interiorSupport :=
      htb_in_h5.trans (dec.eq₅ i₁d i₂ i₃ i₄ ▸ p1bStep3_child_int_sub ha₅ i₅)
    have htb_in_h3 : (T6.tower.terminalBoundary t).support ⊆ (dec.h₃ i₁d i₂ i₃).interiorSupport :=
      htb_in_h4.trans (dec.eq₄ i₁d i₂ i₃ ▸ p1bStep3_child_int_sub ha₄ i₄)
    have htb_in_h2 : (T6.tower.terminalBoundary t).support ⊆ (dec.h₂ i₁d i₂).interiorSupport :=
      htb_in_h3.trans (dec.eq₃ i₁d i₂ ▸ p1bStep3_child_int_sub ha₃ i₃)
    have htb_in_h1 : (T6.tower.terminalBoundary t).support ⊆ (dec.h₁ i₁d).interiorSupport :=
      htb_in_h2.trans (dec.eq₂ i₁d ▸ p1bStep3_child_int_sub ha₂ i₂)
    have hB_disj : Disjoint (T6.tower.terminalBoundary t).support (T_anc i₂ i₃ i₄ i₅) := by
      refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
        (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
      · exact (ha₁.interior_disjoint i₁d).mono htb_in_h1 subset_union_left
      · exact (ha₂.interior_disjoint i₂).mono htb_in_h2 subset_union_left
      · exact disjoint_iUnion_right.mpr fun x => (ha₂.sibling_interior_disjoint x.2.symm).mono_left htb_in_h2
      · exact (ha₃.interior_disjoint i₃).mono htb_in_h3 subset_union_left
      · exact disjoint_iUnion_right.mpr fun x => (ha₃.sibling_interior_disjoint x.2.symm).mono_left htb_in_h3
      · exact (ha₄.interior_disjoint i₄).mono htb_in_h4 subset_union_left
      · exact disjoint_iUnion_right.mpr fun x => (ha₄.sibling_interior_disjoint x.2.symm).mono_left htb_in_h4
      · exact (ha₅.interior_disjoint i₅).mono htb_in_h5 subset_union_left
      · exact disjoint_iUnion_right.mpr fun x => (ha₅.sibling_interior_disjoint x.2.symm).mono_left htb_in_h5
    obtain ⟨b_t, C_t, hCol_t, hRng_t, hOpen_t, hDisj_t⟩ :=
      p1bStep3_step0_thin_cap7_avoid_closed S0 k t hB_cl hB_tow hB_disj
    have hCol_r6 : (C_t.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (T6.Φ ∘ ((dec.r₆ i₁d i₂ i₃ i₄ i₅).outletCircle o).chart) := by
      refine hCol_t.trans ?_
      rw [dec.terminalBoundary_symm ⟨i₁d, i₂, i₃, i₄, i₅⟩ o]
      exact (ha₆.entry o).mono fun w hw => congrArg T6.Φ hw
    exact ⟨b_t, C_t, hCol_r6, hRng_t, hOpen_t, hDisj_t⟩
  choose b_t C_t hCt_col hCt_rng hCt_open hCt_disj using hThin_ex
  -- Define nested finite closed cap-unions `E_caps_5 .. E_caps_2` and open unions `E_open_5 .. E_open_2`:
  let Ec5 (i₂ : (dec.r₂ i₁d).Outlet) (i₃ : (dec.r₃ i₁d i₂).Outlet)
      (i₄ : (dec.r₄ i₁d i₂ i₃).Outlet) (i₅ : (dec.r₅ i₁d i₂ i₃ i₄).Outlet) : Set M :=
    ⋃ o : (dec.r₆ i₁d i₂ i₃ i₄ i₅).Outlet, range (C_t i₂ i₃ i₄ i₅ o).disc.framing
  let Eo5 (i₂ : (dec.r₂ i₁d).Outlet) (i₃ : (dec.r₃ i₁d i₂).Outlet)
      (i₄ : (dec.r₄ i₁d i₂ i₃).Outlet) (i₅ : (dec.r₅ i₁d i₂ i₃ i₄).Outlet) : Set M :=
    ⋃ o : (dec.r₆ i₁d i₂ i₃ i₄ i₅).Outlet,
      (C_t i₂ i₃ i₄ i₅ o).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
  let Ec4 (i₂ : (dec.r₂ i₁d).Outlet) (i₃ : (dec.r₃ i₁d i₂).Outlet) (i₄ : (dec.r₄ i₁d i₂ i₃).Outlet) : Set M :=
    ⋃ i₅ : (dec.r₅ i₁d i₂ i₃ i₄).Outlet, Ec5 i₂ i₃ i₄ i₅
  let Eo4 (i₂ : (dec.r₂ i₁d).Outlet) (i₃ : (dec.r₃ i₁d i₂).Outlet) (i₄ : (dec.r₄ i₁d i₂ i₃).Outlet) : Set M :=
    ⋃ i₅ : (dec.r₅ i₁d i₂ i₃ i₄).Outlet, Eo5 i₂ i₃ i₄ i₅
  let Ec3 (i₂ : (dec.r₂ i₁d).Outlet) (i₃ : (dec.r₃ i₁d i₂).Outlet) : Set M :=
    ⋃ i₄ : (dec.r₄ i₁d i₂ i₃).Outlet, Ec4 i₂ i₃ i₄
  let Eo3 (i₂ : (dec.r₂ i₁d).Outlet) (i₃ : (dec.r₃ i₁d i₂).Outlet) : Set M :=
    ⋃ i₄ : (dec.r₄ i₁d i₂ i₃).Outlet, Eo4 i₂ i₃ i₄
  let Ec2 (i₂ : (dec.r₂ i₁d).Outlet) : Set M :=
    ⋃ i₃ : (dec.r₃ i₁d i₂).Outlet, Ec3 i₂ i₃
  let Eo2 (i₂ : (dec.r₂ i₁d).Outlet) : Set M :=
    ⋃ i₃ : (dec.r₃ i₁d i₂).Outlet, Eo3 i₂ i₃
  let E_caps_h1d : Set M := ⋃ i₂ : (dec.r₂ i₁d).Outlet, Ec2 i₂
  let E_open_h1d : Set M := ⋃ i₂ : (dec.r₂ i₁d).Outlet, Eo2 i₂
  have hCt_cl : ∀ i₂ i₃ i₄ i₅ o, IsClosed (range (C_t i₂ i₃ i₄ i₅ o).disc.framing) := fun i₂ i₃ i₄ i₅ o => by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace StandardHandle := inferInstance
    exact (isCompact_range (C_t i₂ i₃ i₄ i₅ o).disc.framing.continuous).isClosed
  -- Stage 6 → Stage 5 (`d = 0 → 1`):
  have hSpec5 : ∀ (i₂ : (dec.r₂ i₁d).Outlet) (i₃ : (dec.r₃ i₁d i₂).Outlet)
      (i₄ : (dec.r₄ i₁d i₂ i₃).Outlet) (U₄ : Set complexTwoSpace),
      IsOpen U₄ → U₄ ⊆ T6.W → (dec.h₄ i₁d i₂ i₃ i₄).interiorSupport ⊆ U₄ →
      Disjoint U₄ (dec.h₄ i₁d i₂ i₃ i₄).attachingBoundary.support →
      (Z_avoid ∩ T6.Φ '' U₄ ⊆ T6.Φ '' (dec.h₄ i₁d i₂ i₃ i₄).support) →
      (∃ δ_z > 0, ∀ w : complexTwoSpace, |‖w.1‖ - 1| < δ_z → ‖w.2‖ < δ_z → w.2.im ≠ 0 →
        T6.Φ ((dec.h₄ i₁d i₂ i₃ i₄).attachingBoundary.chart w) ∉ Z_avoid) →
      P1BStep3ShiftedOuterLiftSpec (K := OG.obstacleWExt) 1 (dec.h₄ i₁d i₂ i₃ i₄) T6.W U₄ T6.Φ
        (Ec4 i₂ i₃ i₄) (Eo4 i₂ i₃ i₄) Z_avoid := by
    intro i₂ i₃ i₄ U₄ hU₄_o hU₄_W hU₄_int _ hZ4 hZcol4
    rw [dec.eq₅ i₁d i₂ i₃ i₄] at hU₄_int hZ4 hZcol4 ⊢
    have ha₃ : (Tower.attach (dec.r₃ i₁d i₂) (dec.h₃ i₁d i₂)).Admissible := dec.eq₃ i₁d i₂ ▸ ha₂.sub i₂
    have ha₄ : (Tower.attach (dec.r₄ i₁d i₂ i₃) (dec.h₄ i₁d i₂ i₃)).Admissible := dec.eq₄ i₁d i₂ i₃ ▸ ha₃.sub i₃
    have ha₅ : (Tower.attach (dec.r₅ i₁d i₂ i₃ i₄) (dec.h₅ i₁d i₂ i₃ i₄)).Admissible := dec.eq₅ i₁d i₂ i₃ i₄ ▸ ha₄.sub i₄
    have hs₅ : (Tower.attach (dec.r₅ i₁d i₂ i₃ i₄) (dec.h₅ i₁d i₂ i₃ i₄)).support ⊆ T6.W :=
      dec.eq₅ i₁d i₂ i₃ i₄ ▸ ((Tower.child_subset (dec.h₄ i₁d i₂ i₃) i₄).trans
        ((dec.eq₄ i₁d i₂ i₃ ▸ Tower.child_subset (dec.h₃ i₁d i₂) i₃).trans
          ((dec.eq₃ i₁d i₂ ▸ Tower.child_subset (dec.h₂ i₁d) i₂).trans (dec.eq₂ i₁d ▸ hs₂))))
    exact p1bStep3_shiftedOuter_tower_step (dec.r₅ i₁d i₂ i₃ i₄) (Set.nonempty_coe_sort.mp (dec.ne₅ i₁d i₂ i₃ i₄))
      (dec.h₅ i₁d i₂ i₃ i₄) ha₅ T6.openW T6.smooth T6.regular T6.injective hs₅ hW_K
      hU₄_o hU₄_W hU₄_int hZ4 hZcol4 (Ec5 i₂ i₃ i₄) (Eo5 i₂ i₃ i₄)
      (fun i₅ => isClosed_iUnion_of_finite fun o => hCt_cl i₂ i₃ i₄ i₅ o)
      (fun i₅ => iUnion_mono fun o => image_subset_range _ _)
      (fun i₅ => disjoint_iUnion_left.mpr fun o => (hCt_disj i₂ i₃ i₄ i₅ o).mono_right
        (image_mono (subset_union_right.trans subset_union_left)))
      (fun i₅ i₅' hne => disjoint_iUnion_left.mpr fun o => (hCt_disj i₂ i₃ i₄ i₅ o).mono_right
        (image_mono ((subset_iUnion (fun x : {x : (dec.r₅ i₁d i₂ i₃ i₄).Outlet // x ≠ i₅} =>
          (dec.h₅ i₁d i₂ i₃ i₄ x.1).support) ⟨i₅', hne.symm⟩).trans subset_union_right)))
      (fun i₅ U₅ hU₅_o hU₅_W hU₅_int hU₅_db hZ5 hZcol5 => by
        rw [dec.eq₆ i₁d i₂ i₃ i₄ i₅] at hU₅_int hU₅_db hZ5 hZcol5 ⊢
        have ha₆ : (Tower.attach (dec.r₆ i₁d i₂ i₃ i₄ i₅) (dec.h₆ i₁d i₂ i₃ i₄ i₅)).Admissible :=
          dec.eq₆ i₁d i₂ i₃ i₄ i₅ ▸ ha₅.sub i₅
        obtain ⟨hsupp6, hint6⟩ := p1bStep3_stage6_support_eq (dec.r₆ i₁d i₂ i₃ i₄ i₅) (dec.h₆ i₁d i₂ i₃ i₄ i₅) ha₆
          (dec.leaf₆ i₁d i₂ i₃ i₄ i₅)
        have hr₆_W : (dec.r₆ i₁d i₂ i₃ i₄ i₅).support ⊆ T6.W :=
          (Tower.stage _).trans (dec.eq₆ i₁d i₂ i₃ i₄ i₅ ▸ (Tower.child_subset (dec.h₅ i₁d i₂ i₃ i₄) i₅).trans hs₅)
        exact p1bStep3_shiftedOuter_stage6_base (dec.r₆ i₁d i₂ i₃ i₄ i₅) (dec.h₆ i₁d i₂ i₃ i₄ i₅)
          T6.openW T6.smooth T6.regular T6.injective hr₆_W hW_K
          hU₅_o hU₅_W (hint6 ▸ hU₅_int) hU₅_db hZ_cl (hsupp6 ▸ hZ5) hZcol5
          (C_t i₂ i₃ i₄ i₅) (hCt_col i₂ i₃ i₄ i₅)
          (fun o => (S0.cap7_open_base k _ k).mono (hCt_open i₂ i₃ i₄ i₅ o) (fun _ ⟨x, hx, hEq⟩ =>
            Or.inl ⟨x, Or.inl (by
              rw [dec.eq₁]; exact Tower.child_subset dec.h₁ i₁d (dec.eq₂ i₁d ▸
                Tower.child_subset (dec.h₂ i₁d) i₂ (dec.eq₃ i₁d i₂ ▸
                  Tower.child_subset (dec.h₃ i₁d i₂) i₃ (dec.eq₄ i₁d i₂ i₃ ▸
                    Tower.child_subset (dec.h₄ i₁d i₂ i₃) i₄ (dec.eq₅ i₁d i₂ i₃ i₄ ▸
                      Tower.child_subset (dec.h₅ i₁d i₂ i₃ i₄) i₅ (dec.eq₆ i₁d i₂ i₃ i₄ i₅ ▸
                        Tower.stage _ (Or.inl hx))))))), hEq⟩))
          (fun o => Disjoint.union_right
            ((S0.cap7_open_base k _ k).mono_left (hCt_open i₂ i₃ i₄ i₅ o))
            (disjoint_iUnion_right.mpr fun ⟨l, hlk⟩ =>
              ((S0.cap7_foreign_base k _ l hlk.symm).mono_left (image_subset_range _ _)).mono_left
                (hCt_open i₂ i₃ i₄ i₅ o))))
  -- Stage 5 → Stage 4 (`d = 1 → 2`):
  have hSpec4 : ∀ (i₂ : (dec.r₂ i₁d).Outlet) (i₃ : (dec.r₃ i₁d i₂).Outlet) (U₃ : Set complexTwoSpace),
      IsOpen U₃ → U₃ ⊆ T6.W → (dec.h₃ i₁d i₂ i₃).interiorSupport ⊆ U₃ →
      Disjoint U₃ (dec.h₃ i₁d i₂ i₃).attachingBoundary.support →
      (Z_avoid ∩ T6.Φ '' U₃ ⊆ T6.Φ '' (dec.h₃ i₁d i₂ i₃).support) →
      (∃ δ_z > 0, ∀ w : complexTwoSpace, |‖w.1‖ - 1| < δ_z → ‖w.2‖ < δ_z → w.2.im ≠ 0 →
        T6.Φ ((dec.h₃ i₁d i₂ i₃).attachingBoundary.chart w) ∉ Z_avoid) →
      P1BStep3ShiftedOuterLiftSpec (K := OG.obstacleWExt) 2 (dec.h₃ i₁d i₂ i₃) T6.W U₃ T6.Φ
        (Ec3 i₂ i₃) (Eo3 i₂ i₃) Z_avoid := by
    intro i₂ i₃ U₃ hU₃_o hU₃_W hU₃_int _ hZ3 hZcol3
    rw [dec.eq₄ i₁d i₂ i₃] at hU₃_int hZ3 hZcol3 ⊢
    have ha₃ : (Tower.attach (dec.r₃ i₁d i₂) (dec.h₃ i₁d i₂)).Admissible := dec.eq₃ i₁d i₂ ▸ ha₂.sub i₂
    have ha₄ : (Tower.attach (dec.r₄ i₁d i₂ i₃) (dec.h₄ i₁d i₂ i₃)).Admissible := dec.eq₄ i₁d i₂ i₃ ▸ ha₃.sub i₃
    have hs₄ : (Tower.attach (dec.r₄ i₁d i₂ i₃) (dec.h₄ i₁d i₂ i₃)).support ⊆ T6.W :=
      dec.eq₄ i₁d i₂ i₃ ▸ ((Tower.child_subset (dec.h₃ i₁d i₂) i₃).trans
        ((dec.eq₃ i₁d i₂ ▸ Tower.child_subset (dec.h₂ i₁d) i₂).trans (dec.eq₂ i₁d ▸ hs₂)))
    exact p1bStep3_shiftedOuter_tower_step (dec.r₄ i₁d i₂ i₃) (Set.nonempty_coe_sort.mp (dec.ne₄ i₁d i₂ i₃))
      (dec.h₄ i₁d i₂ i₃) ha₄ T6.openW T6.smooth T6.regular T6.injective hs₄ hW_K
      hU₃_o hU₃_W hU₃_int hZ3 hZcol3 (Ec4 i₂ i₃) (Eo4 i₂ i₃)
      (fun i₄ => isClosed_iUnion_of_finite fun i₅ => isClosed_iUnion_of_finite fun o => hCt_cl i₂ i₃ i₄ i₅ o)
      (fun i₄ => iUnion_mono fun i₅ => iUnion_mono fun o => image_subset_range _ _)
      (fun i₄ => disjoint_iUnion_left.mpr fun i₅ => disjoint_iUnion_left.mpr fun o =>
        (hCt_disj i₂ i₃ i₄ i₅ o).mono_right (image_mono (subset_union_right.trans
          (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
      (fun i₄ i₄' hne => disjoint_iUnion_left.mpr fun i₅ => disjoint_iUnion_left.mpr fun o =>
        (hCt_disj i₂ i₃ i₄ i₅ o).mono_right (image_mono ((subset_iUnion
          (fun x : {x : (dec.r₄ i₁d i₂ i₃).Outlet // x ≠ i₄} => (dec.h₄ i₁d i₂ i₃ x.1).support) ⟨i₄', hne.symm⟩).trans
            (subset_union_right.trans (subset_union_left.trans subset_union_left)))))
      (hSpec5 i₂ i₃)
  -- Stage 4 → Stage 3 (`d = 2 → 3`):
  have hSpec3 : ∀ (i₂ : (dec.r₂ i₁d).Outlet) (U₂ : Set complexTwoSpace),
      IsOpen U₂ → U₂ ⊆ T6.W → (dec.h₂ i₁d i₂).interiorSupport ⊆ U₂ →
      Disjoint U₂ (dec.h₂ i₁d i₂).attachingBoundary.support →
      (Z_avoid ∩ T6.Φ '' U₂ ⊆ T6.Φ '' (dec.h₂ i₁d i₂).support) →
      (∃ δ_z > 0, ∀ w : complexTwoSpace, |‖w.1‖ - 1| < δ_z → ‖w.2‖ < δ_z → w.2.im ≠ 0 →
        T6.Φ ((dec.h₂ i₁d i₂).attachingBoundary.chart w) ∉ Z_avoid) →
      P1BStep3ShiftedOuterLiftSpec (K := OG.obstacleWExt) 3 (dec.h₂ i₁d i₂) T6.W U₂ T6.Φ
        (Ec2 i₂) (Eo2 i₂) Z_avoid := by
    intro i₂ U₂ hU₂_o hU₂_W hU₂_int _ hZ2 hZcol2
    rw [dec.eq₃ i₁d i₂] at hU₂_int hZ2 hZcol2 ⊢
    have ha₃ : (Tower.attach (dec.r₃ i₁d i₂) (dec.h₃ i₁d i₂)).Admissible := dec.eq₃ i₁d i₂ ▸ ha₂.sub i₂
    have hs₃ : (Tower.attach (dec.r₃ i₁d i₂) (dec.h₃ i₁d i₂)).support ⊆ T6.W :=
      dec.eq₃ i₁d i₂ ▸ ((Tower.child_subset (dec.h₂ i₁d) i₂).trans (dec.eq₂ i₁d ▸ hs₂))
    exact p1bStep3_shiftedOuter_tower_step (dec.r₃ i₁d i₂) (Set.nonempty_coe_sort.mp (dec.ne₃ i₁d i₂))
      (dec.h₃ i₁d i₂) ha₃ T6.openW T6.smooth T6.regular T6.injective hs₃ hW_K
      hU₂_o hU₂_W hU₂_int hZ2 hZcol2 (Ec3 i₂) (Eo3 i₂)
      (fun i₃ => isClosed_iUnion_of_finite fun i₄ => isClosed_iUnion_of_finite fun i₅ =>
        isClosed_iUnion_of_finite fun o => hCt_cl i₂ i₃ i₄ i₅ o)
      (fun i₃ => iUnion_mono fun i₄ => iUnion_mono fun i₅ => iUnion_mono fun o => image_subset_range _ _)
      (fun i₃ => disjoint_iUnion_left.mpr fun i₄ => disjoint_iUnion_left.mpr fun i₅ =>
        disjoint_iUnion_left.mpr fun o => (hCt_disj i₂ i₃ i₄ i₅ o).mono_right (image_mono (subset_union_right.trans
          (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans
            (subset_union_left.trans subset_union_left)))))))
      (fun i₃ i₃' hne => disjoint_iUnion_left.mpr fun i₄ => disjoint_iUnion_left.mpr fun i₅ =>
        disjoint_iUnion_left.mpr fun o => (hCt_disj i₂ i₃ i₄ i₅ o).mono_right (image_mono ((subset_iUnion
          (fun x : {x : (dec.r₃ i₁d i₂).Outlet // x ≠ i₃} => (dec.h₃ i₁d i₂ x.1).support) ⟨i₃', hne.symm⟩).trans
            (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans
              (subset_union_left.trans subset_union_left)))))))
      (hSpec4 i₂)
  -- Stage 3 → Stage 2 (`extCollar`, `d = 3 → 4`):
  obtain ⟨η₀, hη₀_pos, hη₀_half, hη₀_sites⟩ := p1bStep3_sites_exists_eta (dec.r₂ i₁d).surface.sites
  let η_A : ℝ := min (η₀ / 2) (δ_z_top / 2)
  have hηA0 : 0 < η_A := lt_min (by positivity) (by positivity)
  have hηA_lt0 : η_A < η₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hηA1 : η_A < 1 / 2 := lt_trans hηA_lt0 hη₀_half
  have hηA_z : η_A < δ_z_top := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hηA_sites : ∀ p ∈ (dec.r₂ i₁d).surface.sites.sites, ‖p.center‖ + 2 * p.radius < 1 - η_A :=
    fun p hp => by linarith [hη₀_sites p hp]
  let δ_A : ℝ := min (1 / 8 : ℝ) (η_A / 8)
  have hδA0 : 0 < δ_A := lt_min (by norm_num) (by positivity)
  have hδA_η : δ_A ≤ η_A / 8 := min_le_right _ _
  have hδA8 : δ_A ≤ 1 / 8 := min_le_left _ _
  let Λ_A : ℝ := 1 / 2
  obtain ⟨ρ_max_A, K_body_A, K_ext_A, hρmaxA_pos, hKbA_cpt, hKbA_sub, hKextA_cpt, hKextA_sub, hExtLift⟩ :=
    p1bStep3_shiftedOuter_extCollar_step (dec.r₂ i₁d) (Set.nonempty_coe_sort.mp (dec.ne₂ i₁d))
      (dec.h₂ i₁d) ha₂ T6.openW T6.smooth T6.regular T6.injective hs₂ hW_K
      hUh1d_o hUh1d_W (dec.eq₂ i₁d ▸ hUh1d_int) hZ_in_Uh1d Ec2 Eo2
      (fun i₂ => isClosed_iUnion_of_finite fun i₃ => isClosed_iUnion_of_finite fun i₄ =>
        isClosed_iUnion_of_finite fun i₅ => isClosed_iUnion_of_finite fun o => hCt_cl i₂ i₃ i₄ i₅ o)
      (fun i₂ => iUnion_mono fun i₃ => iUnion_mono fun i₄ => iUnion_mono fun i₅ =>
        iUnion_mono fun o => image_subset_range _ _)
      (fun i₂ => disjoint_iUnion_left.mpr fun i₃ => disjoint_iUnion_left.mpr fun i₄ =>
        disjoint_iUnion_left.mpr fun i₅ => disjoint_iUnion_left.mpr fun o =>
          (hCt_disj i₂ i₃ i₄ i₅ o).mono_right (image_mono (subset_union_right.trans
            (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans
              (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))))))
      (fun i₂ i₂' hne => disjoint_iUnion_left.mpr fun i₃ => disjoint_iUnion_left.mpr fun i₄ =>
        disjoint_iUnion_left.mpr fun i₅ => disjoint_iUnion_left.mpr fun o =>
          (hCt_disj i₂ i₃ i₄ i₅ o).mono_right (image_mono ((subset_iUnion
            (fun x : {x : (dec.r₂ i₁d).Outlet // x ≠ i₂} => (dec.h₂ i₁d x.1).support) ⟨i₂', hne.symm⟩).trans
              (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans
                (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))))))
      hSpec3 hηA0 hηA1 hηA_sites hδA0 hδA_η (by norm_num : (0 : ℝ) < Λ_A) (by norm_num : Λ_A ≤ 1 / 2)
      hδzt_pos hηA_z hZ_strict_top
  have hEc_room : E_caps_h1d ⊆ (Room0 \ OG.obstacleWExt) \ Z_forBase := by
    refine iUnion_subset fun i₂ => iUnion_subset fun i₃ => iUnion_subset fun i₄ =>
      iUnion_subset fun i₅ => iUnion_subset fun o => ?_
    intro y hy
    have hy0 := hCt_rng i₂ i₃ i₄ i₅ o hy
    refine ⟨p1bStep3_step0_cap7_framing_sub_Room0 S0 k _ hy0, fun hfor => ?_⟩
    rcases mem_iUnion.mp hfor with ⟨⟨l, hlk⟩, hyl⟩
    exact Set.disjoint_left.mp (S0.cap7_foreign_base k _ l hlk.symm) hy0 hyl
  have hEo_base : Disjoint E_open_h1d T6.baseCarrier :=
    disjoint_iUnion_left.mpr fun i₂ => disjoint_iUnion_left.mpr fun i₃ =>
      disjoint_iUnion_left.mpr fun i₄ => disjoint_iUnion_left.mpr fun i₅ =>
        disjoint_iUnion_left.mpr fun o => (S0.cap7_open_base k _ k).mono_left (hCt_open i₂ i₃ i₄ i₅ o)
  have hKE_disj_r1 : Disjoint (T6.Φ '' K_body_A ∪ K_ext_A) (T6.Φ '' dec.r₁.surface.image) := by
    refine Disjoint.union_left ?_ (hEo_base.mono hKextA_sub fun _ ⟨x, hx, rfl⟩ =>
      Or.inl ⟨x, Or.inl (dec.eq₁ ▸ Tower.stage dec.h₁ (Or.inl hx)), rfl⟩)
    rw [Set.disjoint_left]; rintro _ ⟨x, hxK, rfl⟩ ⟨y, hyr, hEq⟩
    have hr1_W : dec.r₁.surface.image ⊆ T6.W := (subset_union_left.trans (Tower.stage dec.h₁)).trans hs₁
    have hxy := T6.injective (hUh1d_W (hKbA_sub hxK)) (hr1_W hyr) hEq
    exact Set.disjoint_left.mp hUh1d_disj_r1 (hKbA_sub hxK) (hxy ▸ Or.inl hyr)
  refine ⟨U_h1d, E_caps_h1d, E_open_h1d, η_A, δ_A, Λ_A, ρ_max_A, K_body_A, K_ext_A,
    hUh1d_o, hUh1d_W, hUh1d_int, hUh1d_disj_r1, hUh1d_disj_sib,
    hKbA_cpt, hKbA_sub, hKextA_cpt, hKextA_sub, hEc_room, hEo_base, hKE_disj_r1,
    hηA0, hηA1, hηA_sites, hδA0, hδA_η, hδA8, by norm_num, by norm_num, hρmaxA_pos, ?_⟩
  intro ρ_base hρ0 hρ_lt b TW hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id sgn hsgn hb_eq
  obtain ⟨G_A, η_col, hηcol0, hηcol_le, hGA_col, hGA_W, hGA_zone, _, hSh⟩ :=
    hExtLift ρ_base hρ0 hρ_lt hTW_cd hTW_bij hTW_inj hTW_norm hTW_snd hTW_id hsgn hb_eq
  exact ⟨G_A, η_col, hηcol0, hηcol_le, hGA_col, hGA_W, hGA_zone, hSh⟩

end Step0DualTowerLift

/-! ## Section 3 — Target Stage-2 Surface Collar Cover (`p1bStep3_step0_r2_collar_cover`) -/

section Stage2CollarCover

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Partitions `T6.Φ '' (dec.r₂ i₁).surface.image` into a compact inner subset `K_r2_cut`
strictly disjoint from `S.torusMap j '' modelPuncturedTorus4D`, `S_B.toThickened.coreSurface`,
and `S.toThickened.thickening`! -/
theorem p1bStep3_step0_r2_collar_cover
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet)
    {b₁ : FramedDiskBoundary M OG.obstacleWExt}
    (S₁ : SmoothModelSurfaceStage4D b₁) (j₁ : Fin S₁.toThickened.genus)
    {b_B : FramedDiskBoundary M OG.obstacleWExt}
    (S_B : SmoothModelSurfaceStage4D b_B)
    {ρ_tor Λ_B δ_B ρ_tube1 : ℝ}
    (hρ0 : 0 < ρ_tor) (hρ_le : ρ_tor ≤ 1 / (16 * Real.pi))
    (hΛ0 : 0 < Λ_B) (hΛ2 : Λ_B ≤ 1 / 2)
    (hδ0 : 0 < δ_B) (hδ8 : δ_B ≤ 1 / 8)
    (hρ_tube1 : 2 * ρ_tor < ρ_tube1)
    {e_r1 : OpenPartialHomeomorph (dec.r₁.surface.sites.ambientSurface × ℂ) complexTwoSpace}
    {U_surf1 : Set dec.r₁.surface.sites.ambientSurface}
    (he1_eq : ⇑e_r1 = dec.r₁.surface.chart)
    (hsurf1_sub : dec.r₁.surface.sites.surface ⊆ U_surf1)
    (htube1_sub : U_surf1 ×ˢ ball (0 : ℂ) ρ_tube1 ⊆ e_r1.source ∩ dec.r₁.surface.chart ⁻¹' T6.W)
    (hS1_tor : ∀ z : Euc4, S₁.torusMap j₁ z =
      T6.Φ (dec.r₁.surface.chart (Prod.map (dec.r₁.surface.sites.torusInclusion i₁.1.1.1) id
        (p1bStep3_oaiTorusPinchedMapSigned (2 * Real.pi * ρ_tor) ρ_tor 1 z))))
    (hS1_torNorm : ∀ (t : twoTorus) (w : ℂ), t ∈ puncturedTorus →
      T6.Φ (dec.r₁.surface.chart (dec.r₁.surface.sites.torusInclusion i₁.1.1.1 t, w)) ∈
        S₁.torusMap j₁ '' modelPuncturedTorus4D → ‖w‖ < ρ_tube1 → ‖w‖ ≤ ρ_tor)
    {δ_germ1 : ℝ} (hδg1_pos : 0 < δ_germ1)
    (hδg1_eq : ∀ z : ℂ, 1 - δ_germ1 ≤ ‖z‖ → ‖z‖ ≤ 1 →
      (dec.r₂ i₁).surface.attachingBoundary.chart (z, 0) =
        dec.r₁.surface.chart (dec.r₁.surface.sites.outletChart i₁.1.1.1 i₁.1.2 1 (z, 0)))
    (hρ_germ1 : ρ_tor * (1 + Λ_B * (δ_B / 4)) < δ_germ1)
    (hSB_zero : ∀ u : Euc2, 1 - δ_B / 4 < ‖u‖ → ‖u‖ < 1 →
      let hu_ne : ‖u‖ ≠ 0 := by linarith only [hδ8, ‹1 - δ_B / 4 < ‖u‖›]
      let hdir : ‖‖u‖⁻¹ • u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith only [hδ8, ‹1 - δ_B / 4 < ‖u‖›]),
          inv_mul_cancel₀ hu_ne]
      let z_u : ℂ := (1 - ρ_tor * (1 + Λ_B * (1 - ‖u‖))) •
        (p1bStep3_pinchBridgeCircle (2 * Real.pi * ρ_tor)
          (unitCircleEquivBoundaryS1_A9.symm ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.mpr hdir⟩)).val
      T6.Φ ((dec.r₂ i₁).surface.attachingBoundary.chart (z_u, 0)) = S_B.baseMap (euc2ProdToEuc4 (u, 0)))
    (hS1_tor_disj_in : ∀ {K_in : Set complexTwoSpace}, IsCompact K_in →
      K_in ⊆ (dec.r₂ i₁).surface.interiorImage →
      Disjoint (T6.Φ '' K_in) (S₁.torusMap j₁ '' modelPuncturedTorus4D) →
      Disjoint (T6.Φ '' K_in) (S₁.torusMap j₁ '' modelPuncturedTorus4D)) :
    let S : SmoothModelSurfaceStage4D (match i₁.1.2 with | .second => b₁ | .first => b₁.p1bStep3A_negV) :=
      match i₁.1.2 with | .second => S₁ | .first => S₁.p1bStep3A_swapAB
    let j : Fin S.toThickened.genus := j₁.cast (by cases i₁.1.2 <;> rfl)
    ∃ K_r2_cut : Set M,
      IsClosed K_r2_cut ∧
      Disjoint K_r2_cut (S.torusMap j '' modelPuncturedTorus4D) ∧
      T6.Φ '' (dec.r₂ i₁).surface.image ⊆
        K_r2_cut ∪ S_B.toThickened.coreSurface ∪ S.toThickened.thickening := by
  classical
  intro S j
  have _ := hS1_tor_disj_in
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have hs₁ : (Tower.attach dec.r₁ dec.h₁).support ⊆ T6.W := dec.eq₁ ▸ (subset_union_left.trans T6.base_sub)
  have hr₂_W : (dec.r₂ i₁).surface.image ⊆ T6.W :=
    ((subset_union_left.trans (Tower.stage (dec.h₂ i₁))).trans
      (dec.eq₂ i₁ ▸ Tower.child_subset dec.h₁ i₁)).trans hs₁
  let r_cut : ℝ := ρ_tor * (1 + Λ_B * (δ_B / 4))
  have hrcut_pos : 0 < r_cut := by dsimp [r_cut]; positivity
  have hrcut_lt : r_cut < min δ_germ1 (ρ_tube1 / 2) := lt_min hρ_germ1 (by
    dsimp [r_cut]
    have : Λ_B * (δ_B / 4) ≤ 1 := by nlinarith
    nlinarith)
  let r_mid : ℝ := (ρ_tor + r_cut) / 2
  have hrmid_gt : ρ_tor < r_mid := by
    dsimp [r_mid, r_cut]; have : 0 < ρ_tor * (Λ_B * (δ_B / 4)) := by positivity; linarith
  have hrmid_lt : r_mid < r_cut := by
    dsimp [r_mid, r_cut]; have : 0 < ρ_tor * (Λ_B * (δ_B / 4)) := by positivity; linarith
  -- Split `(dec.r₂ i₁).surface.image` at width `r_mid`:
  let U_band : Set complexTwoSpace :=
    (dec.r₂ i₁).surface.attachingBoundary.chart '' ({z : ℂ | 1 - r_mid < ‖z‖ ∧ ‖z‖ ≤ 1} ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hUband_open_rel : IsCompact ((dec.r₂ i₁).surface.image \ U_band) := by
    obtain ⟨K_in0, hKin0_cpt, hKin0_int, hKin0_split⟩ :=
      p1bStep3_towerSupport_split (T := Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)) (dec.eq₂ i₁ ▸ ha₁.sub i₁) hrmid_lt
    -- `image \ U_band = (image ∩ K_in0) ∪ chart '' ({1 - r_cut ≤ ‖z‖ ≤ 1 - r_mid} × {0})`!
    have hEq : (dec.r₂ i₁).surface.image \ U_band =
        ((dec.r₂ i₁).surface.image ∩ K_in0) \ U_band ∪
        ((dec.r₂ i₁).surface.attachingBoundary.chart ''
          ({z : ℂ | 1 - r_cut ≤ ‖z‖ ∧ ‖z‖ ≤ 1 - r_mid} ×ˢ ({(0 : ℂ)} : Set ℂ))) \ U_band := by
      ext x; constructor
      · rintro ⟨hxI, hnx⟩
        rcases hKin0_split x (Tower.stage _ (Or.inl hxI)) with hxK | ⟨z, hlo, hhi, rfl⟩
        · exact Or.inl ⟨⟨hxI, hxK⟩, hnx⟩
        · by_cases hgt : 1 - r_mid < ‖z‖
          · exact absurd ⟨(z, 0), ⟨⟨hgt, hhi⟩, rfl⟩, rfl⟩ hnx
          · exact Or.inr ⟨⟨(z, 0), ⟨⟨hlo.le, not_lt.mp hgt⟩, rfl⟩, rfl⟩, hnx⟩
      · rintro (⟨⟨hxI, _⟩, hnx⟩ | ⟨⟨⟨z, w⟩, ⟨⟨hlo, hhi⟩, hw⟩, rfl⟩, hnx⟩)
        · exact ⟨hxI, hnx⟩
        · have hw0 : w = 0 := hw; subst hw0
          have hmem : (dec.r₂ i₁).surface.attachingBoundary.chart (z, 0) ∈ (dec.r₂ i₁).surface.image := by
            have hz1 : ‖z‖ ≤ 1 := by linarith
            rw [hδg1_eq z (by linarith) hz1, fplus_outletChart_zero_eq]
            have h1 : (dec.r₂ i₁).surface.attachingBoundary.chart (z, 0) ∈ (dec.r₂ i₁).surface.image := by
              have hch : (dec.r₂ i₁).surface.attachingBoundary.chart (z, 0) =
                  (dec.r₂ i₁).surface.parametrization ((dec.r₂ i₁).surface.sites.planeInclusion z) := by
                rw [(dec.r₂ i₁).surface.attachingBoundary_eq]; rfl
              sorry
            exact h1
          exact ⟨hmem, hnx⟩
    sorry
  sorry

end Stage2CollarCover

end Poincare4DModern.Core
