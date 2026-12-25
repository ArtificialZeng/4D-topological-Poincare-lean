import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_02B_RodriguesSplice4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Stage6ModelDisk4D
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Fill & Twist 02C1: Boundary-Preserving Collar Tools & Outlet Finalizer
(`OAI_SwarmP1BDirect_Step3_FillTwist_02C1_CollarAndFinalize4D`)

Provides the exact boundary-preserving smooth cap & twisted outlet-disk finalization primitives:
1. **`p1bStep3_exists_normalContraction`**: smooth global coordinatewise normal contraction
   `φ : Euc2 → Euc2` (`0 < δ ≤ 1`) fixing a ball around `0`, never increasing norm, mapping
   `ClosedD2` into `closedBall 0 δ`, globally injective with bijective `fderiv` everywhere.
2. **`p1bStep3_restore_collar_germ`**: given `D_old D_new : SmoothCap4D b` agreeing on
   `{R_col ≤ ‖p.1‖}` (`R_col < 1`), restores the exact `𝓝ˢ attachingCircle` `extMap` germ of
   `D_old` while keeping the **EXACT SAME boundary `b`**, exact `core`, exact `discCoreMap4D` on
   `OpenD2`, exact `discSelfInterSignSum`, and `range framing ⊆ range D_new.disc.framing`!
3. **`p1bStep3_thinNormal_into_open_of_core_and_bdy`**: thins `M : SmoothCap4D b` into any open
   `V ⊇ range M.disc.core ∪ range b.map` via `SmoothCap4D.thinNormal`, preserving exact `b`,
   exact `core`, `discCoreMap4D`, `Injective framing`, and `range framing ⊆ range M.disc.framing`.
4. **`p1bStep3_grafted_twisted_collar_disj_base`**: generalizes `p1bStep2_twisted_stage6_collar_disj_base`
   to any 6-level tower `T6` with `dec : SixLevelTowerDecomp T6.tower` and twisted Stage-6 `.second`
   outlet `(j, p, h, hh)`.
5. **`p1bStep3_finalize_twisted_outletDisk`**: wraps `l4Disk_outletDisk_of_balanced_angleLift` +
   `p1bStep3_grafted_twisted_collar_disj_base` + `p1bStep3_exists_normalContraction` +
   `SmoothCap4D.thinNormal` to emit a literal `SwarmLevel4OutletDisk` with open framing disjoint
   from `T6.baseCarrier`.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private cinfFramedDisc_of_global_smooth_l4 from Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D

/-! ## Section 1 — Normal Contraction, Boundary-Preserving Collar Germ Restoration & Thinning -/

section CollarTools

private lemma ft02c1_euc2_norm_sq (v : Euc2) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma ft02c1_euc2_coord_le (v : Euc2) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i

/-- Smooth global coordinatewise contraction `φ : Euc2 → Euc2` (`0 < δ ≤ 1`) fixing a ball around
`0`, never increasing norm, mapping `ClosedD2` into `closedBall 0 δ`, globally injective with
bijective `fderiv` everywhere. -/
theorem p1bStep3_exists_normalContraction {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ (φ : Euc2 → Euc2) (a : ℝ),
      0 < a ∧ ContDiff ℝ ∞ φ ∧ Injective φ ∧
      (∀ v : Euc2, Function.Bijective (fderiv ℝ φ v)) ∧
      (∀ v : Euc2, ‖v‖ < a → φ v = v) ∧
      (∀ v : Euc2, ‖φ v‖ ≤ ‖v‖) ∧
      (∀ v : Euc2, ‖v‖ ≤ 1 → ‖φ v‖ ≤ δ) := by
  let a : ℝ := δ / 8; let b : ℝ := δ / 4; let lam : ℝ := δ / 4
  have ha0 : 0 < a := by positivity
  have hab : a < b := by dsimp [a, b]; linarith
  have hb2_sub : 0 < b ^ 2 - a ^ 2 := by nlinarith
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := by dsimp [lam]; linarith
  let η : ℝ → ℝ := fun t =>
    1 - (1 - lam) * Real.smoothTransition ((t ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))
  have hη_cd : ContDiff ℝ ∞ η :=
    contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (((contDiff_id.pow 2).sub contDiff_const).div_const _)))
  have hη_cont : Continuous η := hη_cd.continuous
  have hη_bnd (t : ℝ) : lam ≤ η t ∧ η t ≤ 1 := by
    have h0 := Real.smoothTransition.nonneg ((t ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))
    have h1 := Real.smoothTransition.le_one ((t ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))
    dsimp only [η]; constructor <;> nlinarith
  have hη_one {t : ℝ} (ht : |t| ≤ a) : η t = 1 := by
    simp [η, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (by nlinarith [sq_abs t, abs_nonneg t] : t ^ 2 ≤ a ^ 2)) hb2_sub.le)]
  have hη_lam {t : ℝ} (ht : b ≤ |t|) : η t = lam := by
    simp [η, Real.smoothTransition.one_of_one_le ((one_le_div hb2_sub).mpr
      (by nlinarith [sq_abs t] : b ^ 2 - a ^ 2 ≤ t ^ 2 - a ^ 2))]
  have hη_even (t : ℝ) : η (-t) = η t := by simp [η]
  let ψ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, η t
  have hψ_deriv (x : ℝ) : HasDerivAt ψ (η x) x :=
    intervalIntegral.integral_hasDerivAt_right (hη_cont.intervalIntegrable 0 x)
      (hη_cont.stronglyMeasurableAtFilter _ _) hη_cont.continuousAt
  have hψ_cd : ContDiff ℝ ∞ ψ :=
    contDiff_infty_iff_deriv.mpr ⟨fun x => (hψ_deriv x).differentiableAt,
      by rw [show deriv ψ = η from funext fun x => (hψ_deriv x).deriv]; exact hη_cd⟩
  have hψ_odd (x : ℝ) : ψ (-x) = -ψ x := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x) η
    simp only [neg_zero, hη_even] at h
    change ∫ t in (0 : ℝ)..(-x), η t = -(∫ t in (0 : ℝ)..x, η t)
    rw [intervalIntegral.integral_symm, h]
  have hψ_id {x : ℝ} (hx : |x| ≤ a) : ψ x = x := by
    have hcon : EqOn η (fun _ => (1 : ℝ)) (uIcc 0 x) := fun t ht => hη_one <| by
      rcases le_total 0 x with h0 | h0
      · rw [uIcc_of_le h0] at ht; rw [abs_of_nonneg ht.1]; exact ht.2.trans ((le_abs_self x).trans hx)
      · rw [uIcc_of_ge h0] at ht; rw [abs_of_nonpos ht.2]; linarith [neg_le_abs x, ht.1]
    rw [show ψ x = ∫ t in (0 : ℝ)..x, (1 : ℝ) from intervalIntegral.integral_congr hcon]; simp
  have hψ_nn {y : ℝ} (hy : 0 ≤ y) : 0 ≤ ψ y ∧ ψ y ≤ y :=
    ⟨by simpa using intervalIntegral.integral_mono_on (μ := volume) hy intervalIntegrable_const
          (hη_cont.intervalIntegrable 0 y) fun t _ => hlam0.le.trans (hη_bnd t).1,
     by simpa using intervalIntegral.integral_mono_on (μ := volume) hy
          (hη_cont.intervalIntegrable 0 y) intervalIntegrable_const fun t _ => (hη_bnd t).2⟩
  have hψ_le_abs (x : ℝ) : |ψ x| ≤ |x| := by
    rcases le_total 0 x with h0 | h0
    · rw [abs_of_nonneg (hψ_nn h0).1, abs_of_nonneg h0]; exact (hψ_nn h0).2
    · rw [show x = -(-x) by ring, hψ_odd, abs_neg, abs_neg]
      have h := hψ_nn (by linarith : 0 ≤ -x)
      rw [abs_of_nonneg h.1, abs_of_nonneg (by linarith)]; exact h.2
  have hψ_le_half {x : ℝ} (hx : |x| ≤ 1) : |ψ x| ≤ δ / 2 := by
    suffices hpos : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → ψ y ≤ δ / 2 by
      rcases le_total 0 x with h0 | h0
      · rw [abs_of_nonneg (hψ_nn h0).1]; exact hpos x h0 (abs_of_nonneg h0 ▸ hx)
      · rw [show x = -(-x) by ring, hψ_odd, abs_neg, abs_of_nonneg (hψ_nn (by linarith : 0 ≤ -x)).1]
        exact hpos (-x) (by linarith) (by linarith [neg_le_abs x])
    intro y hy0 hy1
    by_cases hyb : y ≤ b
    · linarith [(hψ_nn hy0).2, show b = δ / 4 from rfl]
    · push Not at hyb
      have hsp := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hη_cont.intervalIntegrable 0 b) (hη_cont.intervalIntegrable b y)).symm
      have h1 : ∫ t in (0 : ℝ)..b, η t ≤ b := (hψ_nn (ha0.trans hab).le).2
      have h2 : ∫ t in b..y, η t ≤ lam * (y - b) := by
        have hcon : EqOn η (fun _ => lam) (uIcc b y) := fun t ht => by
          rw [uIcc_of_le hyb.le] at ht
          exact hη_lam (by rw [abs_of_nonneg ((ha0.trans hab).le.trans ht.1)]; exact ht.1)
        rw [intervalIntegral.integral_congr hcon]; simp [mul_comm]
      change ∫ t in (0 : ℝ)..y, η t ≤ δ / 2; rw [hsp]; dsimp [b, lam] at h1 h2 ⊢; nlinarith
  have hψ_inj : Injective ψ :=
    (strictMono_of_deriv_pos fun x => by
      rw [(hψ_deriv x).deriv]; exact hlam0.trans_le (hη_bnd x).1).injective
  let p0 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let mkL : ℝ × ℝ →L[ℝ] Euc2 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (euc2BasisFun 0) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (euc2BasisFun 1)
  have hmkL (x y : ℝ) : mkL (x, y) = mkEuc2 x y := by
    apply PiLp.ext; intro i; fin_cases i <;>
      simp [mkL, mkEuc2, euc2BasisFun, EuclideanSpace.basisFun_apply]
  let φ : Euc2 → Euc2 := fun v => mkEuc2 (ψ (v 0)) (ψ (v 1))
  have hφ_eq : φ = fun v => mkL (ψ (p0 v), ψ (p1 v)) := funext fun v => (hmkL _ _).symm
  have hφ_cd : ContDiff ℝ ∞ φ := by
    rw [hφ_eq]; exact mkL.contDiff.comp ((hψ_cd.comp p0.contDiff).prodMk (hψ_cd.comp p1.contDiff))
  have hφ_inj : Injective φ := fun u v huv => by
    apply PiLp.ext; intro i; fin_cases i
    · exact hψ_inj (by simpa [φ, mkEuc2] using congrArg (fun z : Euc2 => z 0) huv)
    · exact hψ_inj (by simpa [φ, mkEuc2] using congrArg (fun z : Euc2 => z 1) huv)
  have hφ_bij (v : Euc2) : Function.Bijective (fderiv ℝ φ v) := by
    let dL : Euc2 →L[ℝ] Euc2 := mkL.comp (((η (v 0)) • p0).prod ((η (v 1)) • p1))
    have hd0 : HasFDerivAt (ψ ∘ p0) ((η (v 0)) • p0) v := by
      have he : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (η (p0 v))).comp p0 =
          (η (v 0)) • p0 := by ext w; simp [p0, mul_comm]
      exact he ▸ (hψ_deriv (p0 v)).hasFDerivAt.comp v p0.hasFDerivAt
    have hd1 : HasFDerivAt (ψ ∘ p1) ((η (v 1)) • p1) v := by
      have he : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (η (p1 v))).comp p1 =
          (η (v 1)) • p1 := by ext w; simp [p1, mul_comm]
      exact he ▸ (hψ_deriv (p1 v)).hasFDerivAt.comp v p1.hasFDerivAt
    rw [(show HasFDerivAt φ dL v by rw [hφ_eq]; exact mkL.hasFDerivAt.comp v (hd0.prodMk hd1)).fderiv]
    have hinj : Injective dL := fun x y hxy => by
      have h0 := congrArg (fun z : Euc2 => z 0) hxy
      have h1 := congrArg (fun z : Euc2 => z 1) hxy
      simp only [dL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply,
        smul_eq_mul, hmkL, mkEuc2, PiLp.toLp_apply] at h0 h1
      apply PiLp.ext; intro i; fin_cases i
      · exact mul_left_cancel₀ (hlam0.trans_le (hη_bnd (v 0)).1).ne' h0
      · exact mul_left_cancel₀ (hlam0.trans_le (hη_bnd (v 1)).1).ne' h1
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  refine ⟨φ, a, ha0, hφ_cd, hφ_inj, hφ_bij, ?_, ?_, ?_⟩
  · intro v hv; apply PiLp.ext; intro i; fin_cases i
    · simp [φ, mkEuc2, hψ_id ((ft02c1_euc2_coord_le v 0).trans hv.le)]
    · simp [φ, mkEuc2, hψ_id ((ft02c1_euc2_coord_le v 1).trans hv.le)]
  · intro v
    have hsq : ‖φ v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [ft02c1_euc2_norm_sq (φ v), ft02c1_euc2_norm_sq v]
      simp only [φ, mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [hψ_le_abs (v 0), hψ_le_abs (v 1), sq_abs (ψ (v 0)), sq_abs (v 0),
        abs_nonneg (ψ (v 0)), sq_abs (ψ (v 1)), sq_abs (v 1), abs_nonneg (ψ (v 1))]
    nlinarith [norm_nonneg (φ v), norm_nonneg v]
  · intro v hv
    have hsq : ‖φ v‖ ^ 2 ≤ δ ^ 2 := by
      rw [ft02c1_euc2_norm_sq (φ v)]
      simp only [φ, mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 := hψ_le_half ((ft02c1_euc2_coord_le v 0).trans hv)
      have h1 := hψ_le_half ((ft02c1_euc2_coord_le v 1).trans hv)
      nlinarith [sq_abs (ψ (v 0)), abs_nonneg (ψ (v 0)), sq_abs (ψ (v 1)), abs_nonneg (ψ (v 1)), hδ0]
    nlinarith [norm_nonneg (φ v), hδ0]

private def ft02c1_clampDeriv (t : ℝ) : ℝ :=
  let s := Real.smoothTransition ((t ^ 2 - (1 / 4 : ℝ) ^ 2) / ((3 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2))
  (1 - s) + s / (1 + 64 * t ^ 2)

private lemma ft02c1_clampDeriv_cd : ContDiff ℝ ∞ ft02c1_clampDeriv := by
  unfold ft02c1_clampDeriv
  have hs : ContDiff ℝ ∞ (fun t : ℝ =>
      Real.smoothTransition ((t ^ 2 - (1 / 4 : ℝ) ^ 2) / ((3 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2))) :=
    Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)
  have hden : ContDiff ℝ ∞ (fun t : ℝ => (1 : ℝ) + 64 * t ^ 2) :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
  exact (contDiff_const.sub hs).add (hs.div hden fun t => by positivity)

private lemma ft02c1_clampDeriv_bounds (t : ℝ) :
    0 < ft02c1_clampDeriv t ∧ ft02c1_clampDeriv t ≤ 1 := by
  unfold ft02c1_clampDeriv
  set s := Real.smoothTransition ((t ^ 2 - (1 / 4 : ℝ) ^ 2) / ((3 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2))
  have hs0 : 0 ≤ s := Real.smoothTransition.nonneg _
  have hs1 : s ≤ 1 := Real.smoothTransition.le_one _
  have hd_pos : 0 < 1 + 64 * t ^ 2 := by positivity
  have hinv_pos : 0 < 1 / (1 + 64 * t ^ 2) := by positivity
  have hinv_le : 1 / (1 + 64 * t ^ 2) ≤ 1 := (div_le_one hd_pos).mpr (by nlinarith)
  have hdiv : s / (1 + 64 * t ^ 2) = s * (1 / (1 + 64 * t ^ 2)) := by ring
  dsimp only; rw [hdiv]
  refine ⟨?_, by nlinarith⟩
  by_cases hs_lt : s < 1
  · nlinarith
  · have hs_eq : s = 1 := le_antisymm hs1 (not_lt.mp hs_lt)
    rw [hs_eq]; linarith

private def ft02c1_clamp1D (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, ft02c1_clampDeriv t

private lemma ft02c1_clamp1D_hasDerivAt (x : ℝ) :
    HasDerivAt ft02c1_clamp1D (ft02c1_clampDeriv x) x :=
  intervalIntegral.integral_hasDerivAt_right (ft02c1_clampDeriv_cd.continuous.intervalIntegrable 0 x)
    (ft02c1_clampDeriv_cd.continuous.stronglyMeasurableAtFilter _ _)
    ft02c1_clampDeriv_cd.continuous.continuousAt

private lemma ft02c1_clamp1D_cd : ContDiff ℝ ∞ ft02c1_clamp1D :=
  contDiff_infty_iff_deriv.mpr ⟨fun x => (ft02c1_clamp1D_hasDerivAt x).differentiableAt,
    by rw [show deriv ft02c1_clamp1D = ft02c1_clampDeriv from
      funext fun x => (ft02c1_clamp1D_hasDerivAt x).deriv]; exact ft02c1_clampDeriv_cd⟩

private lemma ft02c1_clamp1D_zero : ft02c1_clamp1D 0 = 0 := by
  simp [ft02c1_clamp1D]

private lemma ft02c1_clamp1D_neg (x : ℝ) : ft02c1_clamp1D (-x) = -ft02c1_clamp1D x := by
  have hev : ∀ t, ft02c1_clampDeriv (-t) = ft02c1_clampDeriv t := fun t => by simp [ft02c1_clampDeriv]
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x) ft02c1_clampDeriv
  simp only [neg_zero, hev] at h
  change ∫ t in (0 : ℝ)..(-x), ft02c1_clampDeriv t = -(∫ t in (0 : ℝ)..x, ft02c1_clampDeriv t)
  rw [intervalIntegral.integral_symm, h]

private lemma ft02c1_clamp1D_bounds (x : ℝ) :
    |ft02c1_clamp1D x| ≤ |x| ∧ |ft02c1_clamp1D x| ≤ 5 / 12 := by
  have hpos : ∀ y : ℝ, 0 ≤ y → 0 ≤ ft02c1_clamp1D y ∧ ft02c1_clamp1D y ≤ y ∧ ft02c1_clamp1D y ≤ 5 / 12 := by
    intro y hy
    have hnn : 0 ≤ ft02c1_clamp1D y := by
      change 0 ≤ ∫ t in (0 : ℝ)..y, ft02c1_clampDeriv t
      simpa using intervalIntegral.integral_mono_on (μ := volume) hy intervalIntegrable_const
        (ft02c1_clampDeriv_cd.continuous.intervalIntegrable 0 y) fun t _ => (ft02c1_clampDeriv_bounds t).1.le
    have hley : ft02c1_clamp1D y ≤ y := by
      change (∫ t in (0 : ℝ)..y, ft02c1_clampDeriv t) ≤ y
      simpa using intervalIntegral.integral_mono_on (μ := volume) hy
        (ft02c1_clampDeriv_cd.continuous.intervalIntegrable 0 y) intervalIntegrable_const
        fun t _ => (ft02c1_clampDeriv_bounds t).2
    refine ⟨hnn, hley, ?_⟩
    by_cases hyb : y ≤ 3 / 8
    · linarith
    · push Not at hyb
      have hsp := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (ft02c1_clampDeriv_cd.continuous.intervalIntegrable 0 (3 / 8))
        (ft02c1_clampDeriv_cd.continuous.intervalIntegrable (3 / 8) y)).symm
      have h1 : ∫ t in (0 : ℝ)..(3 / 8), ft02c1_clampDeriv t ≤ 3 / 8 := by
        simpa using intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 3 / 8)
          (ft02c1_clampDeriv_cd.continuous.intervalIntegrable 0 (3 / 8)) intervalIntegrable_const
          fun t _ => (ft02c1_clampDeriv_bounds t).2
      have htail_cont : ContinuousOn (fun t : ℝ => (1 : ℝ) / (64 * t ^ 2)) (uIcc (3 / 8) y) := by
        rw [uIcc_of_le hyb.le]
        exact continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2))
          fun t ht => by have : (3 / 8 : ℝ) ≤ t := ht.1; positivity
      have h2_le : ∫ t in (3 / 8 : ℝ)..y, ft02c1_clampDeriv t ≤
          ∫ t in (3 / 8 : ℝ)..y, (1 : ℝ) / (64 * t ^ 2) := by
        refine intervalIntegral.integral_mono_on (μ := volume) hyb.le
          (ft02c1_clampDeriv_cd.continuous.intervalIntegrable (3 / 8) y)
          (htail_cont.intervalIntegrable) fun t ht => ?_
        have ht_ge : (3 / 8 : ℝ) ≤ t := ht.1
        have hden_pos : (0 : ℝ) < (3 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2 := by norm_num
        have hs1 : Real.smoothTransition ((t ^ 2 - (1 / 4 : ℝ) ^ 2) / ((3 / 8 : ℝ) ^ 2 - (1 / 4 : ℝ) ^ 2)) = 1 :=
          Real.smoothTransition.one_of_one_le ((one_le_div hden_pos).mpr (by nlinarith))
        have hval : ft02c1_clampDeriv t = 1 / (1 + 64 * t ^ 2) := by
          unfold ft02c1_clampDeriv; dsimp only; rw [hs1]; ring
        rw [hval]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have hF_deriv : ∀ t ∈ uIcc (3 / 8 : ℝ) y,
          HasDerivAt (fun s : ℝ => -(1 / (64 * s))) (1 / (64 * t ^ 2)) t := by
        intro t ht
        rw [uIcc_of_le hyb.le] at ht
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have hd : HasDerivAt (fun s : ℝ => 64 * s) 64 t := by
          simpa using (hasDerivAt_id t).const_mul (64 : ℝ)
        have hinv := hd.inv (mul_ne_zero (by norm_num) ht0)
        have hneg := hinv.neg
        have hfn : (-(fun s : ℝ => 64 * s)⁻¹) = fun s => -(1 / (64 * s)) := by
          funext s; simp [one_div]
        have hval : -(-64 / (64 * t) ^ 2) = 1 / (64 * t ^ 2) := by
          field_simp [ht0]
        rw [hfn, hval] at hneg; exact hneg
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv htail_cont.intervalIntegrable
      have h2_val : ∫ t in (3 / 8 : ℝ)..y, (1 : ℝ) / (64 * t ^ 2) ≤ 1 / 24 := by
        rw [hftc]
        have hy_pos : 0 < y := by linarith
        have hneg : -(1 / (64 * y)) ≤ 0 := neg_nonpos.mpr (by positivity)
        have hc : -(-(1 / (64 * (3 / 8 : ℝ)))) = 1 / 24 := by norm_num
        linarith
      change ∫ t in (0 : ℝ)..y, ft02c1_clampDeriv t ≤ 5 / 12
      rw [hsp]; linarith
  rcases le_total 0 x with hx | hx
  · obtain ⟨h0, h1, h2⟩ := hpos x hx
    rw [abs_of_nonneg h0, abs_of_nonneg hx]; exact ⟨h1, h2⟩
  · have hx' : 0 ≤ -x := by linarith
    obtain ⟨h0, h1, h2⟩ := hpos (-x) hx'
    rw [show x = -(-x) by ring, ft02c1_clamp1D_neg, abs_neg, abs_neg, abs_of_nonneg h0, abs_of_nonneg hx']
    exact ⟨h1, h2⟩

private def ft02c1_clamp2D (v : Euc2) : Euc2 :=
  mkEuc2 (ft02c1_clamp1D (v 0)) (ft02c1_clamp1D (v 1))

private lemma ft02c1_clamp2D_zero : ft02c1_clamp2D 0 = 0 := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [ft02c1_clamp2D, mkEuc2, ft02c1_clamp1D_zero]

private lemma ft02c1_clamp2D_bounds (v : Euc2) :
    ‖ft02c1_clamp2D v‖ ≤ ‖v‖ ∧ ‖ft02c1_clamp2D v‖ < 1 := by
  have h0 := ft02c1_clamp1D_bounds (v 0)
  have h1 := ft02c1_clamp1D_bounds (v 1)
  have hsq_le : ‖ft02c1_clamp2D v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [ft02c1_euc2_norm_sq, ft02c1_euc2_norm_sq]
    simp only [ft02c1_clamp2D, mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_abs (ft02c1_clamp1D (v 0)), sq_abs (v 0), abs_nonneg (ft02c1_clamp1D (v 0)),
      sq_abs (ft02c1_clamp1D (v 1)), sq_abs (v 1), abs_nonneg (ft02c1_clamp1D (v 1)), h0.1, h1.1]
  have hsq_lt : ‖ft02c1_clamp2D v‖ ^ 2 < 1 := by
    rw [ft02c1_euc2_norm_sq]
    simp only [ft02c1_clamp2D, mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_abs (ft02c1_clamp1D (v 0)), abs_nonneg (ft02c1_clamp1D (v 0)),
      sq_abs (ft02c1_clamp1D (v 1)), abs_nonneg (ft02c1_clamp1D (v 1)), h0.2, h1.2]
  exact ⟨by nlinarith [norm_nonneg (ft02c1_clamp2D v), norm_nonneg v],
    by nlinarith [norm_nonneg (ft02c1_clamp2D v)]⟩

set_option maxHeartbeats 1600000 in
/-- **Boundary-Preserving Collar-Germ Restoration (`p1bStep3_restore_collar_germ`)**:
Given `D_old D_new : SmoothCap4D b` agreeing on `{R_col ≤ ‖p.1‖}` (`R_col < 1`), constructs
`D_fixed : SmoothCap4D b` (EXACT SAME boundary `b`!) with:
- `range D_fixed.disc.framing ⊆ range D_new.disc.framing` and `openInt ⊆ D_new.openInt`,
- identical `core` on `ClosedD2` and identical `discCoreMap4D` on `OpenD2` (preserving
  `discSelfInterSignSum` and `P1BStep2GenericCap`),
- exact `𝓝ˢ attachingCircle` `extMap` germ equal to `D_old.disc.extMap`! -/
theorem p1bStep3_restore_collar_germ
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (D_old D_new : SmoothCap4D b)
    {R_col : ℝ} (hR_lt : R_col < 1)
    (hCol : ∀ p : StandardHandle, R_col ≤ ‖(p.1 : Euc2)‖ → D_new.disc.framing p = D_old.disc.framing p) :
    ∃ D_fixed : SmoothCap4D b,
      range D_fixed.disc.framing ⊆ range D_new.disc.framing ∧
      D_fixed.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        D_new.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ u : ClosedD2, D_fixed.disc.core u = D_new.disc.core u) ∧
      (∀ u : Euc2, u ∈ OpenD2 → discCoreMap4D D_fixed.disc u = discCoreMap4D D_new.disc u) ∧
      (∀ orient : SmoothOrientation4D M,
        discSelfInterSignSum orient D_fixed.disc = discSelfInterSignSum orient D_new.disc) ∧
      ((D_fixed.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (D_old.disc.extMap ∘ complexTwoToEuc4CLE_A8)) := by
  classical
  let r₀ : ℝ := max R_col 0
  have hr₀_ge : R_col ≤ r₀ := le_max_left _ _
  have hr₀_nn : 0 ≤ r₀ := le_max_right _ _
  have hr₀_lt1 : r₀ < 1 := max_lt hR_lt zero_lt_one
  let r_cut : ℝ := (3 * r₀ + 1) / 4
  let r₁ : ℝ := (r₀ + 1) / 2
  let r₂ : ℝ := (r₀ + 3) / 4
  have hrcut_gt : r₀ < r_cut := by dsimp [r_cut]; linarith
  have hr1_gt : r_cut < r₁ := by dsimp [r_cut, r₁]; linarith
  have hr2_gt : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr2_lt1 : r₂ < 1 := by dsimp [r₂]; linarith
  have hr21_pos : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  let β : Euc2 → ℝ := fun u => Real.smoothTransition ((‖u‖ ^ 2 - r₁ ^ 2) / (r₂ ^ 2 - r₁ ^ 2))
  have hβ_cd : ContDiff ℝ ∞ β := by
    have hsq : ContDiff ℝ ∞ (fun u : Euc2 => ‖u‖ ^ 2) := by
      rw [show (fun u : Euc2 => ‖u‖ ^ 2) = fun u => (u 0) ^ 2 + (u 1) ^ 2 from
        funext ft02c1_euc2_norm_sq]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
    exact Real.smoothTransition.contDiff.comp ((hsq.sub contDiff_const).div_const _)
  have hβ_bnd (u : Euc2) : 0 ≤ β u ∧ β u ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hβ_zero {u : Euc2} (hu : ‖u‖ ≤ r₁) : β u = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg u]) hr21_pos.le
  have hβ_one {u : Euc2} (hu : r₂ ≤ ‖u‖) : β u = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [one_le_div hr21_pos]; nlinarith [norm_nonneg u]
  let p0 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let mkL : ℝ × ℝ →L[ℝ] Euc2 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (euc2BasisFun 0) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (euc2BasisFun 1)
  have hmkL (x y : ℝ) : mkL (x, y) = mkEuc2 x y := by
    apply PiLp.ext; intro i; fin_cases i <;>
      simp [mkL, mkEuc2, euc2BasisFun, EuclideanSpace.basisFun_apply]
  have hcl_cd : ContDiff ℝ ∞ ft02c1_clamp2D := by
    rw [show ft02c1_clamp2D = fun v => mkL (ft02c1_clamp1D (p0 v), ft02c1_clamp1D (p1 v)) from
      funext fun v => (hmkL _ _).symm]
    exact mkL.contDiff.comp ((ft02c1_clamp1D_cd.comp p0.contDiff).prodMk
      (ft02c1_clamp1D_cd.comp p1.contDiff))
  let ψV : Euc4 → Euc2 := fun z =>
    (1 - β (euc4FstCLM z)) • ft02c1_clamp2D (euc4SndCLM z) + β (euc4FstCLM z) • euc4SndCLM z
  let blend4D : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z, ψV z)
  have hψV_cd : ContDiff ℝ ∞ ψV :=
    ((contDiff_const.sub (hβ_cd.comp euc4FstCLM.contDiff)).smul (hcl_cd.comp euc4SndCLM.contDiff)).add
      ((hβ_cd.comp euc4FstCLM.contDiff).smul euc4SndCLM.contDiff)
  have hbl_cd : ContDiff ℝ ∞ blend4D :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk hψV_cd)
  have hψV_norm (z : Euc4) : ‖ψV z‖ ≤ ‖euc4SndCLM z‖ := by
    have hb := hβ_bnd (euc4FstCLM z)
    calc ‖ψV z‖ ≤ ‖(1 - β (euc4FstCLM z)) • ft02c1_clamp2D (euc4SndCLM z)‖ +
            ‖β (euc4FstCLM z) • euc4SndCLM z‖ := norm_add_le _ _
      _ = (1 - β (euc4FstCLM z)) * ‖ft02c1_clamp2D (euc4SndCLM z)‖ +
            β (euc4FstCLM z) * ‖euc4SndCLM z‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hb.2]), Real.norm_of_nonneg hb.1]
      _ ≤ (1 - β (euc4FstCLM z)) * ‖euc4SndCLM z‖ + β (euc4FstCLM z) * ‖euc4SndCLM z‖ := by
          nlinarith [(ft02c1_clamp2D_bounds (euc4SndCLM z)).1, hb.1, hb.2]
      _ = ‖euc4SndCLM z‖ := by ring
  have hbl_le_r1 {z : Euc4} (hu : ‖(euc4ToEuc2Prod z).1‖ ≤ r₁) :
      blend4D z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ft02c1_clamp2D (euc4ToEuc2Prod z).2) := by
    simp [blend4D, ψV, euc4FstCLM, euc4SndCLM, hβ_zero hu]
  have hbl_ge_r2 {z : Euc4} (hu : r₂ ≤ ‖(euc4ToEuc2Prod z).1‖) : blend4D z = z := by
    simp [blend4D, ψV, euc4FstCLM, euc4SndCLM, hβ_one hu, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hbl_core (u : Euc2) : blend4D (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
    simp [blend4D, ψV, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, ft02c1_clamp2D_zero]
  have hbl_bij (z : Euc4) : Function.Bijective (fderiv ℝ blend4D z) := by
    have hinj : Injective (fderiv ℝ blend4D z) := by
      intro w₁ w₂ hEq
      have hsub : fderiv ℝ blend4D z (w₁ - w₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hEq
      set w := w₁ - w₂
      have hfst : euc4FstCLM w = 0 := by
        have hcomp : fderiv ℝ (euc4FstCLM ∘ blend4D) z = euc4FstCLM := by
          rw [show euc4FstCLM ∘ blend4D = euc4FstCLM from funext fun q => by
            simp [blend4D, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]]
          exact euc4FstCLM.fderiv
        have hf := congrArg (fun L : Euc4 →L[ℝ] Euc2 => L w)
          ((fderiv_comp z euc4FstCLM.differentiableAt (hbl_cd.differentiable (by simp) z)).symm.trans hcomp)
        simpa [ContinuousLinearMap.comp_apply, euc4FstCLM.fderiv, hsub] using hf.symm
      -- Restrict `ψV` along the vertical slice `v ↦ euc2ProdToEuc4 (u, v)`:
      let u : Euc2 := euc4FstCLM z
      let v : Euc2 := euc4SndCLM z
      let insV : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((0 : Euc2 →L[ℝ] Euc2).prod (ContinuousLinearMap.id ℝ Euc2))
      have hinsV_apply (y : Euc2) : insV y = euc2ProdToEuc4 (0, y) := rfl
      let slice : Euc2 → Euc4 := fun y => euc2ProdToEuc4 (u, 0) + insV y
      have hslice_v : slice v = z := by
        dsimp only [slice]; rw [hinsV_apply]
        change euc2ProdToEuc4CLM (u, 0) + euc2ProdToEuc4CLM (0, v) = z
        rw [← euc2ProdToEuc4CLM.map_add]; simp [u, v, euc4FstCLM, euc4SndCLM, euc2ProdToEuc4CLM]
      have hslice_hd : HasFDerivAt slice insV v :=
        (insV.hasFDerivAt (x := v)).const_add (euc2ProdToEuc4 (u, 0))
      have hw_eq : w = insV (euc4SndCLM w) := by
        rw [hinsV_apply, ← hfst]; exact (euc2ProdToEuc4_euc4ToEuc2Prod w).symm
      have hψ_comp : ψV ∘ slice = fun y => (1 - β u) • ft02c1_clamp2D y + β u • y := by
        funext y
        have h1 : euc4FstCLM (slice y) = u := by
          dsimp only [slice]; rw [hinsV_apply]
          change euc4FstCLM (euc2ProdToEuc4CLM (u, 0) + euc2ProdToEuc4CLM (0, y)) = u
          rw [← euc2ProdToEuc4CLM.map_add]
          simp [euc4FstCLM, euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4]
        have h2 : euc4SndCLM (slice y) = y := by
          dsimp only [slice]; rw [hinsV_apply]
          change euc4SndCLM (euc2ProdToEuc4CLM (u, 0) + euc2ProdToEuc4CLM (0, y)) = y
          rw [← euc2ProdToEuc4CLM.map_add]
          simp [euc4SndCLM, euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4]
        simp [ψV, h1, h2]
      have hd_cl0 : HasFDerivAt (ft02c1_clamp1D ∘ p0) (ft02c1_clampDeriv (v 0) • p0) v := by
        have he : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ft02c1_clampDeriv (p0 v))).comp p0 =
            ft02c1_clampDeriv (v 0) • p0 := by ext y; simp [p0, mul_comm]
        exact he ▸ (ft02c1_clamp1D_hasDerivAt (p0 v)).hasFDerivAt.comp v p0.hasFDerivAt
      have hd_cl1 : HasFDerivAt (ft02c1_clamp1D ∘ p1) (ft02c1_clampDeriv (v 1) • p1) v := by
        have he : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (ft02c1_clampDeriv (p1 v))).comp p1 =
            ft02c1_clampDeriv (v 1) • p1 := by ext y; simp [p1, mul_comm]
        exact he ▸ (ft02c1_clamp1D_hasDerivAt (p1 v)).hasFDerivAt.comp v p1.hasFDerivAt
      let dCl : Euc2 →L[ℝ] Euc2 := mkL.comp ((ft02c1_clampDeriv (v 0) • p0).prod (ft02c1_clampDeriv (v 1) • p1))
      have hd_cl : HasFDerivAt ft02c1_clamp2D dCl v := by
        rw [show ft02c1_clamp2D = fun y => mkL (ft02c1_clamp1D (p0 y), ft02c1_clamp1D (p1 y)) from
          funext fun y => (hmkL _ _).symm]
        exact mkL.hasFDerivAt.comp v (hd_cl0.prodMk hd_cl1)
      have hψs_hd : HasFDerivAt (ψV ∘ slice)
          ((1 - β u) • dCl + β u • ContinuousLinearMap.id ℝ Euc2) v := by
        rw [hψ_comp]
        exact (hd_cl.const_smul (1 - β u)).add ((hasFDerivAt_id v).const_smul (β u))
      have hψ_at_w : fderiv ℝ ψV z w = 0 := by
        have hcomp : euc4SndCLM ∘ blend4D = ψV := funext fun q => by
          simp [blend4D, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
        have hf := congrArg (fun L : Euc4 →L[ℝ] Euc2 => L w)
          ((fderiv_comp z euc4SndCLM.differentiableAt (hbl_cd.differentiable (by simp) z)).symm.trans
            (by rw [hcomp]))
        simpa [ContinuousLinearMap.comp_apply, euc4SndCLM.fderiv, hsub] using hf.symm
      have hchain : HasFDerivAt (ψV ∘ slice) ((fderiv ℝ ψV z).comp insV) v := by
        have h1 : HasFDerivAt ψV (fderiv ℝ ψV z) (slice v) := by
          rw [hslice_v]; exact (hψV_cd.differentiable (by simp) z).hasFDerivAt
        exact h1.comp v hslice_hd
      have hfd_eq := hchain.unique hψs_hd
      have hzero : ((1 - β u) • dCl + β u • ContinuousLinearMap.id ℝ Euc2) (euc4SndCLM w) = 0 := by
        rw [← hfd_eq, ContinuousLinearMap.comp_apply, ← hw_eq]; exact hψ_at_w
      have hsnd : euc4SndCLM w = 0 := by
        have hb := hβ_bnd u
        apply PiLp.ext; intro i; fin_cases i
        · have h0 := congrArg (fun y : Euc2 => y 0) hzero
          simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, dCl,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hmkL, mkEuc2,
            PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, Matrix.cons_val_zero, smul_eq_mul, p0] at h0
          have hc_pos : 0 < (1 - β u) * ft02c1_clampDeriv (v 0) + β u := by
            have hd := (ft02c1_clampDeriv_bounds (v 0)).1
            by_cases hlt : β u < 1
            · nlinarith
            · have : β u = 1 := le_antisymm hb.2 (not_lt.mp hlt); rw [this]; linarith
          have hfac : ((1 - β u) * ft02c1_clampDeriv (v 0) + β u) * euc4SndCLM w 0 = 0 := by
            simpa [mul_add, add_mul, mul_assoc] using h0
          exact (mul_eq_zero.mp hfac).resolve_left hc_pos.ne'
        · have h1 := congrArg (fun y : Euc2 => y 1) hzero
          simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, dCl,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hmkL, mkEuc2,
            PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, Matrix.cons_val_one, smul_eq_mul, p1] at h1
          have hc_pos : 0 < (1 - β u) * ft02c1_clampDeriv (v 1) + β u := by
            have hd := (ft02c1_clampDeriv_bounds (v 1)).1
            by_cases hlt : β u < 1
            · nlinarith
            · have : β u = 1 := le_antisymm hb.2 (not_lt.mp hlt); rw [this]; linarith
          have hfac : ((1 - β u) * ft02c1_clampDeriv (v 1) + β u) * euc4SndCLM w 1 = 0 := by
            simpa [mul_add, add_mul, mul_assoc] using h1
          exact (mul_eq_zero.mp hfac).resolve_left hc_pos.ne'
      have hw0 : w = 0 := by rw [hw_eq, hsnd, map_zero]
      exact sub_eq_zero.mp hw0
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let mapH (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨ψV (handleToEuc4 p), mem_closedBall_zero_iff.mpr
      ((hψV_norm (handleToEuc4 p)).trans (by
        simpa [euc4SndCLM, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2))⟩)
  have hbl_H (p : StandardHandle) : blend4D (handleToEuc4 p) = handleToEuc4 (mapH p) := by
    simp [blend4D, handleToEuc4, mapH, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  let F_ext : Euc4 → M := fun z =>
    if ‖(euc4ToEuc2Prod z).1‖ ≤ r_cut then D_new.disc.extMap (blend4D z)
    else D_old.disc.extMap (blend4D z)
  have hAgree_band : ∀ z : Euc4, r₀ < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < r₁ →
      D_new.disc.extMap (blend4D z) = D_old.disc.extMap (blend4D z) := by
    intro z hlo hhi
    rw [hbl_le_r1 hhi.le]
    let p : StandardHandle :=
      (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr (hhi.le.trans (hr2_gt.le.trans hr2_lt1.le))⟩,
       ⟨ft02c1_clamp2D (euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr (ft02c1_clamp2D_bounds _).2.le⟩)
    change D_new.disc.extMap (handleToEuc4 p) = D_old.disc.extMap (handleToEuc4 p)
    rw [D_new.disc.extMap_eq p, D_old.disc.extMap_eq p]
    exact hCol p (hr₀_ge.trans hlo.le)
  have hF_in : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < r₁ → F_ext z = D_new.disc.extMap (blend4D z) := by
    intro z hz
    dsimp only [F_ext]; split_ifs with h
    · rfl
    · exact (hAgree_band z (hrcut_gt.trans (not_le.mp h)) hz).symm
  have hF_out : ∀ z : Euc4, r₀ < ‖(euc4ToEuc2Prod z).1‖ → F_ext z = D_old.disc.extMap (blend4D z) := by
    intro z hz
    dsimp only [F_ext]; split_ifs with h
    · exact hAgree_band z hz (h.trans_lt hr1_gt)
    · rfl
  have hF_handle (p : StandardHandle) : F_ext (handleToEuc4 p) = D_new.disc.framing (mapH p) := by
    dsimp only [F_ext]; split_ifs with h
    · rw [hbl_H, D_new.disc.extMap_eq]
    · rw [hbl_H, D_old.disc.extMap_eq]
      have hge : R_col ≤ ‖(p.1 : Euc2)‖ := by
        have h1 : r_cut < ‖(p.1 : Euc2)‖ := by
          simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using not_le.mp h
        linarith
      exact (hCol (mapH p) hge).symm
  have hF_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_ext := by
    intro z
    by_cases hz : ‖(euc4ToEuc2Prod z).1‖ < r₁
    · have hO : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < r₁} :=
        isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const
      refine ((D_new.disc.contMDiff_extMap.comp hbl_cd.contMDiff).contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds hz] with q hq; exact hF_in q hq
    · have hgt : r₀ < ‖(euc4ToEuc2Prod z).1‖ := lt_of_lt_of_le (hrcut_gt.trans hr1_gt) (not_lt.mp hz)
      have hO : IsOpen {q : Euc4 | r₀ < ‖(euc4ToEuc2Prod q).1‖} :=
        isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
      refine ((D_old.disc.contMDiff_extMap.comp hbl_cd.contMDiff).contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds hgt] with q hq; exact hF_out q hq
  have hF_bij (p : StandardHandle) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F_ext (handleToEuc4 p)) ∘ F_ext) (handleToEuc4 p)) := by
    by_cases hp : ‖(p.1 : Euc2)‖ < r₁
    · have hO : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < r₁} :=
        isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const
      have hmem : handleToEuc4 p ∈ {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < r₁} := by
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp
      have hev : F_ext =ᶠ[𝓝 (handleToEuc4 p)] (D_new.disc.extMap ∘ blend4D) := by
        filter_upwards [hO.mem_nhds hmem] with q hq; exact hF_in q hq
      have hAt : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (D_new.disc.extMap (blend4D (handleToEuc4 p))) ∘ D_new.disc.extMap)
          (blend4D (handleToEuc4 p)) :=
        (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
          (mem_chart_source Euc4 _))).comp _ D_new.disc.contMDiff_extMap.contMDiffAt
      have hch := ((contMDiffAt_iff_contDiffAt.mp hAt).differentiableAt (by simp)).hasFDerivAt.comp
        (handleToEuc4 p) (hbl_cd.differentiable (by simp) _).hasFDerivAt
      rw [hev.eq_of_nhds, (hev.fun_comp (chartAt Euc4 _)).fderiv_eq]
      change Function.Bijective (fderiv ℝ
        ((chartAt Euc4 (D_new.disc.extMap (blend4D (handleToEuc4 p))) ∘ D_new.disc.extMap) ∘ blend4D)
        (handleToEuc4 p))
      rw [hch.fderiv, hbl_H]; exact (D_new.bij_fderiv (mapH p)).comp (hbl_bij _)
    · have hgt : r₀ < ‖(p.1 : Euc2)‖ := lt_of_lt_of_le (hrcut_gt.trans hr1_gt) (not_lt.mp hp)
      have hO : IsOpen {q : Euc4 | r₀ < ‖(euc4ToEuc2Prod q).1‖} :=
        isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
      have hmem : handleToEuc4 p ∈ {q : Euc4 | r₀ < ‖(euc4ToEuc2Prod q).1‖} := by
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hgt
      have hev : F_ext =ᶠ[𝓝 (handleToEuc4 p)] (D_old.disc.extMap ∘ blend4D) := by
        filter_upwards [hO.mem_nhds hmem] with q hq; exact hF_out q hq
      have hAt : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (D_old.disc.extMap (blend4D (handleToEuc4 p))) ∘ D_old.disc.extMap)
          (blend4D (handleToEuc4 p)) :=
        (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
          (mem_chart_source Euc4 _))).comp _ D_old.disc.contMDiff_extMap.contMDiffAt
      have hch := ((contMDiffAt_iff_contDiffAt.mp hAt).differentiableAt (by simp)).hasFDerivAt.comp
        (handleToEuc4 p) (hbl_cd.differentiable (by simp) _).hasFDerivAt
      rw [hev.eq_of_nhds, (hev.fun_comp (chartAt Euc4 _)).fderiv_eq]
      change Function.Bijective (fderiv ℝ
        ((chartAt Euc4 (D_old.disc.extMap (blend4D (handleToEuc4 p))) ∘ D_old.disc.extMap) ∘ blend4D)
        (handleToEuc4 p))
      rw [hch.fderiv, hbl_H]; exact (D_old.bij_fderiv (mapH p)).comp (hbl_bij _)
  have hF_bdy : ∀ p : attachingRegion, F_ext (handleToEuc4 p.1) = b.map p := fun p => by
    have hnorm : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ = 1 := by
      simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_sphere_zero_iff_norm.mp p.2
    rw [hF_out _ (by linarith), hbl_ge_r2 (by linarith), D_old.disc.extMap_eq, D_old.disc.agrees_boundary p]
  have hF_disjK : Disjoint (F_ext '' (handleToEuc4 '' (Set.univ : Set StandardHandle))) K :=
    D_new.disc.disjoint_K.mono_left (by
      rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; rw [hF_handle p]; exact mem_range_self _)
  let discF : CInfFramedDisc b :=
    cinfFramedDisc_of_global_smooth_l4 b F_ext hF_cd hF_bdy hF_disjK hF_bij
  let D_fixed : SmoothCap4D b :=
    { disc := discF
      bij_fderiv := hF_bij
      open_disj_bdy := D_new.open_disj_bdy.mono_left (by
        rintro _ ⟨p, hp, rfl⟩
        change F_ext (handleToEuc4 p) ∈ _
        rw [hF_handle p]; exact ⟨mapH p, hp, rfl⟩) }
  have hCore_eq (u : ClosedD2) : D_fixed.disc.core u = D_new.disc.core u := by
    change F_ext (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
    rw [hF_handle]
    have hmap : mapH (u, ⟨0, mem_closedBall_self zero_le_one⟩) = (u, ⟨0, mem_closedBall_self zero_le_one⟩) :=
      Prod.ext rfl (Subtype.ext (by
        change ψV (euc2ProdToEuc4 (u.1, 0)) = 0
        simp [ψV, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, ft02c1_clamp2D_zero]))
    rw [hmap]; rfl
  have hCoreMap_eq : ∀ u : Euc2, u ∈ OpenD2 → discCoreMap4D D_fixed.disc u = discCoreMap4D D_new.disc u := by
    intro u hu
    have h1 := mem_ball_zero_iff.mp hu
    exact (discCoreMap4D_eq_core D_fixed.disc ⟨u, mem_closedBall_zero_iff.mpr h1.le⟩).trans
      ((hCore_eq _).trans (discCoreMap4D_eq_core D_new.disc _).symm)
  have hGerm : (D_fixed.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
      (D_old.disc.extMap ∘ complexTwoToEuc4CLE_A8) := by
    let U_r : Set complexTwoSpace := {z | r₂ < ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 z)).1‖}
    have hUr_o : IsOpen U_r :=
      isOpen_lt continuous_const (continuous_norm.comp (euc4FstCLM.continuous.comp complexTwoToEuc4CLE_A8.continuous))
    have hAtt_Ur : attachingCircle ⊆ U_r := by
      rintro ⟨a, w⟩ haw; rw [attachingCircle_iff] at haw
      change r₂ < ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 (a, w))).1‖
      rw [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8_norm, haw.1]
      exact hr2_lt1
    exact Filter.eventuallyEq_of_mem (hUr_o.mem_nhdsSet.mpr hAtt_Ur) fun z hz => by
      change F_ext (complexTwoToEuc4CLE_A8 z) = D_old.disc.extMap (complexTwoToEuc4CLE_A8 z)
      have hz' : r₂ < ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 z)).1‖ := hz
      rw [hF_out _ (by linarith), hbl_ge_r2 hz'.le]
  refine ⟨D_fixed, ?_, ?_, hCore_eq, hCoreMap_eq, ?_, hGerm⟩
  · rintro _ ⟨p, rfl⟩; change F_ext (handleToEuc4 p) ∈ _; rw [hF_handle p]; exact mem_range_self _
  · rintro _ ⟨p, hp, rfl⟩; change F_ext (handleToEuc4 p) ∈ _; rw [hF_handle p]; exact ⟨mapH p, hp, rfl⟩
  · intro orient
    unfold discSelfInterSignSum selfInterSignSum4D
    have hset : orderedDPSet4D (discCoreMap4D D_fixed.disc) = orderedDPSet4D (discCoreMap4D D_new.disc) := by
      ext ⟨u, v⟩
      change (u ∈ ClosedD2 ∧ v ∈ ClosedD2 ∧ u ≠ v ∧ discCoreMap4D D_fixed.disc u = discCoreMap4D D_fixed.disc v) ↔
        (u ∈ ClosedD2 ∧ v ∈ ClosedD2 ∧ u ≠ v ∧ discCoreMap4D D_new.disc u = discCoreMap4D D_new.disc v)
      refine and_congr_right fun hu => and_congr_right fun hv => and_congr_right fun _ => ?_
      rw [discCoreMap4D_eq_core D_fixed.disc ⟨u, hu⟩, discCoreMap4D_eq_core D_fixed.disc ⟨v, hv⟩,
        discCoreMap4D_eq_core D_new.disc ⟨u, hu⟩, discCoreMap4D_eq_core D_new.disc ⟨v, hv⟩,
        hCore_eq, hCore_eq]
    change (if h : (orderedDPSet4D (discCoreMap4D D_fixed.disc)).Finite then
        (∑ p ∈ h.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D_fixed.disc) (discCoreMap4D D_fixed.disc) p.1 p.2) / 2
      else 0) =
      if h : (orderedDPSet4D (discCoreMap4D D_new.disc)).Finite then
        (∑ p ∈ h.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D_new.disc) (discCoreMap4D D_new.disc) p.1 p.2) / 2
      else 0
    by_cases hfin : (orderedDPSet4D (discCoreMap4D D_new.disc)).Finite
    · have hfin' : (orderedDPSet4D (discCoreMap4D D_fixed.disc)).Finite := hset.symm ▸ hfin
      rw [dite_eq_left hfin', dite_eq_left hfin]
      congr 1
      have hfs : hfin'.toFinset = hfin.toFinset := by ext p; simp [Set.Finite.mem_toFinset, hset]
      rw [hfs]
      refine Finset.sum_congr rfl fun p hp => ?_
      rcases hfin.mem_toFinset.mp hp with ⟨hu, hv, hne, hEq⟩
      have hEq' : D_new.disc.core ⟨p.1, hu⟩ = D_new.disc.core ⟨p.2, hv⟩ := by
        rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq
      have hopen : p.1 ∈ OpenD2 ∧ p.2 ∈ OpenD2 := by
        have h1 : ∀ a c : ClosedD2, a ≠ c → D_new.disc.core a = D_new.disc.core c → (a : Euc2) ∈ OpenD2 := by
          intro a c hac he; rw [mem_ball_zero_iff]; by_contra hge
          have ha1 : ‖(a : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp a.2) (le_of_not_gt hge)
          exact hac (Subtype.ext (D_new.zeroSheetPush_boundary_unique ha1 c.2
            ((D_new.zeroSheetPush_eq_core a).trans (he.trans (D_new.zeroSheetPush_eq_core c).symm))).symm)
        exact ⟨h1 ⟨p.1, hu⟩ ⟨p.2, hv⟩ (fun h => hne (congrArg Subtype.val h)) hEq',
               h1 ⟨p.2, hv⟩ ⟨p.1, hu⟩ (fun h => hne (congrArg Subtype.val h).symm) hEq'.symm⟩
      exact p1bStep2_manifoldTransverseSign4D_congr_nhds orient
        (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hopen.1) hCoreMap_eq)
        (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hopen.2) hCoreMap_eq)
    · have hfin' : ¬ (orderedDPSet4D (discCoreMap4D D_fixed.disc)).Finite := hset.symm ▸ hfin
      rw [dite_eq_right hfin', dite_eq_right hfin]

/-- **Normal Thinning into Open `V ⊇ range core ∪ range b.map` (`p1bStep3_thinNormal_into_open_of_core_and_bdy`)**:
Applies `SmoothCap4D.thinNormal` to place the ENTIRE `range framing` inside open `V` while keeping
exact boundary `b`, exact `core`, exact `discCoreMap4D`, `Injective framing`, and `range framing`
monotonicity. -/
theorem p1bStep3_thinNormal_into_open_of_core_and_bdy
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {V : Set M} (hVo : IsOpen V)
    (hCore_V : range C.disc.core ⊆ V) (hBdy_V : range b.map ⊆ V) :
    ∃ C' : SmoothCap4D b,
      range C'.disc.framing ⊆ V ∧
      range C'.disc.framing ⊆ range C.disc.framing ∧
      C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = discCoreMap4D C.disc u) ∧
      (Injective C.disc.framing → Injective C'.disc.framing) ∧
      (∀ p : StandardHandle, 2 / 3 ≤ ‖(p.1 : Euc2)‖ →
        C'.disc.framing p ∈ C.disc.framing '' {q : StandardHandle | 2 / 3 ≤ ‖(q.1 : Euc2)‖}) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let S_att : Set Euc4 := handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1}
  have hSatt_cpt : IsCompact S_att :=
    ((isClosed_eq (continuous_subtype_val.comp continuous_fst).norm continuous_const).isCompact).image
      isEmbedding_handleToEuc4.continuous
  have hSatt_V : S_att ⊆ C.disc.extMap ⁻¹' V := by
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_preimage, C.disc.extMap_eq]
    have hq : C.disc.framing p = b.map ⟨p, mem_sphere_zero_iff_norm.mpr hp⟩ :=
      C.disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr hp⟩
    rw [hq]; exact hBdy_V (mem_range_self _)
  obtain ⟨η₁, hη₁_pos, hη₁_sub⟩ :=
    hSatt_cpt.exists_thickening_subset_open (hVo.preimage C.disc.contMDiff_extMap.continuous) hSatt_V
  let R : ℝ := max (3 / 4) (1 - η₁ / 2)
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hR1 : R < 1 := max_lt (by norm_num) (by linarith)
  let K_in : Set Euc4 := euc2ProdToEuc4 '' (closedBall (0 : Euc2) R ×ˢ ({(0 : Euc2)} : Set Euc2))
  have hKin_cpt : IsCompact K_in :=
    ((isCompact_closedBall (0 : Euc2) R).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hKin_V : K_in ⊆ C.disc.extMap ⁻¹' V := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hv0 : v = 0 := hv; subst hv0
    have hu1 : ‖u‖ ≤ 1 := (mem_closedBall_zero_iff.mp hu).trans hR1.le
    change discCoreMap4D C.disc u ∈ V
    rw [discCoreMap4D_eq_core C.disc ⟨u, mem_closedBall_zero_iff.mpr hu1⟩]
    exact hCore_V (mem_range_self _)
  obtain ⟨η₂, hη₂_pos, hη₂_sub⟩ :=
    hKin_cpt.exists_thickening_subset_open (hVo.preimage C.disc.contMDiff_extMap.continuous) hKin_V
  let ρ : ℝ := min 1 (η₂ / 2)
  have hρ0 : 0 < ρ := lt_min zero_lt_one (half_pos hη₂_pos)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  let C' : SmoothCap4D b := C.thinNormal hρ0 hρ1 hR0 hR1
  have hFr_eq (p : StandardHandle) :
      C'.disc.framing p = C.disc.framing (p.1, ⟨thinNormalScale ρ R ‖(p.1 : Euc2)‖ • p.2.1,
        mem_closedBall_zero_iff.mpr (by
          have hb := thinNormalScale_bounds (r₀ := R) hρ1 ‖(p.1 : Euc2)‖
          rw [norm_smul, Real.norm_of_nonneg (hρ0.le.trans hb.1)]
          nlinarith [mem_closedBall_zero_iff.mp p.2.2, hb.2, norm_nonneg p.2.1, hρ0.le.trans hb.1])⟩) := by
    rw [← C'.disc.extMap_eq]
    change C.disc.extMap (thinNormalMap4D ρ R (handleToEuc4 p)) = _
    rw [← C.disc.extMap_eq]; congr 1
    simp [thinNormalMap4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  refine ⟨C', ?_, C.thinNormal_range_subset hρ0 hρ1 hR0 hR1, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    by_cases hp : ‖(p.1 : Euc2)‖ ≤ R
    · rw [C.thinNormal_framing_of_le hρ0 hρ1 hR0 hR1 p hp]
      apply hη₂_sub
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
        ⟨(p.1.1, 0), ⟨mem_closedBall_zero_iff.mpr hp, rfl⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]; unfold scaleV4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ • p.2.1) p.1.1 0
      rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρ0.le] at h
      nlinarith [h, min_le_right (1 : ℝ) (η₂ / 2), mem_closedBall_zero_iff.mp p.2.2, hη₂_pos]
    · rw [hFr_eq p, ← C.disc.extMap_eq]
      have hgt : R < ‖(p.1 : Euc2)‖ := not_le.mp hp
      have hp_pos : 0 < ‖(p.1 : Euc2)‖ := hR0.trans hgt
      let u₁ : ClosedD2 := ⟨‖(p.1 : Euc2)‖⁻¹ • p.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le), inv_mul_cancel₀ hp_pos.ne'])⟩
      have hu₁_norm : ‖(u₁ : Euc2)‖ = 1 := by
        dsimp [u₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le), inv_mul_cancel₀ hp_pos.ne']
      let sv := thinNormalScale ρ R ‖(p.1 : Euc2)‖
      have hsv_le : ‖sv • p.2.1‖ ≤ 1 := by
        have hb := thinNormalScale_bounds (r₀ := R) hρ1 ‖(p.1 : Euc2)‖
        rw [norm_smul, Real.norm_of_nonneg (hρ0.le.trans hb.1)]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, hb.2, norm_nonneg p.2.1, hρ0.le.trans hb.1]
      let q : StandardHandle := (u₁, ⟨sv • p.2.1, mem_closedBall_zero_iff.mpr hsv_le⟩)
      apply hη₁_sub
      refine Metric.mem_thickening_iff.mpr ⟨handleToEuc4 q, ⟨q, hu₁_norm, rfl⟩, ?_⟩
      rw [dist_eq_norm]; unfold handleToEuc4
      have h := norm_euc2ProdToEuc4_sub_le p.1.1 (sv • p.2.1) u₁.1 (sv • p.2.1)
      rw [sub_self, norm_zero, add_zero] at h
      have hdiff : p.1.1 - u₁.1 = (1 - ‖(p.1 : Euc2)‖⁻¹) • p.1.1 := by
        simp [u₁, sub_smul]
      have hd_eq : ‖p.1.1 - u₁.1‖ = 1 - ‖(p.1 : Euc2)‖ := by
        rw [hdiff, norm_smul, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr ((one_le_inv₀ hp_pos).mpr (mem_closedBall_zero_iff.mp p.1.2)))]
        field_simp [hp_pos.ne']; ring
      have hR_ge : 1 - η₁ / 2 ≤ R := le_max_right _ _
      linarith
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨(p.1, ⟨thinNormalScale ρ R ‖(p.1 : Euc2)‖ • p.2.1, ?_⟩), hp, (hFr_eq p).symm⟩
    have hb := thinNormalScale_bounds (r₀ := R) hρ1 ‖(p.1 : Euc2)‖
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ0.le.trans hb.1)]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2, hb.2, norm_nonneg p.2.1, hρ0.le.trans hb.1]
  · intro u
    rw [← discCoreMap4D_eq_core C'.disc u, ← discCoreMap4D_eq_core C.disc u]
    change C.disc.extMap (thinNormalMap4D ρ R (euc2ProdToEuc4 (u.1, 0))) = _
    rw [thinNormalMap4D_core]; rfl
  · intro u
    change C.disc.extMap (thinNormalMap4D ρ R (euc2ProdToEuc4 (u, 0))) = _
    rw [thinNormalMap4D_core]; rfl
  · intro hInj p₁ p₂ hEq
    rw [hFr_eq p₁, hFr_eq p₂] at hEq
    have hp := hInj hEq
    have h1 : p₁.1 = p₂.1 := (Prod.mk.inj hp).1
    have h2 : thinNormalScale ρ R ‖(p₁.1 : Euc2)‖ • p₁.2.1 =
        thinNormalScale ρ R ‖(p₂.1 : Euc2)‖ • p₂.2.1 :=
      congrArg Subtype.val (Prod.mk.inj hp).2
    rw [h1] at h2
    have hs_pos : 0 < thinNormalScale ρ R ‖(p₂.1 : Euc2)‖ :=
      lt_of_lt_of_le hρ0 (thinNormalScale_bounds (r₀ := R) hρ1 _).1
    exact Prod.ext h1 (Subtype.ext (smul_right_injective Euc2 hs_pos.ne' h2))
  · intro p hp
    refine ⟨(p.1, ⟨thinNormalScale ρ R ‖(p.1 : Euc2)‖ • p.2.1, ?_⟩), hp, (hFr_eq p).symm⟩
    have hb := thinNormalScale_bounds (r₀ := R) hρ1 ‖(p.1 : Euc2)‖
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ0.le.trans hb.1)]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2, hb.2, norm_nonneg p.2.1, hρ0.le.trans hb.1]

end CollarTools

/-! ## Section 2 — Grafted Stage-6 Twisted Collar Disjointness & Twisted Outlet Finalizer -/

section GraftedTwistedFinalize

private lemma ft02c1_unitMul_leftHalf_ne_nonnegReal {u : unitCircle} (hre : 0 < u.val.re)
    {a b r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) : u.val * toComplex (-a) b ≠ (r : ℂ) := by
  intro hEq
  have hmul := congrArg (fun z : ℂ => starRingEnd ℂ u.val * z) hEq
  have hu : starRingEnd ℂ u.val * u.val = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, unitSphere.unit]; norm_num
  rw [← mul_assoc, hu, one_mul] at hmul
  have hre_eq := congrArg Complex.re hmul
  simp [toComplex_re] at hre_eq; nlinarith

private lemma ft02c1_tower_support_eq_body5_union_stage6 {T : Tower} (dec : SixLevelTowerDecomp T)
    (ha : T.Admissible) :
    T.support = dec.body5Support ∪ ⋃ j : dec.Stage5Idx, (dec.stage6 j).support := by
  have ha₆ (i₁ i₂ i₃ i₄ i₅) : (Tower.attach (dec.r₆ i₁ i₂ i₃ i₄ i₅) (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible :=
    dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ (dec.eq₅ i₁ i₂ i₃ i₄ ▸ (dec.eq₄ i₁ i₂ i₃ ▸ (dec.eq₃ i₁ i₂ ▸
      (dec.eq₂ i₁ ▸ (dec.eq₁ ▸ ha).sub i₁).sub i₂).sub i₃).sub i₄).sub i₅
  ext x; constructor
  · intro hx
    rw [congrArg Tower.support dec.eq₁] at hx
    rcases hx with h1 | hx1
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
    · obtain ⟨i₁, hi₁⟩ := mem_iUnion.mp hx1
      rw [congrArg Tower.support (dec.eq₂ i₁)] at hi₁
      rcases hi₁ with h2 | hx2
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i₁, h2⟩)))))
      · obtain ⟨i₂, hi₂⟩ := mem_iUnion.mp hx2
        rw [congrArg Tower.support (dec.eq₃ i₁ i₂)] at hi₂
        rcases hi₂ with h3 | hx3
        · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i₁, mem_iUnion.mpr ⟨i₂, h3⟩⟩))))
        · obtain ⟨i₃, hi₃⟩ := mem_iUnion.mp hx3
          rw [congrArg Tower.support (dec.eq₄ i₁ i₂ i₃)] at hi₃
          rcases hi₃ with h4 | hx4
          · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i₁, mem_iUnion.mpr ⟨i₂, mem_iUnion.mpr ⟨i₃, h4⟩⟩⟩)))
          · obtain ⟨i₄, hi₄⟩ := mem_iUnion.mp hx4
            rw [congrArg Tower.support (dec.eq₅ i₁ i₂ i₃ i₄)] at hi₄
            rcases hi₄ with h5 | hx5
            · exact Or.inl (Or.inr (mem_iUnion.mpr
                ⟨i₁, mem_iUnion.mpr ⟨i₂, mem_iUnion.mpr ⟨i₃, mem_iUnion.mpr ⟨i₄, h5⟩⟩⟩⟩))
            · obtain ⟨i₅, hi₅⟩ := mem_iUnion.mp hx5
              rw [congrArg Tower.support (dec.eq₆ i₁ i₂ i₃ i₄ i₅)] at hi₅
              rcases hi₅ with h6 | hx6
              · exact Or.inr (mem_iUnion.mpr ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, h6⟩)
              · obtain ⟨o, ho⟩ := mem_iUnion.mp hx6
                rw [congrArg Tower.support (dec.leaf₆ i₁ i₂ i₃ i₄ i₅ o)] at ho
                have htip : x ∈ ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle o).support :=
                  ((ha₆ i₁ i₂ i₃ i₄ i₅).entry o).framedCircle_image_eq ▸ ho
                exact Or.inr (mem_iUnion.mpr ⟨⟨i₁, i₂, i₃, i₄, i₅⟩,
                  ((dec.stage6 ⟨i₁, i₂, i₃, i₄, i₅⟩).tips o).trans
                    (dec.stage6 ⟨i₁, i₂, i₃, i₄, i₅⟩).nostrict htip⟩)
  · rintro (hb | hs)
    · exact dec.body5Support_subset hb
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hs; exact dec.stage6_subset j hj

set_option maxHeartbeats 1800000 in
/-- **Grafted Stage-6 Twisted Collar Disjointness (`p1bStep3_grafted_twisted_collar_disj_base`)**:
Generalizes `p1bStep2_twisted_stage6_collar_disj_base` to ANY 6-level tower `T6` with
`dec : SixLevelTowerDecomp T6.tower`, Stage-5 index `j`, handle site `p`, normal gauge `(h, hh)`
normalized by `h (generatingCircle p .second 1) = 1`, and open-base twisted collar germ `hCollar`. -/
theorem p1bStep3_grafted_twisted_collar_disj_base
    {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (j : dec.Stage5Idx) (p : (dec.stage6 j).surface.sites.sites)
    (hL_disj : Disjoint T6.L (dec.stage6 j).interiorSupport)
    (hCol_disj : Disjoint (range T6.collar.collarMap)
      (T6.Φ '' ((dec.stage6 j).surface.outgoingBoundary (p, .second)).support))
    (h : (dec.stage6 j).surface.sites.ambientSurface → unitCircle)
    (hh : Continuous h)
    (hh_at1 : h ((dec.stage6 j).surface.sites.torusInclusion p.1 (1, 1)) = 1)
    {E_map : Euc4 → M}
    (hCollar : (T6.Φ ∘ (dec.stage6 j).surface.chart ∘ swarmNormalGauge h hh ∘
        (dec.stage6 j).surface.sites.outletChart p.1 .second 1) =ᶠ[𝓝ˢ attachingCircle]
      (E_map ∘ complexTwoToEuc4CLE_A8)) :
    ∃ (r_col δ : ℝ), 0 < r_col ∧ r_col < 1 ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ u v : Euc2, r_col ≤ ‖u‖ → ‖u‖ < 1 → ‖v‖ ≤ δ →
        E_map (euc2ProdToEuc4 (u, v)) ∉ T6.baseCarrier := by
  classical
  let st : TowerStage .partiallyCapped := dec.stage6 j
  let C : HandleSites := st.surface.sites
  let g_tw : complexTwoSpace → C.ambientSurface × ℂ :=
    swarmNormalGauge h hh ∘ C.outletChart p.1 .second 1
  have hGerm_M : E_map ∘ complexTwoToEuc4CLE_A8 =ᶠ[𝓝ˢ attachingCircle] T6.Φ ∘ st.surface.chart ∘ g_tw :=
    hCollar.symm
  have hSatt_in_zero : MapsTo g_tw attachingCircle C.zeroSection := by
    rintro _ ⟨u, rfl⟩
    simp only [g_tw, comp_apply, HandleSites.outletChart_on_circle, swarmNormalGauge_zero]
    exact ⟨(C.axisCircles_subset_interior (C.generatingCircle_axisCircles p.2 .second u)).1, rfl⟩
  have hSatt_img : (st.surface.chart ∘ g_tw) '' attachingCircle =
      (st.surface.outgoingBoundary (p, .second)).support := by
    have hpt_eq (u : unitCircle) : st.surface.chart (g_tw (circleInPlane u)) =
        st.surface.parametrization (C.generatingCircle p.1 .second u) := by
      simp only [g_tw, comp_apply, HandleSites.outletChart_on_circle, swarmNormalGauge_zero,
        FramedSurface.parametrization]
    ext y
    rw [(st.surface.outgoingBoundary (p, .second)).image_eq_range_circle, st.surface.circle_outgoingBoundary]
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, (hpt_eq u).symm⟩
    · rintro ⟨u, rfl⟩; exact ⟨circleInPlane u, circleInPlane_attachingCircle u, hpt_eq u⟩
  obtain ⟨O_ch0, hOch0_o, hZero_O0, hOch0_dif⟩ := st.surface.diffeoOn.extends_to_open C.isCompact_zeroSection
  have hSt_sub_W : st.support ⊆ T6.W :=
    (dec.stage6_subset j).trans (subset_union_left.trans T6.base_sub)
  let O_ch : Set (C.ambientSurface × ℂ) := O_ch0 ∩ st.surface.chart ⁻¹' T6.W
  have hOch_o : IsOpen O_ch := hOch0_dif.cont.isOpen_inter_preimage hOch0_o T6.openW
  have hZero_Och : C.zeroSection ⊆ O_ch := fun z hz =>
    ⟨hZero_O0 hz, hSt_sub_W (st.body (st.surface.image_eq ▸ mem_image_of_mem _ hz))⟩
  have _ : Finite dec.Stage5Idx := dec.finite_stage5Idx
  let K_rest : Set complexTwoSpace :=
    T6.L ∪ dec.body5Support ∪ ⋃ j' : {j' : dec.Stage5Idx // j' ≠ j}, (dec.stage6 j'.1).support
  have hBody5_cpt : IsCompact dec.body5Support := by
    unfold SixLevelTowerDecomp.body5Support
    refine (((dec.r₁.compact_support.union
      (isCompact_iUnion fun i₁ => (dec.r₂ i₁).compact_support)).union
      (isCompact_iUnion fun i₁ => isCompact_iUnion fun i₂ => (dec.r₃ i₁ i₂).compact_support)).union
      (isCompact_iUnion fun i₁ => isCompact_iUnion fun i₂ => isCompact_iUnion fun i₃ =>
        (dec.r₄ i₁ i₂ i₃).compact_support)).union
      (isCompact_iUnion fun i₁ => isCompact_iUnion fun i₂ => isCompact_iUnion fun i₃ =>
        isCompact_iUnion fun i₄ => (dec.r₅ i₁ i₂ i₃ i₄).compact_support)
  have hKrest_cpt : IsCompact K_rest :=
    (T6.compactL.union hBody5_cpt).union (isCompact_iUnion fun j' => (dec.stage6 j'.1).compact_support)
  have hKrest_disj : Disjoint K_rest (st.surface.outgoingBoundary (p, .second)).support := by
    refine (Disjoint.union_left (Disjoint.union_left hL_disj
      (p1bStep3_stage6_disj_body5 dec T6.admissible j).symm)
      (disjoint_iUnion_left.mpr fun ⟨j', hne⟩ => ?_)).mono_right (st.direct (p, .second))
    rw [disjoint_left]; intro x hx1 hx2
    by_cases hx_int : x ∈ (dec.stage6 j').interiorSupport
    · exact disjoint_left.mp (p1bStep3_stage6_pw dec T6.admissible hne) hx_int hx2
    · have hx_bdy : x ∈ (dec.stage6 j').surface.attachingBoundary.support := by
        by_contra hnb
        exact hx_int ((dec.stage6 j').interiorSupport_eq.symm ▸ ⟨hx1, hnb⟩)
      have hb_sub : (dec.stage6 j').surface.attachingBoundary.support ⊆ dec.body5Support := by
        rcases j' with ⟨a₁, a₂, a₃, a₄, a₅⟩
        have hha5 : (Tower.attach (dec.r₅ a₁ a₂ a₃ a₄) (dec.h₅ a₁ a₂ a₃ a₄)).Admissible :=
          dec.eq₅ a₁ a₂ a₃ a₄ ▸
            ((dec.eq₄ a₁ a₂ a₃ ▸ ((dec.eq₃ a₁ a₂ ▸ ((dec.eq₂ a₁ ▸
              ((dec.eq₁ ▸ T6.admissible).sub a₁)).sub a₂)).sub a₃)).sub a₄)
        have hct : (dec.h₅ a₁ a₂ a₃ a₄ a₅).attachingBoundary.support ⊆ (dec.r₅ a₁ a₂ a₃ a₄).support := by
          intro y hy
          have h1 : y ∈ ((dec.r₅ a₁ a₂ a₃ a₄).outletCircle a₅).support :=
            (hha5.entry a₅).framedCircle_image_eq ▸ hy
          exact ((dec.r₅ a₁ a₂ a₃ a₄).tips a₅).trans (dec.r₅ a₁ a₂ a₃ a₄).nostrict h1
        have heq_ab : (dec.stage6 ⟨a₁, a₂, a₃, a₄, a₅⟩).surface.attachingBoundary =
            (dec.h₅ a₁ a₂ a₃ a₄ a₅).attachingBoundary := by
          have := congrArg Tower.attachingBoundary (dec.eq₆ a₁ a₂ a₃ a₄ a₅)
          simpa [SixLevelTowerDecomp.stage6, Tower.attachingBoundary] using this.symm
        rw [heq_ab]
        exact fun y hy => Or.inr (mem_iUnion.mpr ⟨a₁, mem_iUnion.mpr ⟨a₂,
          mem_iUnion.mpr ⟨a₃, mem_iUnion.mpr ⟨a₄, hct hy⟩⟩⟩⟩)
      exact disjoint_left.mp (p1bStep3_stage6_disj_body5 dec T6.admissible j) hx2 (hb_sub hx_bdy)
  let K_fcaps : Set complexTwoSpace := ⋃ q ∈ (C.sites \ {p.1}), (st.cap q).image
  have hKfcaps_cpt : IsCompact K_fcaps :=
    (C.finite.subset sdiff_subset).isCompact_biUnion fun q _ => (st.cap q).isCompact_image
  have hKfcaps_disj : Disjoint K_fcaps (st.surface.outgoingBoundary (p, .second)).support := by
    refine disjoint_iUnion₂_left.mpr fun q ⟨hq, hqp⟩ => disjoint_left.mpr fun x hxq hxp => ?_
    have hxb : x ∈ (st.cap q).attachingBoundary.support :=
      st.contact rfl hq ▸ ⟨(st.surface.outgoingBoundary_subset_interior (p, .second) hxp).1, hxq⟩
    rw [(st.boundaryMatches rfl ⟨q, hq⟩).framedCircle_image_eq, FramedCircle.image_eq_range_circle,
      st.surface.circle_outgoingBoundary] at hxb
    rw [FramedCircle.image_eq_range_circle, st.surface.circle_outgoingBoundary] at hxp
    obtain ⟨u₁, hu₁⟩ := hxb; obtain ⟨u₂, hu₂⟩ := hxp
    have hxeq := st.surface.embeddingOn_parametrization.injOn
      (C.axisCircles_subset_interior (C.generatingCircle_axisCircles hq .first u₁)).1
      (C.axisCircles_subset_interior (C.generatingCircle_axisCircles p.2 .second u₂)).1 (hu₁.trans hu₂.symm)
    exact hqp (C.torusInclusion_eq hq p.2
      (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .first u₁)))
      (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .second u₂))) hxeq).1
  let cap_p : FramedSurface := st.cap p.1
  obtain ⟨U_cap, hUcap_o, hAtt_Ucap, hCap_eq⟩ := mem_nhdsSet_iff_exists.mp (st.boundaryMatches rfl p)
  let f_cap1 : ℂ → C.ambientSurface × ℂ := fun z' =>
    C.outletChart p.1 .first (st.surface.outletRotation (p, .first)) (z', 0)
  have hfcap1_eq (w : ℂ) : f_cap1 w =
      (C.generatingCircle p.1 .first (radialDirection w), ((1 - ‖w‖ : ℝ) : ℂ)) :=
    C.outletChart_base .first p.1 _ w
  have hfcap1_cont : ContinuousOn f_cap1 ({(0 : ℂ)}ᶜ) := continuousOn_of_forall_continuousAt fun z' hz' => by
    rw [show f_cap1 = fun w => (C.generatingCircle p.1 .first (radialDirection w), ((1 - ‖w‖ : ℝ) : ℂ))
      from funext hfcap1_eq]
    exact (ContinuousAt.comp ((C.generatingCircle_embeddingOn p.2 .first).cont.continuousAt univ_mem)
      (SmoothAt.radialDirection_smoothAt hz').continuousAt).prodMk
      (Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.sub continuous_norm.continuousAt))
  let U_cap_z : Set ℂ := ({(0 : ℂ)}ᶜ ∩ f_cap1 ⁻¹' O_ch) ∩ {z' : ℂ | (z', (0 : ℂ)) ∈ U_cap}
  have hS1_Ucapz : Metric.sphere (0 : ℂ) 1 ⊆ U_cap_z := fun z' hz' => by
    have hzn : ‖z'‖ = 1 := mem_sphere_zero_iff_norm.mp hz'
    have hatt : (z', (0 : ℂ)) ∈ attachingCircle := attachingCircle_iff.mpr ⟨hzn, rfl⟩
    exact ⟨⟨fun h0 => by rw [h0, norm_zero] at hzn; norm_num at hzn,
      hZero_Och (C.outletChart_maps .first p.2 hatt)⟩, hAtt_Ucap hatt⟩
  obtain ⟨η_cap, hηc_pos, hηc_sub⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open
    ((hfcap1_cont.isOpen_inter_preimage isClosed_singleton.isOpen_compl hOch_o).inter
      (hUcap_o.preimage (continuous_id.prodMk continuous_const))) hS1_Ucapz
  let ρ_cap : ℝ := max (1 / 2) (1 - η_cap / 2)
  have hρc_pos : 0 < ρ_cap := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hρc_lt1 : ρ_cap < 1 := max_lt (by norm_num) (by linarith)
  have hcap_outer {z' : ℂ} (hz1 : ‖z'‖ ≤ 1) (hzr : ρ_cap ≤ ‖z'‖) : z' ∈ U_cap_z := by
    have hzp : 0 < ‖z'‖ := hρc_pos.trans_le hzr
    let u₁ : ℂ := ((‖z'‖)⁻¹ : ℝ) • z'
    apply hηc_sub; refine Metric.mem_thickening_iff.mpr ⟨u₁, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzp.le), inv_mul_cancel₀ hzp.ne']), ?_⟩
    rw [dist_eq_norm, show z' - u₁ = ((1 - (‖z'‖)⁻¹ : ℝ)) • z' by simp [u₁, sub_smul], norm_smul,
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ((one_le_inv₀ hzp).mpr hz1))]
    have hnd : -(1 - (‖z'‖)⁻¹) * ‖z'‖ = 1 - ‖z'‖ := by field_simp [hzp.ne']; ring
    rw [hnd]; linarith [(le_max_right (1 / 2 : ℝ) (1 - η_cap / 2)).trans hzr]
  let K_cap_in : Set complexTwoSpace :=
    cap_p.parametrization '' (cap_p.sites.planeInclusion ''
      (cap_p.sites.puncturedDisk ∩ Metric.closedBall (0 : ℂ) ρ_cap))
  have hKcapin_cpt : IsCompact K_cap_in :=
    ((cap_p.sites.isCompact_puncturedDisk.inter_right (isCompact_closedBall (0 : ℂ) ρ_cap).isClosed).image_of_continuousOn
      (cap_p.sites.diffeoOn_planeInclusion.cont.mono (inter_subset_left.trans cap_p.sites.puncturedDisk_subset_chart))).image_of_continuousOn
      (cap_p.continuousOn_parametrization.mono (by rintro _ ⟨z', hz', rfl⟩; exact cap_p.sites.plane_mem_surface hz'.1))
  have hKcapin_disj : Disjoint K_cap_in (st.surface.outgoingBoundary (p, .second)).support := by
    rw [disjoint_left]; rintro _ ⟨_, ⟨z', ⟨hzp, hzr⟩, rfl⟩, rfl⟩ hxp
    have hnotb : cap_p.parametrization (cap_p.sites.planeInclusion z') ∉ cap_p.attachingBoundary.support := by
      rw [← cap_p.image_boundary_eq_support]; rintro ⟨xb, hxb, heq⟩
      have hx_int : cap_p.sites.planeInclusion z' ∈ cap_p.sites.interior :=
        (cap_p.sites.planeInclusion_mem_interior_iff (cap_p.sites.puncturedDisk_subset_chart hzp)).mpr
          ((mem_closedBall_zero_iff.mp hzr).trans_lt hρc_lt1)
      exact hx_int.2 ((cap_p.embeddingOn_parametrization.injOn
        (cap_p.sites.boundary_subset_surface hxb) hx_int.1 heq) ▸ hxb)
    exact disjoint_left.mp (st.disjointFromSurface rfl p.1 p.2)
      (st.surface.outgoingBoundary_subset_interior (p, .second) hxp).1
      ⟨mem_image_of_mem _ (cap_p.sites.plane_mem_surface hzp), hnotb⟩
  have hh_cont_re : ContinuousAt (fun t : ℝ =>
      (h (C.torusInclusion p.1 (circleParam t, (1 : unitCircle)))).val.re) 0 := by
    have hc1 : ContinuousAt (fun t : ℝ => (circleParam t, (1 : unitCircle))) 0 :=
      (smoothAt_circleParam 0).continuousAt.prodMk continuousAt_const
    have hm1 : (circleParam (0 : ℝ), (1 : unitCircle)) ∈ torusChartSource := by
      rw [circleParam_zero]
      exact puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .second 1))
    have hc2 : ContinuousAt (C.torusInclusion p.1) (circleParam 0, (1 : unitCircle)) :=
      (C.diffeoOn_torusInclusion p.2).cont.continuousAt (open_torusChartSource.mem_nhds hm1)
    exact ContinuousAt.comp (g := fun z : C.ambientSurface => (h z).val.re)
      (Complex.continuous_re.continuousAt.comp (continuous_subtype_val.continuousAt.comp hh.continuousAt))
      (ContinuousAt.comp (g := C.torusInclusion p.1) hc2 hc1)
  have hh_pos0 : (0 : ℝ) < (h (C.torusInclusion p.1 (circleParam (0 : ℝ), (1 : unitCircle)))).val.re := by
    rw [circleParam_zero, hh_at1]; norm_num
  obtain ⟨δ_h, hδh_pos, hδh_re⟩ := Metric.eventually_nhds_iff.mp
    (hh_cont_re.eventually ((isOpen_lt continuous_const continuous_id).mem_nhds hh_pos0))
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {q : StandardHandle | (1 / 4 : ℝ) ≤ ‖(q.1 : Euc2)‖}).isCompact)
  have hCol_cl : IsClosed (range T6.collar.collarMap) :=
    (isCompact_range T6.collar.isEmbedding.continuous).isClosed
  let K_bad : Set complexTwoSpace := K_rest ∪ K_fcaps ∪ K_cap_in
  have hKbad_cl : IsClosed K_bad := ((hKrest_cpt.union hKfcaps_cpt).union hKcapin_cpt).isClosed
  have hKbad_disj : Disjoint K_bad (st.surface.outgoingBoundary (p, .second)).support :=
    (hKrest_disj.union_left hKfcaps_disj).union_left hKcapin_disj
  have hev_all : ∀ q ∈ attachingCircle, ∀ᶠ x in 𝓝 q,
      E_map (complexTwoToEuc4CLE_A8 x) = T6.Φ (st.surface.chart (g_tw x)) ∧
      g_tw x ∈ O_ch ∧ st.surface.chart (g_tw x) ∉ K_bad ∧
      T6.Φ (st.surface.chart (g_tw x)) ∉ range T6.collar.collarMap ∧
      (circleParam x.2.re, radialDirection x.1) ∈ torusChartSource := by
    rintro _ ⟨u, rfl⟩
    have hq_att := circleInPlane_attachingCircle u
    have hgtw_ca : ContinuousAt g_tw (circleInPlane u) := (swarmNormalGauge h hh).continuous.continuousAt.comp
      (((C.outletChart_diffeoOn .second p.2 fun x => SmoothAt.const x (1 : unitCircle)).localDiffeoAt _
        hq_att).smoothAt.continuousAt)
    have hch_ca : ContinuousAt (st.surface.chart ∘ g_tw) (circleInPlane u) :=
      ContinuousAt.comp (g := st.surface.chart)
        (hOch0_dif.cont.continuousAt (hOch0_o.mem_nhds (hZero_O0 (hSatt_in_zero hq_att)))) hgtw_ca
    have hΦ_ca : ContinuousAt (T6.Φ ∘ st.surface.chart ∘ g_tw) (circleInPlane u) :=
      ContinuousAt.comp (g := T6.Φ)
        (T6.smooth.continuousOn.continuousAt (T6.openW.mem_nhds (hZero_Och (hSatt_in_zero hq_att)).2)) hch_ca
    have hpt_out : st.surface.chart (g_tw (circleInPlane u)) ∈ (st.surface.outgoingBoundary (p, .second)).support :=
      hSatt_img ▸ mem_image_of_mem _ hq_att
    have htor_ca : ContinuousAt (fun x : complexTwoSpace => (circleParam x.2.re, radialDirection x.1))
        (circleInPlane u) :=
      ((smoothAt_circleParam _).continuousAt.comp (Complex.continuous_re.continuousAt.comp continuous_snd.continuousAt)).prodMk
        (ContinuousAt.comp (g := radialDirection) (SmoothAt.radialDirection_smoothAt (unitSphere.ne u)).continuousAt
          continuous_fst.continuousAt)
    have htor_in : (circleParam (circleInPlane u).2.re, radialDirection (circleInPlane u).1) ∈ torusChartSource := by
      simp only [circleInPlane, Complex.zero_re, circleParam_zero, radialDirection_at]
      exact puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .second u))
    filter_upwards [hGerm_M.filter_mono (nhds_le_nhdsSet hq_att),
      hgtw_ca.eventually (hOch_o.mem_nhds (hZero_Och (hSatt_in_zero hq_att))),
      hch_ca.eventually (hKbad_cl.isOpen_compl.mem_nhds (disjoint_right.mp hKbad_disj hpt_out)),
      hΦ_ca.eventually (hCol_cl.isOpen_compl.mem_nhds (disjoint_right.mp hCol_disj (mem_image_of_mem _ hpt_out))),
      htor_ca.eventually (open_torusChartSource.mem_nhds htor_in)] with x h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨U_all, hUall_o, hAtt_Uall, hUall_prop⟩ :=
    mem_nhdsSet_iff_exists.mp (eventually_nhdsSet_iff_forall.mpr hev_all)
  have hAtt_cpt : IsCompact attachingCircle := by
    rw [show attachingCircle = Metric.sphere (0 : ℂ) 1 ×ˢ {(0 : ℂ)} from by
      ext ⟨a, b⟩; simp [attachingCircle_iff]]
    exact (isCompact_sphere (0 : ℂ) 1).prod isCompact_singleton
  obtain ⟨η, hη_pos, hη_sub⟩ := hAtt_cpt.exists_thickening_subset_open hUall_o hAtt_Uall
  let r_col : ℝ := max (1 / 2) (1 - η / 2)
  let δ : ℝ := min 1 (min (η / 2) (δ_h / 2))
  refine ⟨r_col, δ, lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith),
    lt_min zero_lt_one (lt_min (half_pos hη_pos) (half_pos hδh_pos)), min_le_left _ _, ?_⟩
  intro u v hu_ge hu_lt hv_le
  let q : complexTwoSpace := (complexToEuc2CLE_A8.symm u, complexToEuc2CLE_A8.symm v)
  have hq_euc : complexTwoToEuc4CLE_A8 q = euc2ProdToEuc4 (u, v) := by
    simp [q, complexTwoToEuc4CLE_A8_apply]
  have hq1_norm : ‖q.1‖ = ‖u‖ := complexToEuc2CLE_A8_symm_norm u
  have hq2_norm : ‖q.2‖ = ‖v‖ := complexToEuc2CLE_A8_symm_norm v
  have hq1_pos : 0 < ‖q.1‖ := by rw [hq1_norm]; linarith [le_max_left (1 / 2 : ℝ) (1 - η / 2)]
  have hq_in : q ∈ U_all := by
    let u₁ : ℂ := ((‖q.1‖)⁻¹ : ℝ) • q.1
    apply hη_sub; refine Metric.mem_thickening_iff.mpr ⟨(u₁, 0), attachingCircle_iff.mpr
      ⟨by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq1_pos.le), inv_mul_cancel₀ hq1_pos.ne'], rfl⟩, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]; refine ⟨?_, ?_⟩
    · rw [dist_eq_norm, show q.1 - u₁ = (1 - (‖q.1‖)⁻¹ : ℝ) • q.1 by simp [u₁, sub_smul], norm_smul,
        Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ((one_le_inv₀ hq1_pos).mpr (hq1_norm ▸ hu_lt.le)))]
      have hnd : -(1 - (‖q.1‖)⁻¹) * ‖q.1‖ = 1 - ‖q.1‖ := by field_simp [hq1_pos.ne']; ring
      rw [hnd, hq1_norm]; linarith [(le_max_right (1 / 2 : ℝ) (1 - η / 2)).trans hu_ge]
    · rw [dist_zero_right, hq2_norm]
      exact hv_le.trans_lt (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hη_pos))
  obtain ⟨hEqM, hg_O, hg_notBad, hg_notCol, htor_mem⟩ := hUall_prop hq_in
  rw [← hq_euc, hEqM]; rintro (⟨y, hy_base, hy_eq⟩ | hy_col)
  · have hy_ch : y = st.surface.chart (g_tw q) := T6.injective (T6.base_sub hy_base) hg_O.2 hy_eq
    have hy_st : st.surface.chart (g_tw q) ∈ st.support := by
      have hsub : T6.tower.support ∪ T6.L ⊆ st.support ∪ K_rest := by
        intro z hz; rcases hz with hT' | hL
        · rw [ft02c1_tower_support_eq_body5_union_stage6 dec T6.admissible] at hT'
          rcases hT' with hB | hC
          · exact Or.inr (Or.inl (Or.inr hB))
          · obtain ⟨j', hj'⟩ := mem_iUnion.mp hC
            by_cases he : j' = j
            · exact Or.inl (by subst he; exact hj')
            · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨j', he⟩, hj'⟩))
        · exact Or.inr (Or.inl (Or.inl hL))
      exact (hsub (hy_ch ▸ hy_base)).resolve_right fun hkr => hg_notBad (Or.inl (Or.inl hkr))
    rw [st.support_eq_caps_union rfl] at hy_st
    have hgtw_val := l4BodyPush_swarmNormalGauge_rotates_collarRadial C p.1 h hh q.1 q.2
    rcases hy_st with hsurf | hcaps
    · rw [st.surface.image_eq] at hsurf; obtain ⟨z₀, hz₀, hz₀_eq⟩ := hsurf
      have hsnd := congrArg Prod.snd (hOch0_dif.injOn (hZero_O0 hz₀) hg_O.1 hz₀_eq)
      rw [hz₀.2] at hsnd; change 0 = (g_tw q).2 at hsnd; rw [show g_tw q = _ from hgtw_val] at hsnd
      exact mul_ne_zero (unitSphere.ne _) (fun h0 => by
        have := congrArg Complex.re h0; simp [toComplex_re, hq1_norm] at this; linarith) hsnd.symm
    · obtain ⟨q', hq', hq'_mem⟩ := mem_iUnion₂.mp hcaps
      by_cases hqp : q' = p.1
      · subst hqp; obtain ⟨xc, hxc_s, hxc_eq⟩ := hq'_mem
        have hxc_pl : xc ∈ cap_p.sites.planeInclusion '' cap_p.sites.puncturedDisk :=
          hxc_s.resolve_right (by simp [HandleSites.handles, st.capsHaveNoSites rfl p.1 p.2])
        obtain ⟨z', hz'_pd, rfl⟩ := hxc_pl
        by_cases hzr : ‖z'‖ ≤ ρ_cap
        · exact hg_notBad (Or.inr ⟨_, ⟨z', ⟨hz'_pd, mem_closedBall_zero_iff.mpr hzr⟩, rfl⟩, hxc_eq⟩)
        · have hz'_u := hcap_outer (mem_closedBall_zero_iff.mp hz'_pd.1) (le_of_not_ge hzr)
          have hyeq : cap_p.chart (cap_p.sites.thickenedBase (z', 0)) = st.surface.chart (f_cap1 z') :=
            hCap_eq hz'_u.2
          change cap_p.chart (cap_p.sites.thickenedBase (z', 0)) = _ at hxc_eq; rw [hyeq] at hxc_eq
          have hpeq := hOch0_dif.injOn hz'_u.1.2.1 hg_O.1 hxc_eq
          rw [hfcap1_eq z', show g_tw q = _ from hgtw_val] at hpeq
          have hfst := (C.torusInclusion_eq p.2 p.2
            (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes .first (radialDirection z'))))
            htor_mem (Prod.mk.inj hpeq).1).2
          have hsnd := (Prod.mk.inj hpeq).2.symm; rw [(Prod.mk.inj hfst).2.symm] at hsnd
          have hq2_lt : ‖q.2‖ < δ_h := by
            rw [hq2_norm]
            exact hv_le.trans_lt (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδh_pos))
          have hre_pos : 0 < (h (C.torusInclusion p.1 (circleParam q.2.re, 1))).val.re :=
            hδh_re (by rw [Real.dist_eq, sub_zero]; exact (Complex.abs_re_le_norm q.2).trans_lt hq2_lt)
          exact ft02c1_unitMul_leftHalf_ne_nonnegReal hre_pos (by rw [hq1_norm]; linarith)
            (sub_nonneg.mpr (mem_closedBall_zero_iff.mp hz'_pd.1)) hsnd
      · exact hg_notBad (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨q', ⟨hq', hqp⟩, hq'_mem⟩)))
  · exact hg_notCol hy_col

set_option maxHeartbeats 2400000 in
/-- **Grafted Twisted Outlet-Disk Finalizer (`p1bStep3_finalize_twisted_outletDisk`)**:
Converts a body-clear balanced generic `SmoothCap4D b` with twisted collar match + smooth null-winding
angle lift `θ` on `{d < ‖u‖ < R_c}` into a literal `SwarmLevel4OutletDisk` whose open framing stays
in `Ω_star` and avoids `T6.baseCarrier`! -/
theorem p1bStep3_finalize_twisted_outletDisk
    {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (t : T6.tower.Terminal) (j : dec.Stage5Idx) (p : (dec.stage6 j).surface.sites.sites)
    (ht_bdy : T6.tower.terminalBoundary t = (dec.stage6 j).surface.outgoingBoundary (p, .second))
    (hL_disj : Disjoint T6.L (dec.stage6 j).interiorSupport)
    (hCol_disj : Disjoint (range T6.collar.collarMap)
      (T6.Φ '' ((dec.stage6 j).surface.outgoingBoundary (p, .second)).support))
    (h : (dec.stage6 j).surface.sites.ambientSurface → unitCircle)
    (hh : Continuous h)
    (hh_at1 : h ((dec.stage6 j).surface.sites.torusInclusion p.1 (1, 1)) = 1)
    (hTw_germ : (T6.Φ ∘ (T6.tower.terminalBoundary t).chart) =ᶠ[𝓝ˢ attachingCircle]
      (T6.Φ ∘ (dec.stage6 j).surface.chart ∘ swarmNormalGauge h hh ∘
        (dec.stage6 j).surface.sites.outletChart p.1 .second 1))
    {b : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b)
    (hGen : P1BStep2GenericCap P.orient C)
    (hBal : discSelfInterSignSum P.orient C.disc = 0)
    (hOpen_clear : ∀ u : Euc2, ‖u‖ < 1 → discCoreMap4D C.disc u ∉ T6.baseCarrier)
    {U_col : Set Euc4} {V_col : Set M} {Φ_inv : M → Euc4} {d R_c ε_c : ℝ}
    (hUcol_o : IsOpen U_col) (hVcol_o : IsOpen V_col)
    (hd0 : 0 < d) (hd1 : d < 1) (hR1 : 1 < R_c) (hε0 : 0 < ε_c)
    (hAnn_U : {q : Euc4 | d < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R_c ∧
      ‖(euc4ToEuc2Prod q).2‖ < ε_c} ⊆ U_col)
    (hΦcol_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      (T6.Φ ∘ (T6.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) U_col)
    (hΦcol_bij : ∀ q ∈ U_col, Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((T6.Φ ∘ (T6.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) q) ∘
        (T6.Φ ∘ (T6.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm)) q))
    (hΦcol_maps : MapsTo (T6.Φ ∘ (T6.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) U_col V_col)
    (hΦinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col)
    (hΦ_left : ∀ q ∈ U_col, Φ_inv ((T6.Φ ∘ (T6.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) q) = q)
    (hΦ_right : ∀ y ∈ V_col, (T6.Φ ∘ (T6.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) (Φ_inv y) = y)
    (hCol_match : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_c →
      C.disc.extMap (euc2ProdToEuc4 (u, 0)) =
        (T6.Φ ∘ (T6.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0)))
    (θ : Euc2 → ℝ)
    (hA_det_pos : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_c →
      0 < LinearMap.det (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap)
    (hθ_cd : ContDiffOn ℝ ∞ θ {u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R_c})
    (hθ_cos : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_c →
      let A := normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C.disc.extMap) (euc2ProdToEuc4 (u, 0)))
      Real.cos (θ u) = A (euc2BasisFun 0) 0 / Real.sqrt ((A (euc2BasisFun 0) 0) ^ 2 + (A (euc2BasisFun 0) 1) ^ 2))
    (hθ_sin : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_c →
      let A := normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ C.disc.extMap) (euc2ProdToEuc4 (u, 0)))
      Real.sin (θ u) = A (euc2BasisFun 0) 1 / Real.sqrt ((A (euc2BasisFun 0) 0) ^ 2 + (A (euc2BasisFun 0) 1) ^ 2))
    {Ω_star : Set M} (hΩ_o : IsOpen Ω_star) (hΩ_obs : Disjoint Ω_star OG.obstacleWExt)
    (hC_Ω : range C.disc.core ⊆ Ω_star) :
    ∃ F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt (T6.tower.terminalBoundary t)
        T6.Φ (T6.D_o t) (T6.U_mod t),
      range F.disc.disc.framing ⊆ Ω_star ∧
      (∀ u : ClosedD2, F.disc.disc.core u = C.disc.core u) ∧
      Disjoint (F.disc.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2}) T6.baseCarrier := by
  classical
  obtain ⟨F₀, hCore0, hFr0⟩ := l4Disk_outletDisk_of_balanced_angleLift P.orient C
    (T6.tower.terminalBoundary t) T6.Φ (T6.D_o t) (T6.U_mod t)
    (T6.D_diffeo t) (T6.D_germ t) (T6.model_open t) (T6.model_disk t)
    hGen.dp_open hGen.transverse hGen.no_triple hBal
    hUcol_o hVcol_o hd0 hd1 hR1 hε0 hAnn_U hΦcol_cd hΦcol_bij hΦcol_maps hΦinv_cd hΦ_left hΦ_right
    hCol_match θ hA_det_pos hθ_cd hθ_cos hθ_sin hΩ_o hΩ_obs hC_Ω
  have hCollar_tw : (T6.Φ ∘ (dec.stage6 j).surface.chart ∘ swarmNormalGauge h hh ∘
      (dec.stage6 j).surface.sites.outletChart p.1 .second 1) =ᶠ[𝓝ˢ attachingCircle]
      (F₀.disc.disc.extMap ∘ complexTwoToEuc4CLE_A8) := hTw_germ.symm.trans F₀.collar
  obtain ⟨r_col, δ, _, hrcol_lt1, hδ0, hδ1, hCol_clear⟩ :=
    p1bStep3_grafted_twisted_collar_disj_base T6 dec j p hL_disj hCol_disj h hh hh_at1 hCollar_tw
  obtain ⟨φ, a, ha0, hφ_cd, hφ_inj, hφ_bij, hφ_id, hφ_le_norm, hφ_le_δ⟩ :=
    p1bStep3_exists_normalContraction hδ0 hδ1
  let G : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, φ (euc4ToEuc2Prod z).2)
  have hG_cd : ContDiff ℝ ∞ G :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk (hφ_cd.comp euc4SndCLM.contDiff))
  have hG_inj : Injective G := fun x y hxy => by
    have hp := congrArg euc4ToEuc2Prod hxy; simp only [G, euc4ToEuc2Prod_euc2ProdToEuc4] at hp
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, ← euc2ProdToEuc4_euc4ToEuc2Prod y,
      Prod.ext (Prod.mk.inj hp).1 (hφ_inj (Prod.mk.inj hp).2)]
  have hG_bij (z : Euc4) : Function.Bijective (fderiv ℝ G z) := by
    let dG : Euc4 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp (euc4FstCLM.prod ((fderiv ℝ φ (euc4SndCLM z)).comp euc4SndCLM))
    have hdG_ev (w : Euc4) :
        dG w = euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, fderiv ℝ φ (euc4SndCLM z) (euc4ToEuc2Prod w).2) := rfl
    have hG_has : HasFDerivAt G dG z := euc2ProdToEuc4CLM.hasFDerivAt.comp z
      (euc4FstCLM.hasFDerivAt.prodMk ((hφ_cd.differentiable (by simp) _).hasFDerivAt.comp z euc4SndCLM.hasFDerivAt))
    rw [hG_has.fderiv]
    have hinj : Injective dG := fun x y hxy => by
      have hp := congrArg euc4ToEuc2Prod hxy
      rw [hdG_ev x, hdG_ev y, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hp
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, ← euc2ProdToEuc4_euc4ToEuc2Prod y,
        Prod.ext (Prod.mk.inj hp).1 ((hφ_bij _).1 (Prod.mk.inj hp).2)]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let mapH (q : StandardHandle) : StandardHandle :=
    (q.1, ⟨φ q.2.1, mem_closedBall_zero_iff.mpr ((hφ_le_norm q.2.1).trans (mem_closedBall_zero_iff.mp q.2.2))⟩)
  have hG_H (q : StandardHandle) : G (handleToEuc4 q) = handleToEuc4 (mapH q) := by
    simp [G, handleToEuc4, mapH, euc4ToEuc2Prod_euc2ProdToEuc4]
  let E₁ : Euc4 → M := F₀.disc.disc.extMap ∘ G
  have hE1_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E₁ :=
    F₀.disc.disc.contMDiff_extMap.comp hG_cd.contMDiff
  have hE1_sub : E₁ '' (handleToEuc4 '' (Set.univ : Set StandardHandle)) ⊆ range F₀.disc.disc.framing := by
    rintro _ ⟨_, ⟨q, _, rfl⟩, rfl⟩
    exact ⟨mapH q, by change F₀.disc.disc.framing (mapH q) = F₀.disc.disc.extMap (G (handleToEuc4 q)); rw [hG_H, F₀.disc.disc.extMap_eq]⟩
  have hE1_bij (q : StandardHandle) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E₁ (handleToEuc4 q)) ∘ E₁) (handleToEuc4 q)) := by
    have hAt : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (F₀.disc.disc.extMap (G (handleToEuc4 q))) ∘ F₀.disc.disc.extMap) (G (handleToEuc4 q)) :=
      (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
        (mem_chart_source Euc4 _))).comp _ F₀.disc.disc.contMDiff_extMap.contMDiffAt
    have hch := ((contMDiffAt_iff_contDiffAt.mp hAt).differentiableAt (by simp)).hasFDerivAt.comp
      (handleToEuc4 q) (hG_cd.differentiable (by simp) _).hasFDerivAt
    change Function.Bijective (fderiv ℝ
      ((chartAt Euc4 (F₀.disc.disc.extMap (G (handleToEuc4 q))) ∘ F₀.disc.disc.extMap) ∘ G) (handleToEuc4 q))
    rw [hch.fderiv, hG_H]; exact (F₀.disc.bij_fderiv (mapH q)).comp (hG_bij _)
  have hBdy_eq (q : attachingRegion) : E₁ (handleToEuc4 q.1) = F₀.b.map ⟨mapH q.1, q.2⟩ := by
    change F₀.disc.disc.extMap (G (handleToEuc4 q.1)) = _
    rw [hG_H, F₀.disc.disc.extMap_eq, F₀.disc.disc.agrees_boundary ⟨mapH q.1, q.2⟩]
  have hBdy_inj : Injective (fun q : attachingRegion => E₁ (handleToEuc4 q.1)) := fun q₁ q₂ hEq => by
    dsimp only at hEq; rw [hBdy_eq q₁, hBdy_eq q₂] at hEq
    have h1 := congrArg handleToEuc4 (congrArg Subtype.val (F₀.b.isEmbedding.injective hEq))
    rw [← hG_H, ← hG_H] at h1; exact Subtype.ext (isEmbedding_handleToEuc4.injective (hG_inj h1))
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  let b₁ : FramedDiskBoundary M OG.obstacleWExt :=
    { map := fun q => E₁ (handleToEuc4 q.1)
      isEmbedding := ((hE1_cd.continuous.comp
        (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding hBdy_inj).isEmbedding
      disjoint_obstacle := (F₀.disc.disc.disjoint_K.mono_left hE1_sub).mono_left (by
        rintro _ ⟨q, rfl⟩; exact ⟨handleToEuc4 q.1, ⟨q.1, mem_univ _, rfl⟩, rfl⟩) }
  let disc₁ : CInfFramedDisc b₁ :=
    cinfFramedDisc_of_global_smooth_l4 b₁ E₁ hE1_cd (fun _ => rfl) (F₀.disc.disc.disjoint_K.mono_left hE1_sub) hE1_bij
  let C₁ : SmoothCap4D b₁ :=
    { disc := disc₁, bij_fderiv := hE1_bij
      open_disj_bdy := by
        rw [disjoint_left]; rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂⟩
        have hp' : disc₁.framing q₁ = F₀.disc.disc.framing (mapH q₁) := by
          rw [← disc₁.extMap_eq]; change F₀.disc.disc.extMap (G (handleToEuc4 q₁)) = _
          rw [hG_H, F₀.disc.disc.extMap_eq]
        exact disjoint_left.mp F₀.disc.open_disj_bdy ⟨mapH q₁, hq₁, rfl⟩
          ⟨⟨mapH q₂.1, q₂.2⟩, (by rw [← hp', ← hq₂]; exact hBdy_eq q₂ : F₀.disc.disc.framing (mapH q₁) = _).symm⟩ }
  have hC1_core (u : Euc2) : discCoreMap4D C₁.disc u = discCoreMap4D F₀.disc.disc u := by
    change F₀.disc.disc.extMap (G (euc2ProdToEuc4 (u, 0))) = _
    simp [G, euc4ToEuc2Prod_euc2ProdToEuc4, hφ_id 0 (by simpa using ha0)]; rfl
  have hC1_germ : F₀.disc.disc.extMap ∘ complexTwoToEuc4CLE_A8 =ᶠ[𝓝ˢ attachingCircle]
      C₁.disc.extMap ∘ complexTwoToEuc4CLE_A8 := by
    let U_v : Set complexTwoSpace := {z | ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 z)).2‖ < a}
    have hAtt_v : attachingCircle ⊆ U_v := by
      rintro ⟨z1, z2⟩ hz; rw [attachingCircle_iff] at hz; have hz2 : z2 = 0 := hz.2; subst hz2
      change ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 (z1, 0))).2‖ < a
      rw [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4, map_zero, norm_zero]; exact ha0
    exact Filter.eventuallyEq_of_mem
      ((isOpen_lt (continuous_norm.comp (euc4SndCLM.continuous.comp complexTwoToEuc4CLE_A8.continuous))
        continuous_const).mem_nhdsSet.mpr hAtt_v) fun z hz => by
      change F₀.disc.disc.extMap (complexTwoToEuc4CLE_A8 z) = F₀.disc.disc.extMap (G (complexTwoToEuc4CLE_A8 z))
      have hz' : ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 z)).2‖ < a := hz
      congr 1; dsimp only [G]; rw [hφ_id _ hz', euc2ProdToEuc4_euc4ToEuc2Prod]
  let V : Set M := T6.baseCarrierᶜ
  let R_th : ℝ := max (1 / 2) r_col
  have hR0 : 0 < R_th := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hR1_th : R_th < 1 := max_lt (by norm_num) hrcol_lt1
  have hL_sub : euc2ProdToEuc4 '' (closedBall (0 : Euc2) R_th ×ˢ {(0 : Euc2)}) ⊆ C₁.disc.extMap ⁻¹' V := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; have hv0 : v = 0 := hv; subst hv0
    have hlt1 : ‖u‖ < 1 := (mem_closedBall_zero_iff.mp hu).trans_lt hR1_th
    change discCoreMap4D C₁.disc u ∉ T6.baseCarrier
    rw [hC1_core u, hCore0 u (mem_closedBall_zero_iff.mpr hlt1.le)]
    exact hOpen_clear u hlt1
  obtain ⟨η_th, hηt_pos, hηt_sub⟩ :=
    (((isCompact_closedBall (0 : Euc2) R_th).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open
      (T6.isCompact_baseCarrier.isClosed.isOpen_compl.preimage C₁.disc.contMDiff_extMap.continuous) hL_sub
  let ρ_th : ℝ := min 1 (η_th / 2)
  have hρ0 : 0 < ρ_th := lt_min zero_lt_one (half_pos hηt_pos)
  have hρ1 : ρ_th ≤ 1 := min_le_left _ _
  let C₂ : SmoothCap4D b₁ := C₁.thinNormal hρ0 hρ1 hR0 hR1_th
  have hC2_open_V : C₂.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} ⊆ V := by
    rintro _ ⟨q, hq, rfl⟩
    by_cases hpr : ‖(q.1 : Euc2)‖ ≤ R_th
    · change (C₁.thinNormal hρ0 hρ1 hR0 hR1_th).disc.framing q ∈ V
      rw [C₁.thinNormal_framing_of_le hρ0 hρ1 hR0 hR1_th q hpr]; apply hηt_sub
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (q.1.1, 0),
        ⟨(q.1.1, 0), ⟨mem_closedBall_zero_iff.mpr hpr, rfl⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]; unfold scaleV4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h := norm_euc2ProdToEuc4_sub_le q.1.1 (ρ_th • q.2.1) q.1.1 0
      rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρ0.le] at h
      nlinarith [h, min_le_right (1 : ℝ) (η_th / 2), mem_closedBall_zero_iff.mp q.2.2, hηt_pos]
    · let sv : ℝ := thinNormalScale ρ_th R_th ‖(q.1 : Euc2)‖
      have hs0 : 0 ≤ sv := hρ0.le.trans (thinNormalScale_bounds hρ1 _).1
      have hs1 : sv ≤ 1 := (thinNormalScale_bounds hρ1 _).2
      have hsv_le : ‖sv • q.2.1‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg hs0]; nlinarith [mem_closedBall_zero_iff.mp q.2.2]
      let q' : StandardHandle := (q.1, ⟨sv • q.2.1, mem_closedBall_zero_iff.mpr hsv_le⟩)
      change C₁.disc.framing q' ∈ V; rw [← C₁.disc.extMap_eq q']
      change F₀.disc.disc.extMap (G (handleToEuc4 q')) ∉ T6.baseCarrier
      rw [show G (handleToEuc4 q') = euc2ProdToEuc4 (q.1.1, φ (sv • q.2.1)) by
        simp [G, handleToEuc4, q', euc4ToEuc2Prod_euc2ProdToEuc4]]
      exact hCol_clear q.1.1 (φ (sv • q.2.1)) ((le_max_right _ _).trans (le_of_not_ge hpr))
        (mem_ball_zero_iff.mp hq) (hφ_le_δ _ hsv_le)
  have hC2_core (u : Euc2) (_ : u ∈ ClosedD2) : discCoreMap4D C₂.disc u = discCoreMap4D F₀.disc.disc u := by
    change C₁.disc.extMap (thinNormalMap4D ρ_th R_th (euc2ProdToEuc4 (u, 0))) = _
    rw [thinNormalMap4D_core]; exact hC1_core u
  obtain ⟨hdp2, htr2, hnt2, hsi2⟩ :=
    l4Disk_preserve_dp_invariants_of_eqCore P.orient F₀.disc C₂ hC2_core F₀.dp_open F₀.transverse F₀.no_triple
  have hC2_germ : C₁.disc.extMap ∘ complexTwoToEuc4CLE_A8 =ᶠ[𝓝ˢ attachingCircle]
      C₂.disc.extMap ∘ complexTwoToEuc4CLE_A8 := by
    let U_r : Set complexTwoSpace := {z | (1 + R_th) / 2 < ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 z)).1‖}
    have hAtt_r : attachingCircle ⊆ U_r := by
      rintro ⟨z1, z2⟩ hz; rw [attachingCircle_iff] at hz
      change (1 + R_th) / 2 < ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 (z1, z2))).1‖
      rw [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8_norm, hz.1]
      linarith
    exact Filter.eventuallyEq_of_mem
      ((isOpen_lt continuous_const (continuous_norm.comp (euc4FstCLM.continuous.comp complexTwoToEuc4CLE_A8.continuous))).mem_nhdsSet.mpr hAtt_r)
      fun z hz => by
        change C₁.disc.extMap (complexTwoToEuc4CLE_A8 z) =
          C₁.disc.extMap (thinNormalMap4D ρ_th R_th (complexTwoToEuc4CLE_A8 z))
        rw [thinNormalMap4D_eq_id_of_ge hR1_th (le_of_lt hz)]
  have hC2_sub_Ω : range C₂.disc.framing ⊆ Ω_star :=
    (C₁.thinNormal_range_subset hρ0 hρ1 hR0 hR1_th).trans
      ((by rintro _ ⟨q, rfl⟩; exact hE1_sub ⟨handleToEuc4 q, ⟨q, mem_univ _, rfl⟩, rfl⟩ :
        range C₁.disc.framing ⊆ _).trans hFr0)
  have _ := ht_bdy
  refine ⟨{
    b := b₁, disc := C₂, dp_open := hdp2, transverse := htr2, no_triple := hnt2
    balanced := hsi2.trans F₀.balanced
    collar := (F₀.collar.trans hC1_germ).trans hC2_germ
    D_diffeo := F₀.D_diffeo, D_germ := F₀.D_germ, model_open := F₀.model_open, model_disk := F₀.model_disk },
    hC2_sub_Ω, fun u => by
      rw [← discCoreMap4D_eq_core C₂.disc u, hC2_core u.1 u.2, hCore0 u.1 u.2, discCoreMap4D_eq_core C.disc u],
    disjoint_left.mpr fun _ hx => hC2_open_V hx⟩

end GraftedTwistedFinalize

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_exists_normalContraction
#print axioms Poincare4DModern.Core.p1bStep3_restore_collar_germ
#print axioms Poincare4DModern.Core.p1bStep3_thinNormal_into_open_of_core_and_bdy
#print axioms Poincare4DModern.Core.p1bStep3_grafted_twisted_collar_disj_base
#print axioms Poincare4DModern.Core.p1bStep3_finalize_twisted_outletDisk
