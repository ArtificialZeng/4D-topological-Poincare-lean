import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_02_Prop181Interface4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_02C1_CollarAndFinalize4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ThinBodyModel4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Fill & Twist 03C1:
# Height-2 Grope Guard Set & Exact-Collar Normal Thinning Off Closed Sets
(`OAI_SwarmP1BDirect_Step3_FillTwist_03C1_GropeThinToSkel4D`)

Provides zero-surgery exact-collar normal thinning of `P1BStep3OutletHeight2Grope` used in
BKKPR Prop. 18.1 Step 2 (`P1BStep3Prop181_Step2_MinusFillsG7`):
1. **`p1bStep3_immersion_local_inj`** & **`p1bStep3_immersion_injOn_thickening`**: local and
   compact-thickening injectivity of any regular smooth 4D immersion `Euc4 → M`.
2. **`p1bStep3_gropeLeafCollarRadius`**: finds an embedded boundary collar `r_L ∈ (1/2, 1)` and
   margin `δ_L > 0` for any `SmoothCap4D b` such that `extMap` is globally regular & injective on
   `{r_L - 2 * δ_L ≤ ‖u‖ ≤ 1 + 2 * δ_L, ‖v‖ ≤ 1 + 2 * δ_L}` and disjoint from
   `core '' {‖u‖ < r_L - δ_L}` on `{r_L - δ_L ≤ ‖u‖ ≤ 1 + δ_L, ‖v‖ ≤ 1 + δ_L}`.
3. **`p1bStep3_height2Grope_guardSet`**: compact 6-piece subset `Z_G(G, r_L) ⊆ G.grope.carrier`
   whose intersection with `range G.b.map` is **exactly** `Φ '' g.support`.
4. **`p1bStep3_smoothCap_thinInterior_avoid_closed`**: radially thins a leaf cap on `{‖u‖ ≤ r_L}`
   via `baseNormalScale4D`, preserving `b`, `core`, and `discCoreMap4D` **identically** while
   clearing any closed `A_cl` disjoint from `range core ∪ framing '' {r_L ≤ ‖u‖}`.
5. **`p1bStep3_surfaceStage_contractOuterBdyNormal`**: precomposes `S.baseMap` on `{1/2 ≤ ‖u‖ ≤ 1}`
   with a coordinatewise strictly increasing smooth normal contraction equal to `id` on
   `{‖u‖ ≤ 1/2} ∪ {‖v‖ < ρ / 8}` and mapping `ClosedD2` into `closedBall 0 ρ` on `{3/4 ≤ ‖u‖}`,
   preserving `torusMap`, `basisA`, `basisB`, `coreSurface`, and exact `𝓝ˢ attachingCircle` germ.
6. **`p1bStep3_outletHeight2Grope_thin_avoid_closed`**: given ANY `G : P1BStep3OutletHeight2Grope`
   and ANY closed `A_cl` disjoint from `p1bStep3_height2Grope_guardSet G r_L`, returns
   `G' : P1BStep3OutletHeight2Grope` with `G'.grope.carrier ⊆ G.grope.carrier`,
   `G'.grope.carrier \ range G'.b.map ⊆ G.grope.carrier \ range G.b.map`, and
   `Disjoint G'.grope.carrier A_cl`!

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
open private isOpen_image_of_immersion_tb isCompact_modelPuncturedTorus4D_tb
  isOpen_modelPuncturedTorus4DInt_tb from Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ThinBodyModel4D

section GropeGuardAndThin

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — Smooth Coordinatewise Outer-Collar Normal Contraction -/

private lemma ft03c1_euc2_norm_sq (v : Euc2) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma ft03c1_euc2_coord_le (v : Euc2) (i : Fin 2) : |v i| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i

private lemma ft03c1_euc4_norm_sq (z : Euc4) :
    ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, ft03c1_euc2_norm_sq, ft03c1_euc2_norm_sq, Fin.sum_univ_four]
  simp [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs]; ring

private lemma ft03c1_continuous_clm_det :
    Continuous (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have heq : (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) =
      fun L => (LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap).det := by
    funext L; exact (LinearMap.det_toMatrix b.toBasis L.toLinearMap).symm
  rw [heq]
  refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
  have hcoord : (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.toMatrix b.toBasis b.toBasis L.toLinearMap i j) =
      fun L => (L (b j)) i := by
    funext L; simp [LinearMap.toMatrix_apply, b]
  rw [hcoord]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (ContinuousLinearMap.apply ℝ Euc4 (b j)).continuous

private lemma ft03c1_exists_blendedNormalContraction {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ (G : Euc4 → Euc4) (φ : Euc2 → Euc2) (a : ℝ),
      0 < a ∧
      ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ φ ∧
      Injective G ∧ Injective φ ∧
      (∀ z : Euc4, Function.Bijective (fderiv ℝ G z)) ∧
      (∀ z : Euc4, (euc4ToEuc2Prod (G z)).1 = (euc4ToEuc2Prod z).1) ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 2 → G z = z) ∧
      (∀ z : Euc4, 3 / 4 ≤ ‖(euc4ToEuc2Prod z).1‖ →
        G z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, φ (euc4ToEuc2Prod z).2)) ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).2‖ < a → G z = z) ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod (G z)).2‖ ≤ ‖(euc4ToEuc2Prod z).2‖) ∧
      (∀ v : Euc2, ‖v‖ ≤ 1 → ‖φ v‖ ≤ ρ) ∧
      (∀ v : Euc2, ‖φ v‖ ≤ ‖v‖) ∧
      φ 0 = 0 := by
  let a : ℝ := ρ / 8
  let b : ℝ := ρ / 4
  let lam : ℝ := ρ / 4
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
  have hψ_le_half {x : ℝ} (hx : |x| ≤ 1) : |ψ x| ≤ ρ / 2 := by
    suffices hpos : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → ψ y ≤ ρ / 2 by
      rcases le_total 0 x with h0 | h0
      · rw [abs_of_nonneg (hψ_nn h0).1]; exact hpos x h0 (abs_of_nonneg h0 ▸ hx)
      · rw [show x = -(-x) by ring, hψ_odd, abs_neg, abs_of_nonneg (hψ_nn (by linarith : 0 ≤ -x)).1]
        exact hpos (-x) (by linarith) (by linarith [neg_le_abs x])
    intro y hy0 hy1
    by_cases hyb : y ≤ b
    · linarith [(hψ_nn hy0).2, show b = ρ / 4 from rfl]
    · push Not at hyb
      have hsp := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hη_cont.intervalIntegrable 0 b) (hη_cont.intervalIntegrable b y)).symm
      have h1 : ∫ t in (0 : ℝ)..b, η t ≤ b := (hψ_nn (ha0.trans hab).le).2
      have h2 : ∫ t in b..y, η t ≤ lam * (y - b) := by
        have hcon : EqOn η (fun _ => lam) (uIcc b y) := fun t ht => by
          rw [uIcc_of_le hyb.le] at ht
          exact hη_lam (by rw [abs_of_nonneg ((ha0.trans hab).le.trans ht.1)]; exact ht.1)
        rw [intervalIntegral.integral_congr hcon]; simp [mul_comm]
      change ∫ t in (0 : ℝ)..y, η t ≤ ρ / 2; rw [hsp]; dsimp [b, lam] at h1 h2 ⊢; nlinarith
  have hblend_inj (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
      Injective (fun x : ℝ => (1 - s) * x + s * ψ x) := by
    refine (strictMono_of_deriv_pos fun x => ?_).injective
    have h1 := (hasDerivAt_id x).const_mul (1 - s)
    have h2 := (hψ_deriv x).const_mul s
    have hder : deriv (fun t : ℝ => (1 - s) * t + s * ψ t) x = (1 - s) * 1 + s * η x :=
      (HasDerivAt.add h1 h2).deriv
    rw [hder]; nlinarith [(hη_bnd x).1, hlam0]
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
    · exact hblend_inj 1 zero_le_one le_rfl (by simpa [φ, mkEuc2] using congrArg (fun z : Euc2 => z 0) huv)
    · exact hblend_inj 1 zero_le_one le_rfl (by simpa [φ, mkEuc2] using congrArg (fun z : Euc2 => z 1) huv)
  have hφ_le_norm (v : Euc2) : ‖φ v‖ ≤ ‖v‖ := by
    have hsq : ‖φ v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [ft03c1_euc2_norm_sq, ft03c1_euc2_norm_sq]
      simp only [φ, mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 : ψ (v 0) ^ 2 ≤ v 0 ^ 2 := by
        rw [← sq_abs (ψ _), ← sq_abs (v 0)]; exact pow_le_pow_left₀ (abs_nonneg _) (hψ_le_abs _) 2
      have h1 : ψ (v 1) ^ 2 ≤ v 1 ^ 2 := by
        rw [← sq_abs (ψ _), ← sq_abs (v 1)]; exact pow_le_pow_left₀ (abs_nonneg _) (hψ_le_abs _) 2
      linarith
    nlinarith [norm_nonneg (φ v), norm_nonneg v]
  have hφ_le_ρ (v : Euc2) (hv : ‖v‖ ≤ 1) : ‖φ v‖ ≤ ρ := by
    have hsq : ‖φ v‖ ^ 2 ≤ ρ ^ 2 := by
      rw [ft03c1_euc2_norm_sq]
      simp only [φ, mkEuc2, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h0 : |ψ (v 0)| ≤ ρ / 2 := hψ_le_half ((ft03c1_euc2_coord_le v 0).trans hv)
      have h1 : |ψ (v 1)| ≤ ρ / 2 := hψ_le_half ((ft03c1_euc2_coord_le v 1).trans hv)
      have h0sq : ψ (v 0) ^ 2 ≤ (ρ / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
      have h1sq : ψ (v 1) ^ 2 ≤ (ρ / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      nlinarith [hρ0]
    nlinarith [norm_nonneg (φ v), hρ0]
  have hφ_id {v : Euc2} (hv : ‖v‖ < a) : φ v = v := by
    apply PiLp.ext; intro i; fin_cases i
    · simp [φ, mkEuc2, hψ_id ((ft03c1_euc2_coord_le v 0).trans hv.le)]
    · simp [φ, mkEuc2, hψ_id ((ft03c1_euc2_coord_le v 1).trans hv.le)]
  have hφ0 : φ 0 = 0 := hφ_id (by simpa using ha0)
  let sw : Euc2 → ℝ := fun u =>
    Real.smoothTransition (((u 0) ^ 2 + (u 1) ^ 2 - (1 / 2 : ℝ) ^ 2) / ((3 / 4 : ℝ) ^ 2 - (1 / 2 : ℝ) ^ 2))
  have hsw_cd : ContDiff ℝ ∞ sw :=
    Real.smoothTransition.contDiff.comp ((((p0.contDiff.pow 2).add (p1.contDiff.pow 2)).sub contDiff_const).div_const _)
  have hsw_bnd (u : Euc2) : 0 ≤ sw u ∧ sw u ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hsw_zero {u : Euc2} (hu : ‖u‖ ≤ 1 / 2) : sw u = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by rw [← ft03c1_euc2_norm_sq u]; nlinarith [norm_nonneg u]) (by norm_num))
  have hsw_one {u : Euc2} (hu : 3 / 4 ≤ ‖u‖) : sw u = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div (by norm_num)).mpr
      (by rw [← ft03c1_euc2_norm_sq u]; nlinarith [norm_nonneg u]))
  let B : Euc4 → Euc2 := fun z =>
    let u := (euc4ToEuc2Prod z).1; let v := (euc4ToEuc2Prod z).2
    (1 - sw u) • v + sw u • φ v
  let G : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, B z)
  have hB_cd : ContDiff ℝ ∞ B :=
    ((contDiff_const.sub (hsw_cd.comp euc4FstCLM.contDiff)).smul euc4SndCLM.contDiff).add
      ((hsw_cd.comp euc4FstCLM.contDiff).smul (hφ_cd.comp euc4SndCLM.contDiff))
  have hG_cd : ContDiff ℝ ∞ G := euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk hB_cd)
  have hG_fst (z : Euc4) : (euc4ToEuc2Prod (G z)).1 = (euc4ToEuc2Prod z).1 := by
    simp [G, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hG_snd (z : Euc4) : (euc4ToEuc2Prod (G z)).2 = B z := by
    simp [G, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hG_inj : Injective G := fun z₁ z₂ hEq => by
    have hf : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by
      have := congrArg (fun w => (euc4ToEuc2Prod w).1) hEq; rwa [hG_fst, hG_fst] at this
    have hs : B z₁ = B z₂ := by
      have := congrArg (fun w => (euc4ToEuc2Prod w).2) hEq; rwa [hG_snd, hG_snd] at this
    have hv : (euc4ToEuc2Prod z₁).2 = (euc4ToEuc2Prod z₂).2 := by
      let s := sw (euc4ToEuc2Prod z₁).1
      have hsb := hsw_bnd (euc4ToEuc2Prod z₁).1
      apply PiLp.ext; intro i; fin_cases i
      · exact hblend_inj s hsb.1 hsb.2 (by
          have := congrArg (fun w : Euc2 => w 0) hs
          simpa [B, φ, mkEuc2, hf, s] using this)
      · exact hblend_inj s hsb.1 hsb.2 (by
          have := congrArg (fun w : Euc2 => w 1) hs
          simpa [B, φ, mkEuc2, hf, s] using this)
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂, Prod.ext hf hv]
  have hG_bij (z : Euc4) : Function.Bijective (fderiv ℝ G z) := by
    have hinj : Injective (fderiv ℝ G z) := by
      intro w₁ w₂ hEq
      have hfst_eq : (euc4FstCLM ∘ G) = euc4FstCLM := funext fun x => hG_fst x
      have hfst_d : HasFDerivAt (euc4FstCLM ∘ G) euc4FstCLM z := by
        rw [hfst_eq]; exact euc4FstCLM.hasFDerivAt
      have hcomp_f := euc4FstCLM.hasFDerivAt.comp z (hG_cd.differentiable (by simp) z).hasFDerivAt
      have heq_f : euc4FstCLM.comp (fderiv ℝ G z) = euc4FstCLM := hcomp_f.unique hfst_d
      have hw1 : euc4FstCLM w₁ = euc4FstCLM w₂ := by
        have := congrArg euc4FstCLM hEq
        simpa [ContinuousLinearMap.comp_apply] using
          (congrArg (fun L : Euc4 →L[ℝ] Euc2 => L w₁) heq_f).symm.trans
            (this.trans (congrArg (fun L : Euc4 →L[ℝ] Euc2 => L w₂) heq_f))
      let dw : Euc4 := w₁ - w₂
      have hdw0 : fderiv ℝ G z dw = 0 := by simp [dw, map_sub, hEq]
      have hdw_fst : (euc4ToEuc2Prod dw).1 = 0 := by
        change euc4FstCLM (w₁ - w₂) = 0; rw [map_sub, hw1, sub_self]
      let u0 := (euc4ToEuc2Prod z).1
      let v0 := (euc4ToEuc2Prod z).2
      let dv := (euc4ToEuc2Prod dw).2
      let γ : ℝ → Euc4 := fun t => z + t • dw
      have hγ_fst (t : ℝ) : (euc4ToEuc2Prod (γ t)).1 = u0 := by
        change euc4FstCLM (z + t • dw) = euc4FstCLM z
        rw [map_add, map_smul, show euc4FstCLM dw = 0 from hdw_fst, smul_zero, add_zero]
      have hγ_snd (t : ℝ) : (euc4ToEuc2Prod (γ t)).2 = v0 + t • dv := by
        change euc4SndCLM (z + t • dw) = euc4SndCLM z + t • euc4SndCLM dw
        rw [map_add, map_smul]
      have hγ_d : HasDerivAt γ dw 0 := by
        simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const dw).const_add z
      have hγ0 : γ 0 = z := by simp [γ]
      have hB_d0 : HasDerivAt (fun t => B (γ t)) 0 0 := by
        have hcomp : HasFDerivAt (euc4SndCLM ∘ G) (euc4SndCLM.comp (fderiv ℝ G (γ 0))) (γ 0) :=
          euc4SndCLM.hasFDerivAt.comp (γ 0) (hG_cd.differentiable (by simp) (γ 0)).hasFDerivAt
        have h1 := hcomp.comp_hasDerivAt 0 hγ_d
        rw [hγ0] at h1
        have h1' : HasDerivAt (fun t => B (γ t)) (euc4SndCLM (fderiv ℝ G z dw)) 0 := by
          simpa [Function.comp_def, euc4SndCLM, hG_snd] using h1
        rw [hdw0, map_zero] at h1'
        exact h1'
      have hdv_zero : dv = 0 := by
        let s := sw u0
        have hsb := hsw_bnd u0
        apply PiLp.ext; intro i; fin_cases i
        · have hco : HasDerivAt (fun t => p0 (B (γ t))) 0 0 := by
            simpa [Function.comp_def] using p0.hasFDerivAt.comp_hasDerivAt 0 hB_d0
          have hlin : HasDerivAt (fun t : ℝ => v0 0 + t * dv 0) (dv 0) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dv 0)).const_add (v0 0)
          have h2 : HasDerivAt (fun t : ℝ => ψ (v0 0 + t * dv 0)) (η (v0 0) * dv 0) 0 := by
            have hc := (hψ_deriv (v0 0 + 0 * dv 0)).comp 0 hlin
            simpa [Function.comp_def] using hc
          have hfun_eq : (fun t => p0 (B (γ t))) =
              fun t => (1 - s) * (v0 0 + t * dv 0) + s * ψ (v0 0 + t * dv 0) := by
            funext t; simp [B, p0, φ, mkEuc2, hγ_fst t, hγ_snd t, s]; ring
          have hd0 : deriv (fun t => (1 - s) * (v0 0 + t * dv 0) + s * ψ (v0 0 + t * dv 0)) 0 = 0 := by
            rw [← hfun_eq]; exact hco.deriv
          have hd1 : deriv (fun t => (1 - s) * (v0 0 + t * dv 0) + s * ψ (v0 0 + t * dv 0)) 0 =
              (1 - s) * dv 0 + s * (η (v0 0) * dv 0) :=
            ((hlin.const_mul (1 - s)).add (h2.const_mul s)).deriv
          have hmul0 : ((1 - s) + s * η (v0 0)) * dv 0 = 0 := by linarith
          have hpos : 0 < (1 - s) + s * η (v0 0) := by nlinarith [(hη_bnd (v0 0)).1, hlam0]
          exact (mul_eq_zero.mp hmul0).resolve_left hpos.ne'
        · have hco : HasDerivAt (fun t => p1 (B (γ t))) 0 0 := by
            simpa [Function.comp_def] using p1.hasFDerivAt.comp_hasDerivAt 0 hB_d0
          have hlin : HasDerivAt (fun t : ℝ => v0 1 + t * dv 1) (dv 1) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dv 1)).const_add (v0 1)
          have h2 : HasDerivAt (fun t : ℝ => ψ (v0 1 + t * dv 1)) (η (v0 1) * dv 1) 0 := by
            have hc := (hψ_deriv (v0 1 + 0 * dv 1)).comp 0 hlin
            simpa [Function.comp_def] using hc
          have hfun_eq : (fun t => p1 (B (γ t))) =
              fun t => (1 - s) * (v0 1 + t * dv 1) + s * ψ (v0 1 + t * dv 1) := by
            funext t; simp [B, p1, φ, mkEuc2, hγ_fst t, hγ_snd t, s]; ring
          have hd0 : deriv (fun t => (1 - s) * (v0 1 + t * dv 1) + s * ψ (v0 1 + t * dv 1)) 0 = 0 := by
            rw [← hfun_eq]; exact hco.deriv
          have hd1 : deriv (fun t => (1 - s) * (v0 1 + t * dv 1) + s * ψ (v0 1 + t * dv 1)) 0 =
              (1 - s) * dv 1 + s * (η (v0 1) * dv 1) :=
            ((hlin.const_mul (1 - s)).add (h2.const_mul s)).deriv
          have hmul0 : ((1 - s) + s * η (v0 1)) * dv 1 = 0 := by linarith
          have hpos : 0 < (1 - s) + s * η (v0 1) := by nlinarith [(hη_bnd (v0 1)).1, hlam0]
          exact (mul_eq_zero.mp hmul0).resolve_left hpos.ne'
      have hdw_eq0 : dw = 0 := by
        have hpair : euc4ToEuc2Prod dw = (0, 0) := Prod.ext hdw_fst hdv_zero
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod dw, hpair]
        exact map_zero euc2ProdToEuc4CLM
      exact sub_eq_zero.mp hdw_eq0
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  refine ⟨G, φ, a, ha0, hG_cd, hφ_cd, hG_inj, hφ_inj, hG_bij, hG_fst, ?_, ?_, ?_, ?_, hφ_le_ρ, hφ_le_norm, hφ0⟩
  · intro z hz; simp [G, B, hsw_zero hz, euc2ProdToEuc4_euc4ToEuc2Prod]
  · intro z hz; simp [G, B, hsw_one hz]
  · intro z hz
    have heq : B z = (euc4ToEuc2Prod z).2 := by
      simp only [B, hφ_id hz]; rw [← add_smul]; simp
    simp [G, heq, euc2ProdToEuc4_euc4ToEuc2Prod]
  · intro z; rw [hG_snd]; dsimp only [B]
    have hsb := hsw_bnd (euc4ToEuc2Prod z).1
    calc ‖(1 - sw (euc4ToEuc2Prod z).1) • (euc4ToEuc2Prod z).2 +
            sw (euc4ToEuc2Prod z).1 • φ (euc4ToEuc2Prod z).2‖
        ≤ ‖(1 - sw (euc4ToEuc2Prod z).1) • (euc4ToEuc2Prod z).2‖ +
            ‖sw (euc4ToEuc2Prod z).1 • φ (euc4ToEuc2Prod z).2‖ := norm_add_le _ _
      _ = (1 - sw (euc4ToEuc2Prod z).1) * ‖(euc4ToEuc2Prod z).2‖ +
            sw (euc4ToEuc2Prod z).1 * ‖φ (euc4ToEuc2Prod z).2‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hsb.2]), Real.norm_of_nonneg hsb.1]
      _ ≤ (1 - sw (euc4ToEuc2Prod z).1) * ‖(euc4ToEuc2Prod z).2‖ +
            sw (euc4ToEuc2Prod z).1 * ‖(euc4ToEuc2Prod z).2‖ := by
            nlinarith [hφ_le_norm (euc4ToEuc2Prod z).2, hsb.1]
      _ = ‖(euc4ToEuc2Prod z).2‖ := by ring

/-! ## Section 2 — Immersion Regularity Openness, Thickening Injectivity & Leaf Collar Radius -/

/-- Openness of regularity (`Bijective (fderiv (chartAt ∘ F))`) for a smooth map `F : Euc4 → M`. -/
lemma p1bStep3_immersion_bijective_isOpen {F : Euc4 → M} {U : Set Euc4}
    (hUo : IsOpen U) (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U) :
    IsOpen {x ∈ U | Function.Bijective (fderiv ℝ (chartAt Euc4 (F x) ∘ F) x)} := by
  rw [isOpen_iff_mem_nhds]
  rintro x₀ ⟨hx₀, hbij⟩
  let e := chartAt Euc4 (F x₀)
  have hce : ContDiffAt ℝ ∞ (e ∘ F) x₀ :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp x₀
        (hF_cd.contMDiffAt (hUo.mem_nhds hx₀))
  have hdet_ne : LinearMap.det (fderiv ℝ (e ∘ F) x₀).toLinearMap ≠ 0 := by
    intro h0
    let eL : Euc4 ≃ₗ[ℝ] Euc4 := LinearEquiv.ofBijective (fderiv ℝ (e ∘ F) x₀).toLinearMap hbij
    have hprod := LinearMap.det_comp eL.symm.toLinearMap eL.toLinearMap
    rw [eL.symm_comp, LinearMap.det_id, show LinearMap.det eL.toLinearMap = 0 from h0, mul_zero] at hprod
    exact zero_ne_one hprod.symm
  have hcont_fd : ContinuousAt (fun x => fderiv ℝ (e ∘ F) x) x₀ :=
    hce.continuousAt_fderiv (by simp)
  have hdet_ev : ∀ᶠ x in 𝓝 x₀, LinearMap.det (fderiv ℝ (e ∘ F) x).toLinearMap ≠ 0 :=
    (ft03c1_continuous_clm_det.continuousAt.comp hcont_fd).preimage_mem_nhds (isOpen_ne.mem_nhds hdet_ne)
  have hsrc_ev : ∀ᶠ x in 𝓝 x₀, F x ∈ e.source :=
    (hF_cd.continuousOn.continuousAt (hUo.mem_nhds hx₀)).preimage_mem_nhds
      (e.open_source.mem_nhds (mem_chart_source Euc4 _))
  filter_upwards [hUo.mem_nhds hx₀, hsrc_ev, hdet_ev] with x hxU hxsrc hxdet
  refine ⟨hxU, ?_⟩
  have hbij_e : Function.Bijective (fderiv ℝ (e ∘ F) x) := by
    have hinj : Injective (fderiv ℝ (e ∘ F) x) := by
      let b4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      let A := LinearMap.toMatrix b4 b4 (fderiv ℝ (e ∘ F) x).toLinearMap
      have hdetA : IsUnit A.det := isUnit_iff_ne_zero.mpr (by
        rw [LinearMap.det_toMatrix b4]; exact hxdet)
      intro a b hab
      have hmv : A.mulVec (b4.repr a) = A.mulVec (b4.repr b) := by
        rw [LinearMap.toMatrix_mulVec_repr, LinearMap.toMatrix_mulVec_repr]
        exact congrArg (fun v : Euc4 => (b4.repr v : Fin 4 → ℝ)) hab
      have hmul := congrArg A⁻¹.mulVec hmv
      simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hdetA, Matrix.one_mulVec] at hmul
      exact b4.repr.injective (DFunLike.ext' hmul)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let e' := chartAt Euc4 (F x)
  have hxsrc' : F x ∈ e'.source := mem_chart_source Euc4 (F x)
  have htrans_fwd : ContDiffAt ℝ ∞ (e' ∘ e.symm) (e (F x)) :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e'.open_source.mem_nhds (by rwa [e.left_inv hxsrc]))).comp (e (F x))
        ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_target.mem_nhds (e.map_source hxsrc)))
  have htrans_bwd : ContDiffAt ℝ ∞ (e ∘ e'.symm) (e' (F x)) :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds (by rwa [e'.left_inv hxsrc']))).comp (e' (F x))
        ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e'.open_target.mem_nhds (e'.map_source hxsrc')))
  have hcomp_id : ((e ∘ e'.symm) ∘ (e' ∘ e.symm)) =ᶠ[𝓝 (e (F x))] id := by
    have h1 : ∀ᶠ y in 𝓝 (e (F x)), y ∈ e.target ∧ e.symm y ∈ e'.source :=
      Filter.inter_mem (e.open_target.mem_nhds (e.map_source hxsrc))
        ((e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (e.map_source hxsrc))).preimage_mem_nhds
          (e'.open_source.mem_nhds (by rwa [e.left_inv hxsrc])))
    filter_upwards [h1] with y hy
    simp only [Function.comp_def, id_eq, e'.left_inv hy.2, e.right_inv hy.1]
  have htrans_bij : Function.Bijective (fderiv ℝ (e' ∘ e.symm) (e (F x))) := by
    have hch : fderiv ℝ ((e ∘ e'.symm) ∘ (e' ∘ e.symm)) (e (F x)) =
        (fderiv ℝ (e ∘ e'.symm) ((e' ∘ e.symm) (e (F x)))).comp (fderiv ℝ (e' ∘ e.symm) (e (F x))) :=
      fderiv_comp (e (F x))
        (by simpa [Function.comp_def, e.left_inv hxsrc] using htrans_bwd.differentiableAt (by simp))
        (htrans_fwd.differentiableAt (by simp))
    rw [hcomp_id.fderiv_eq, fderiv_id] at hch
    have hinj : Injective (fderiv ℝ (e' ∘ e.symm) (e (F x))) := fun a b hab => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hch
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hch
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [ha, hab, ← hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hev_F : (e' ∘ F) =ᶠ[𝓝 x] ((e' ∘ e.symm) ∘ (e ∘ F)) := by
    filter_upwards [(hF_cd.continuousOn.continuousAt (hUo.mem_nhds hxU)).preimage_mem_nhds
      (e.open_source.mem_nhds hxsrc)] with y hy
    simp only [Function.comp_def, e.left_inv hy]
  have hFe_diff : DifferentiableAt ℝ (e ∘ F) x :=
    (contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds hxsrc)).comp x
        (hF_cd.contMDiffAt (hUo.mem_nhds hxU))).differentiableAt (by simp)
  rw [hev_F.fderiv_eq, fderiv_comp x (htrans_fwd.differentiableAt (by simp)) hFe_diff]
  exact htrans_bij.comp hbij_e

/-- Local injectivity of a smooth regular 4D immersion at a point `x₀`. -/
lemma p1bStep3_immersion_local_inj {F : Euc4 → M} {U : Set Euc4}
    (hUo : IsOpen U) (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U)
    {x₀ : Euc4} (hx₀ : x₀ ∈ U)
    (hbij : Function.Bijective (fderiv ℝ (chartAt Euc4 (F x₀) ∘ F) x₀)) :
    ∃ δ > 0, Metric.ball x₀ δ ⊆ U ∧ InjOn F (Metric.ball x₀ δ) := by
  let e := chartAt Euc4 (F x₀)
  have hce : ContDiffAt ℝ ∞ (e ∘ F) x₀ :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp x₀
        (hF_cd.contMDiffAt (hUo.mem_nhds hx₀))
  let L : Euc4 ≃L[ℝ] Euc4 :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ F) x₀)
      (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)
  have hst : HasStrictFDerivAt (e ∘ F) (L : Euc4 →L[ℝ] Euc4) x₀ :=
    hce.hasStrictFDerivAt_fderiv (by simp)
  let ph := hst.toOpenPartialHomeomorph (e ∘ F)
  have hmem : x₀ ∈ U ∩ ph.source := ⟨hx₀, hst.mem_toOpenPartialHomeomorph_source⟩
  obtain ⟨δ, hδ0, hδ_sub⟩ := Metric.isOpen_iff.mp (hUo.inter ph.open_source) x₀ hmem
  refine ⟨δ, hδ0, fun x hx => (hδ_sub hx).1, fun x hx y hy hEq => ?_⟩
  exact ph.injOn (hδ_sub hx).2 (hδ_sub hy).2 (congrArg e hEq)

/-- Compact-set thickening injectivity: any `C^∞` regular immersion injective on compact
`K₀ ⊆ U` is injective on `thickening δ K₀ ⊆ U` for some `δ > 0`. -/
lemma p1bStep3_immersion_injOn_thickening {F : Euc4 → M} {U K₀ : Set Euc4}
    (hUo : IsOpen U) (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U)
    (hbij : ∀ x ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F x) ∘ F) x))
    (hK₀_cpt : IsCompact K₀) (hK₀_sub : K₀ ⊆ U) (hInj : InjOn F K₀) :
    ∃ δ > 0, Metric.thickening δ K₀ ⊆ U ∧ InjOn F (Metric.thickening δ K₀) := by
  obtain ⟨δ₀, hδ₀0, hδ₀_sub⟩ := hK₀_cpt.exists_thickening_subset_open hUo hK₀_sub
  by_contra hnone
  push Not at hnone
  have hstep : ∀ n : ℕ, ∃ x y : Euc4,
      x ∈ Metric.thickening (min (δ₀ / 2) (1 / ((n : ℝ) + 1))) K₀ ∧
      y ∈ Metric.thickening (min (δ₀ / 2) (1 / ((n : ℝ) + 1))) K₀ ∧
      F x = F y ∧ x ≠ y := fun n => by
    have hr : 0 < min (δ₀ / 2) (1 / ((n : ℝ) + 1)) := lt_min (half_pos hδ₀0) (by positivity)
    have hsub : Metric.thickening (min (δ₀ / 2) (1 / ((n : ℝ) + 1))) K₀ ⊆ U :=
      (Metric.thickening_mono ((min_le_left _ _).trans (half_le_self hδ₀0.le)) K₀).trans hδ₀_sub
    have hni := hnone _ hr hsub
    unfold InjOn at hni; push Not at hni
    rcases hni with ⟨x, hx, y, hy, hF, hne⟩; exact ⟨x, y, hx, hy, hF, hne⟩
  choose x y hx hy hFxy hxy_ne using hstep
  have hxK : ∀ n, ∃ a ∈ K₀, dist (x n) a < min (δ₀ / 2) (1 / ((n : ℝ) + 1)) :=
    fun n => Metric.mem_thickening_iff.mp (hx n)
  have hyK : ∀ n, ∃ b ∈ K₀, dist (y n) b < min (δ₀ / 2) (1 / ((n : ℝ) + 1)) :=
    fun n => Metric.mem_thickening_iff.mp (hy n)
  choose a haK hxa using hxK
  choose b hbK hyb using hyK
  obtain ⟨a₀, ha₀, φ, hφ_mono, hφ_lim⟩ := hK₀_cpt.tendsto_subseq haK
  obtain ⟨b₀, hb₀, ψ, hψ_mono, hψ_lim⟩ := hK₀_cpt.tendsto_subseq (fun k => hbK (φ k))
  let θ := φ ∘ ψ
  have hθ_mono : StrictMono θ := hφ_mono.comp hψ_mono
  have ha_lim : Tendsto (fun k => a (θ k)) atTop (𝓝 a₀) := hφ_lim.comp hψ_mono.tendsto_atTop
  have hinv_lim : Tendsto (fun k : ℕ => (1 : ℝ) / ((θ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hθ_mono.tendsto_atTop
  have hx_lim : Tendsto (fun k => x (θ k)) atTop (𝓝 a₀) := by
    rw [Metric.tendsto_nhds] at ha_lim hinv_lim ⊢
    intro r hr
    filter_upwards [ha_lim (r / 2) (half_pos hr), hinv_lim (r / 2) (half_pos hr)] with k hk1 hk2
    have hd : dist (x (θ k)) (a (θ k)) < 1 / ((θ k : ℝ) + 1) :=
      lt_of_lt_of_le (hxa (θ k)) (min_le_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk2
    linarith [dist_triangle (x (θ k)) (a (θ k)) a₀]
  have hy_lim : Tendsto (fun k => y (θ k)) atTop (𝓝 b₀) := by
    rw [Metric.tendsto_nhds] at hψ_lim hinv_lim ⊢
    intro r hr
    filter_upwards [hψ_lim (r / 2) (half_pos hr), hinv_lim (r / 2) (half_pos hr)] with k hk1 hk2
    have hd : dist (y (θ k)) (b (θ k)) < 1 / ((θ k : ℝ) + 1) :=
      lt_of_lt_of_le (hyb (θ k)) (min_le_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hk2
    change dist (b (θ k)) b₀ < r / 2 at hk1
    linarith [dist_triangle (y (θ k)) (b (θ k)) b₀]
  have hFa_lim : Tendsto (fun k => F (x (θ k))) atTop (𝓝 (F a₀)) :=
    (hF_cd.continuousOn.continuousAt (hUo.mem_nhds (hK₀_sub ha₀))).tendsto.comp hx_lim
  have hFb_lim : Tendsto (fun k => F (y (θ k))) atTop (𝓝 (F b₀)) :=
    (hF_cd.continuousOn.continuousAt (hUo.mem_nhds (hK₀_sub hb₀))).tendsto.comp hy_lim
  have hFab : F a₀ = F b₀ :=
    tendsto_nhds_unique hFa_lim (hFb_lim.congr fun k => (hFxy (θ k)).symm)
  have hab_eq : a₀ = b₀ := hInj ha₀ hb₀ hFab
  subst hab_eq
  obtain ⟨δ_loc, hδloc0, _, hloc_inj⟩ :=
    p1bStep3_immersion_local_inj hUo hF_cd (hK₀_sub ha₀) (hbij a₀ (hK₀_sub ha₀))
  have hev : ∀ᶠ k in atTop, x (θ k) ∈ Metric.ball a₀ δ_loc ∧ y (θ k) ∈ Metric.ball a₀ δ_loc :=
    (hx_lim.eventually (Metric.ball_mem_nhds a₀ hδloc0)).and
      (hy_lim.eventually (Metric.ball_mem_nhds a₀ hδloc0))
  obtain ⟨k, hkx, hky⟩ := hev.exists
  exact hxy_ne (θ k) (hloc_inj hkx hky (hFxy (θ k)))

private lemma ft03c1_euc4_sub_norm_sq (a b : Euc4) :
    ‖a - b‖ ^ 2 = ‖(euc4ToEuc2Prod a).1 - (euc4ToEuc2Prod b).1‖ ^ 2 +
      ‖(euc4ToEuc2Prod a).2 - (euc4ToEuc2Prod b).2‖ ^ 2 := by
  rw [ft03c1_euc4_norm_sq]
  have h1 : (euc4ToEuc2Prod (a - b)).1 = (euc4ToEuc2Prod a).1 - (euc4ToEuc2Prod b).1 :=
    euc4FstCLM.map_sub a b
  have h2 : (euc4ToEuc2Prod (a - b)).2 = (euc4ToEuc2Prod a).2 - (euc4ToEuc2Prod b).2 :=
    euc4SndCLM.map_sub a b
  rw [h1, h2]

private lemma ft03c1_collar_mem_thickening_K0 {η : ℝ} (hη0 : 0 < η) (hη_lt : η ≤ 1 / 2) {z : Euc4}
    (hu_lo : 1 - η / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (hu_hi : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + η / 2)
    (hv_hi : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + η / 2) :
    z ∈ Metric.thickening η (handleToEuc4 '' (Subtype.val '' (Set.univ : Set attachingRegion))) := by
  let u := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  have hu_pos : 0 < ‖u‖ := by linarith
  let u₁ : Euc2 := ‖u‖⁻¹ • u
  have hu₁ : ‖u₁‖ = 1 := by
    dsimp [u₁]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
  let v₁ : Euc2 := if ‖v‖ ≤ 1 then v else ‖v‖⁻¹ • v
  have hv₁ : ‖v₁‖ ≤ 1 := by
    dsimp [v₁]; split_ifs with hv
    · exact hv
    · push Not at hv
      have hvp : 0 < ‖v‖ := by linarith
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hvp, inv_mul_cancel₀ hvp.ne']
  let pa : attachingRegion := ⟨(⟨u₁, mem_closedBall_zero_iff.mpr hu₁.le⟩, ⟨v₁, mem_closedBall_zero_iff.mpr hv₁⟩),
    mem_sphere_zero_iff_norm.mpr hu₁⟩
  refine Metric.mem_thickening_iff.mpr ⟨handleToEuc4 pa.1, ⟨pa.1, ⟨pa, trivial, rfl⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hdu : ‖u - u₁‖ = |‖u‖ - 1| := by
    have he : u - u₁ = (1 - ‖u‖⁻¹) • u := by dsimp [u₁]; rw [sub_smul, one_smul]
    rw [he, norm_smul, Real.norm_eq_abs, ← abs_of_pos hu_pos, ← abs_mul, abs_of_pos hu_pos]
    congr 1; field_simp [hu_pos.ne']
  have hdu_le : ‖u - u₁‖ ≤ η / 2 := by rw [hdu, abs_le]; constructor <;> linarith
  have hdv_le : ‖v - v₁‖ ≤ η / 2 := by
    dsimp [v₁]; split_ifs with hv
    · rw [sub_self, norm_zero]; positivity
    · push Not at hv
      have hvp : 0 < ‖v‖ := by linarith
      have he : v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v := by rw [sub_smul, one_smul]
      rw [he, norm_smul, Real.norm_eq_abs, ← abs_of_pos hvp, ← abs_mul, abs_of_pos hvp,
        show (1 - ‖v‖⁻¹) * ‖v‖ = ‖v‖ - 1 by field_simp [hvp.ne'], abs_of_pos (by linarith)]
      linarith
  have hsq : ‖z - handleToEuc4 pa.1‖ ^ 2 = ‖u - u₁‖ ^ 2 + ‖v - v₁‖ ^ 2 := by
    rw [ft03c1_euc4_sub_norm_sq]; simp [u, v, pa, handleToEuc4]
  nlinarith [norm_nonneg (z - handleToEuc4 pa.1), norm_nonneg (u - u₁), norm_nonneg (v - v₁), hη0]

/-- **Embedded Leaf Collar Radius (`p1bStep3_gropeLeafCollarRadius`)**:
For any `SmoothCap4D b`, finds `r_L ∈ (1/2, 1)` and `δ_L > 0` such that `C.disc.extMap` is
regular & globally injective on `{r_L - 2 * δ_L ≤ ‖u‖ ≤ 1 + 2 * δ_L, ‖v‖ ≤ 1 + 2 * δ_L}` and
its image on `{r_L - δ_L ≤ ‖u‖ ≤ 1 + δ_L, ‖v‖ ≤ 1 + δ_L}` avoids `C.disc.core '' {‖u‖ < r_L - δ_L}`! -/
theorem p1bStep3_gropeLeafCollarRadius {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) :
    ∃ (r_L δ_L : ℝ),
      1 / 2 < r_L ∧ r_L < 1 ∧ 0 < δ_L ∧ 2 * δ_L < r_L - 1 / 2 ∧
      (∀ z : Euc4, r_L - 2 * δ_L ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_L →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_L →
        Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap z) ∘ C.disc.extMap) z)) ∧
      InjOn C.disc.extMap
        {z : Euc4 | r_L - 2 * δ_L ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
          ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_L ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_L} ∧
      Disjoint
        (C.disc.extMap '' {z : Euc4 | r_L - δ_L ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
          ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + δ_L ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + δ_L})
        (C.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < r_L - δ_L}) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  let K₀ : Set Euc4 := handleToEuc4 '' (Subtype.val '' (Set.univ : Set attachingRegion))
  have hK₀_cpt : IsCompact K₀ :=
    (isCompact_univ.image continuous_subtype_val).image isEmbedding_handleToEuc4.continuous
  let U_reg : Set Euc4 :=
    {z : Euc4 | z ∈ Set.univ ∧ Function.Bijective (fderiv ℝ (chartAt Euc4 (C.disc.extMap z) ∘ C.disc.extMap) z)}
  have hUreg_o : IsOpen U_reg :=
    p1bStep3_immersion_bijective_isOpen isOpen_univ C.disc.contMDiff_extMap.contMDiffOn
  have hK₀_reg : K₀ ⊆ U_reg := by
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; exact ⟨trivial, C.bij_fderiv p.1⟩
  have hK₀_inj : InjOn C.disc.extMap K₀ := by
    rintro _ ⟨_, ⟨p₁, _, rfl⟩, rfl⟩ _ ⟨_, ⟨p₂, _, rfl⟩, rfl⟩ hEq
    rw [C.disc.extMap_eq, C.disc.extMap_eq, C.disc.agrees_boundary, C.disc.agrees_boundary] at hEq
    exact congrArg (fun q : attachingRegion => handleToEuc4 q.1) (b.isEmbedding.injective hEq)
  obtain ⟨η₁, hη₁0, hη₁_reg, hη₁_inj⟩ :=
    p1bStep3_immersion_injOn_thickening hUreg_o (C.disc.contMDiff_extMap.contMDiffOn.mono (subset_univ _))
      (fun _ hx => hx.2) hK₀_cpt hK₀_reg hK₀_inj
  let η : ℝ := min η₁ (1 / 4)
  have hη0 : 0 < η := lt_min hη₁0 (by norm_num)
  have hη_le : η ≤ 1 / 4 := min_le_right _ _
  -- Inner core `{‖u‖ ≤ 1 - η/2}` is compact and disjoint from `range b.map = C.disc.extMap '' K₀`:
  let K_in : Set M := C.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ ≤ 1 - η / 2}
  have hKin_cpt : IsCompact K_in :=
    (isClosed_le continuous_subtype_val.norm continuous_const).isCompact.image C.disc.core.continuous
  have hK₀_disj_in : K₀ ⊆ C.disc.extMap ⁻¹' K_inᶜ := by
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩ ⟨u, hu, hEq⟩
    change C.disc.core u = C.disc.extMap (handleToEuc4 p.1) at hEq
    rw [C.disc.extMap_eq, C.disc.agrees_boundary] at hEq
    exact disjoint_left.mp C.open_disj_bdy
      ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
        mem_ball_zero_iff.mpr (by have hu' : ‖(u : Euc2)‖ ≤ 1 - η / 2 := hu; linarith), hEq⟩ ⟨p, rfl⟩
  obtain ⟨η₂, hη₂0, hη₂_sub⟩ :=
    hK₀_cpt.exists_thickening_subset_open (hKin_cpt.isClosed.isOpen_compl.preimage C.disc.contMDiff_extMap.continuous)
      hK₀_disj_in
  let η₂' : ℝ := min η₂ (1 / 4)
  have hη₂'0 : 0 < η₂' := lt_min hη₂0 (by norm_num)
  have hη₂'_le : η₂' ≤ 1 / 4 := min_le_right _ _
  let δ : ℝ := min (η / 8) (η₂' / 8)
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  let r_L : ℝ := 1 - 2 * δ
  have hδ_le_η : 4 * δ ≤ η / 2 := by have := min_le_left (η / 8) (η₂' / 8); linarith
  have hδ_le_η₂' : 4 * δ ≤ η₂' / 2 := by have := min_le_right (η / 8) (η₂' / 8); linarith
  have hbox_in_η : ∀ z : Euc4, r_L - 2 * δ ≤ ‖(euc4ToEuc2Prod z).1‖ →
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ →
      z ∈ Metric.thickening η K₀ := fun z h1 h2 h3 =>
    ft03c1_collar_mem_thickening_K0 hη0 (by linarith) (by dsimp [r_L] at h1; linarith) (by linarith) (by linarith)
  refine ⟨r_L, δ, by dsimp [r_L]; linarith, by dsimp [r_L]; linarith, hδ0, by dsimp [r_L]; linarith,
    fun z h1 h2 h3 => (hη₁_reg (Metric.thickening_mono (min_le_left _ _) K₀ (hbox_in_η z h1 h2 h3))).2,
    hη₁_inj.mono fun z hz => Metric.thickening_mono (min_le_left _ _) K₀ (hbox_in_η z hz.1 hz.2.1 hz.2.2),
    ?_⟩
  rw [disjoint_left]; rintro _ ⟨z, ⟨hz1, hz2, hz3⟩, rfl⟩ ⟨u, hu, hEq⟩
  by_cases hule : ‖(u : Euc2)‖ ≤ 1 - η / 2
  · have hz_η₂' : z ∈ Metric.thickening η₂' K₀ :=
      ft03c1_collar_mem_thickening_K0 hη₂'0 (by linarith) (by dsimp [r_L] at hz1; linarith) (by linarith) (by linarith)
    exact hη₂_sub (Metric.thickening_mono (min_le_left _ _) K₀ hz_η₂') ⟨u, hule, hEq⟩
  · push Not at hule
    let zu : Euc4 := handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hzu_η : zu ∈ Metric.thickening η K₀ :=
      ft03c1_collar_mem_thickening_K0 hη0 (by linarith)
        (by simp [zu, handleToEuc4]; linarith)
        (by simp [zu, handleToEuc4]; linarith [mem_closedBall_zero_iff.mp u.2])
        (by simp [zu, handleToEuc4]; positivity)
    have hz_η : z ∈ Metric.thickening η K₀ :=
      hbox_in_η z (by linarith) (by linarith) (by linarith)
    have hzeq : zu = z :=
      hη₁_inj (Metric.thickening_mono (min_le_left _ _) K₀ hzu_η)
        (Metric.thickening_mono (min_le_left _ _) K₀ hz_η)
        (by rw [C.disc.extMap_eq]; exact hEq)
    have hnorm : ‖(u : Euc2)‖ = ‖(euc4ToEuc2Prod z).1‖ := by
      rw [← hzeq]; simp [zu, handleToEuc4]
    linarith [show ‖(u : Euc2)‖ < r_L - δ from hu]

/-- Compact 6-piece guard set `Z_G(G, r_L) ⊆ G.grope.carrier` of a `P1BStep3OutletHeight2Grope`,
whose intersection with `range G.b.map` is **exactly** `Φ '' g.support`. -/
def p1bStep3_height2Grope_guardSet
    {orient : SmoothOrientation4D M} {K_obs : Set M} {g : FramedCircle} {Φ : complexTwoSpace → M}
    (G : P1BStep3OutletHeight2Grope orient K_obs g Φ)
    (r_L : GropeLeafCapIndex G.grope → ℝ) : Set M :=
  (⋃ i : GropeLeafCapIndex G.grope, range (gropeLeafCap G.grope i).disc.core) ∪
  (⋃ i : GropeLeafCapIndex G.grope,
    (gropeLeafCap G.grope i).disc.framing '' {p : StandardHandle | r_L i ≤ ‖(p.1 : Euc2)‖}) ∪
  (⋃ j₁ : Fin G.grope.stage.toThickened.genus,
    (G.grope.childA j₁).stage.toThickened.thickening ∪
    (G.grope.childB j₁).stage.toThickened.thickening) ∪
  (⋃ j₁ : Fin G.grope.stage.toThickened.genus,
    G.grope.stage.torusMap j₁ '' modelPuncturedTorus4D) ∪
  (G.grope.stage.baseMap '' (handleToEuc4 ''
    (puncturedDiscBase G.grope.stage.toThickened.genus G.grope.stage.genus_pos ∩
      {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 3 / 4}))) ∪
  (G.grope.stage.baseMap '' (handleToEuc4 ''
    {p : StandardHandle | 3 / 4 ≤ ‖(p.1 : Euc2)‖ ∧ (p.2 : Euc2) = 0}))

lemma p1bStep3_gropeLeafCapIndex_finite :
    ∀ {h : ℕ} {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      Finite (GropeLeafCapIndex G)
  | 0, _, _, _ => inferInstanceAs (Finite Unit)
  | _ + 1, _, _, G => by
      have : ∀ j, Finite (GropeLeafCapIndex (G.childA j)) := fun j => p1bStep3_gropeLeafCapIndex_finite _
      have : ∀ j, Finite (GropeLeafCapIndex (G.childB j)) := fun j => p1bStep3_gropeLeafCapIndex_finite _
      dsimp only [GropeLeafCapIndex]; infer_instance

lemma p1bStep3_gropeLeafCap_range_subset_caps :
    ∀ {h : ℕ} {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h)
      (i : GropeLeafCapIndex G),
      range (gropeLeafCap G i).disc.framing ⊆ G.capsCarrier
  | 0, _, _, _, () => Subset.rfl
  | _ + 1, _, _, G, ⟨j, Sum.inl i⟩ =>
      (p1bStep3_gropeLeafCap_range_subset_caps (G.childA j) i).trans
        ((subset_iUnion (fun l => SmoothModelGrope4D.capsCarrier (G.childA l)) j).trans subset_union_left)
  | _ + 1, _, _, G, ⟨j, Sum.inr i⟩ =>
      (p1bStep3_gropeLeafCap_range_subset_caps (G.childB j) i).trans
        ((subset_iUnion (fun l => SmoothModelGrope4D.capsCarrier (G.childB l)) j).trans subset_union_right)

lemma p1bStep3_gropeLeafCap_bdy_subset_torus2
    {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b 2)
    (i : GropeLeafCapIndex G) :
    ∃ (j₁ : Fin G.stage.toThickened.genus),
      range (gropeLeafBoundary G i).map ⊆
        (G.childA j₁).stage.toThickened.thickening ∪ (G.childB j₁).stage.toThickened.thickening := by
  rcases i with ⟨j₁, i₁⟩
  rcases i₁ with ⟨j₂, (⟨⟩ | ⟨⟩)⟩ | ⟨j₂, (⟨⟩ | ⟨⟩)⟩
  · exact ⟨j₁, ((G.childA j₁).stage.toThickened.basisA_subset j₂).trans subset_union_left⟩
  · exact ⟨j₁, ((G.childA j₁).stage.toThickened.basisB_subset j₂).trans subset_union_left⟩
  · exact ⟨j₁, ((G.childB j₁).stage.toThickened.basisA_subset j₂).trans subset_union_right⟩
  · exact ⟨j₁, ((G.childB j₁).stage.toThickened.basisB_subset j₂).trans subset_union_right⟩

theorem p1bStep3_height2Grope_guardSet_isCompact
    {orient : SmoothOrientation4D M} {K_obs : Set M} {g : FramedCircle} {Φ : complexTwoSpace → M}
    (G : P1BStep3OutletHeight2Grope orient K_obs g Φ)
    (r_L : GropeLeafCapIndex G.grope → ℝ) :
    IsCompact (p1bStep3_height2Grope_guardSet G r_L) := by
  have : Finite (GropeLeafCapIndex G.grope) := p1bStep3_gropeLeafCapIndex_finite G.grope
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
  let S₁ := G.grope.stage
  refine (((((isCompact_iUnion fun i => isCompact_range (gropeLeafCap G.grope i).disc.core.continuous).union
    (isCompact_iUnion fun i =>
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
        (gropeLeafCap G.grope i).disc.framing.continuous)).union
    (isCompact_iUnion fun j₁ =>
      (G.grope.childA j₁).stage.toThickened.isCompact_thickening.union
      (G.grope.childB j₁).stage.toThickened.isCompact_thickening)).union
    (isCompact_iUnion fun j₁ =>
      isCompact_modelPuncturedTorus4D_tb.image_of_continuousOn
        ((S₁.contMDiffOn_torusMap j₁).continuousOn.mono (S₁.torus_subset_dom j₁)))).union ?_).union ?_
  · exact (((isCompact_puncturedDiscBase _ S₁.genus_pos).inter_right
      (isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const)).image
      isEmbedding_handleToEuc4.continuous).image_of_continuousOn
        (S₁.contMDiffOn_baseMap.continuousOn.mono ((image_mono inter_subset_left).trans S₁.base_subset_dom))
  · have hsub : {p : StandardHandle | 3 / 4 ≤ ‖(p.1 : Euc2)‖ ∧ (p.2 : Euc2) = 0} ⊆
        puncturedDiscBase _ S₁.genus_pos :=
      fun p hp => outerAnnulus_subset_puncturedDiscBase _ S₁.genus_pos
        (show (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖ by linarith [hp.1])
    exact ((((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
      (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)).isCompact).image
      isEmbedding_handleToEuc4.continuous).image_of_continuousOn
        (S₁.contMDiffOn_baseMap.continuousOn.mono ((image_mono hsub).trans S₁.base_subset_dom))

theorem p1bStep3_height2Grope_guardSet_subset_carrier
    {orient : SmoothOrientation4D M} {K_obs : Set M} {g : FramedCircle} {Φ : complexTwoSpace → M}
    (G : P1BStep3OutletHeight2Grope orient K_obs g Φ)
    (r_L : GropeLeafCapIndex G.grope → ℝ) :
    p1bStep3_height2Grope_guardSet G r_L ⊆ G.grope.carrier := by
  let S₁ := G.grope.stage
  have hS1_sub : S₁.toThickened.thickening ⊆ G.grope.carrier :=
    (subset_union_left.trans subset_union_left).trans subset_union_left
  refine union_subset (union_subset (union_subset (union_subset (union_subset ?_ ?_) ?_) ?_) ?_) ?_
  · exact iUnion_subset fun i => ((gropeLeafCap G.grope i).disc.range_core_subset.trans
      (p1bStep3_gropeLeafCap_range_subset_caps G.grope i)).trans subset_union_right
  · exact iUnion_subset fun i => ((image_subset_range _ _).trans
      (p1bStep3_gropeLeafCap_range_subset_caps G.grope i)).trans subset_union_right
  · exact iUnion_subset fun j₁ => union_subset
      (((subset_union_left.trans subset_union_left).trans
        (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G.grope.childA l)) j₁)).trans
        ((subset_union_right.trans subset_union_left).trans subset_union_left))
      (((subset_union_left.trans subset_union_left).trans
        (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G.grope.childB l)) j₁)).trans
        (subset_union_right.trans subset_union_left))
  · exact iUnion_subset fun j₁ => ((subset_iUnion (fun l => S₁.torusMap l '' modelPuncturedTorus4D) j₁).trans
      (by rw [S₁.thickening_eq]; exact subset_union_right)).trans hS1_sub
  · exact ((image_mono (image_mono inter_subset_left)).trans
      (by rw [S₁.thickening_eq]; exact subset_union_left)).trans hS1_sub
  · have hsub : {p : StandardHandle | 3 / 4 ≤ ‖(p.1 : Euc2)‖ ∧ (p.2 : Euc2) = 0} ⊆
        puncturedDiscBase _ S₁.genus_pos :=
      fun p hp => outerAnnulus_subset_puncturedDiscBase _ S₁.genus_pos
        (show (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖ by linarith [hp.1])
    exact ((image_mono (image_mono hsub)).trans
      (by rw [S₁.thickening_eq]; exact subset_union_left)).trans hS1_sub

/-- The boundary core circle of `G.grope.stage` equals `Φ '' g.support` by `G.collar`. -/
lemma p1bStep3_outletHeight2Grope_bdyCore_eq
    {orient : SmoothOrientation4D M} {K_obs : Set M} {g : FramedCircle} {Φ : complexTwoSpace → M}
    (G : P1BStep3OutletHeight2Grope orient K_obs g Φ) :
    G.grope.stage.baseMap '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1 ∧ (p.2 : Euc2) = 0}) =
      Φ '' g.support := by
  ext y; constructor
  · rintro ⟨_, ⟨p, ⟨hp1, hp0⟩, rfl⟩, rfl⟩
    let z : ℂ := complexToEuc2CLE_A8.symm p.1.1
    have hz_att : (z, (0 : ℂ)) ∈ attachingCircle :=
      attachingCircle_iff.mpr ⟨by rw [complexToEuc2CLE_A8_symm_norm]; exact hp1, rfl⟩
    have hcol := G.collar.self_of_nhdsSet hz_att
    have h2 : complexTwoToEuc4CLE_A8 (z, 0) = handleToEuc4 p := by
      simp [z, complexTwoToEuc4CLE_A8_apply, handleToEuc4, hp0]
    change Φ (g.chart (z, 0)) = G.grope.stage.baseMap (complexTwoToEuc4CLE_A8 (z, 0)) at hcol
    rw [h2] at hcol
    exact ⟨g.chart (z, 0), ⟨(z, 0), hz_att, rfl⟩, hcol⟩
  · rintro ⟨_, ⟨⟨z, w⟩, hzw, rfl⟩, rfl⟩
    obtain ⟨hz1, hw0⟩ := attachingCircle_iff.mp hzw
    subst hw0
    let p : StandardHandle := (⟨complexToEuc2CLE_A8 z,
      mem_closedBall_zero_iff.mpr (by rw [complexToEuc2CLE_A8_norm]; exact hz1.le)⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩)
    have hcol := G.collar.self_of_nhdsSet hzw
    have h2 : complexTwoToEuc4CLE_A8 (z, 0) = handleToEuc4 p := by
      simp [p, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
    change Φ (g.chart (z, 0)) = G.grope.stage.baseMap (complexTwoToEuc4CLE_A8 (z, 0)) at hcol
    rw [h2] at hcol
    exact ⟨handleToEuc4 p, ⟨p, ⟨by simp [p, complexToEuc2CLE_A8_norm, hz1], rfl⟩, rfl⟩, hcol.symm⟩

/-- `p1bStep3_height2Grope_guardSet G r_L ∩ range G.b.map = Φ '' g.support`! -/
theorem p1bStep3_height2Grope_guardSet_inter_bdy_eq
    {orient : SmoothOrientation4D M} {K_obs : Set M} {g : FramedCircle} {Φ : complexTwoSpace → M}
    (G : P1BStep3OutletHeight2Grope orient K_obs g Φ)
    (r_L : GropeLeafCapIndex G.grope → ℝ) :
    p1bStep3_height2Grope_guardSet G r_L ∩ range G.b.map = Φ '' g.support := by
  let S₁ := G.grope.stage
  have hb_in_body : range G.b.map ⊆ G.grope.bodyCarrier := G.grope.bdry_subset_bodyCarrier
  have hS2_disj_b : ∀ j₁, Disjoint
      ((G.grope.childA j₁).stage.toThickened.thickening ∪ (G.grope.childB j₁).stage.toThickened.thickening)
      (range G.b.map) := fun j₁ => by
    refine Disjoint.union_left ?_ ?_
    all_goals
      rw [disjoint_left]; intro y hy hby
    · have hm : y ∈ SmoothModelGrope4D.bodyCarrier (G.grope.childA j₁) ∩ S₁.toThickened.thickening :=
        ⟨Or.inl (Or.inl hy), S₁.toThickened.bdry_subset hby⟩
      rw [G.grope.childA_inter_stage j₁] at hm
      exact disjoint_left.mp (S₁.torus_disjoint_bdry j₁) (S₁.basisA_subset_bdry j₁ hm).1 hby
    · have hm : y ∈ SmoothModelGrope4D.bodyCarrier (G.grope.childB j₁) ∩ S₁.toThickened.thickening :=
        ⟨Or.inl (Or.inl hy), S₁.toThickened.bdry_subset hby⟩
      rw [G.grope.childB_inter_stage j₁] at hm
      exact disjoint_left.mp (S₁.torus_disjoint_bdry j₁) (S₁.basisB_subset_bdry j₁ hm).1 hby
  have hLeaf_disj_b : ∀ i : GropeLeafCapIndex G.grope,
      Disjoint (range (gropeLeafCap G.grope i).disc.framing) (range G.b.map) := fun i => by
    rw [disjoint_left]; rintro y ⟨p, rfl⟩ hby
    by_cases hp : (p.1 : Euc2) ∈ OpenD2
    · exact disjoint_left.mp (G.leaf_open_body i) ⟨p, hp, rfl⟩ (hb_in_body hby)
    · have hp1 : ‖(p.1 : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp fun h => hp (mem_ball_zero_iff.mpr h))
      obtain ⟨j₁, hj₁⟩ := p1bStep3_gropeLeafCap_bdy_subset_torus2 G.grope i
      exact disjoint_left.mp (hS2_disj_b j₁)
        (hj₁ ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, ((gropeLeafCap G.grope i).disc.agrees_boundary _).symm⟩) hby
  rw [← p1bStep3_outletHeight2Grope_bdyCore_eq G]
  apply Subset.antisymm
  · rintro y ⟨((((hLc | hLcol) | hS2) | hT1) | hB1) | hB2, hby⟩
    · rcases mem_iUnion.mp hLc with ⟨i, hi⟩
      exact (disjoint_left.mp (hLeaf_disj_b i) ((gropeLeafCap G.grope i).disc.range_core_subset hi) hby).elim
    · rcases mem_iUnion.mp hLcol with ⟨i, hi⟩
      exact (disjoint_left.mp (hLeaf_disj_b i) (image_subset_range _ _ hi) hby).elim
    · rcases mem_iUnion.mp hS2 with ⟨j₁, hj₁⟩
      exact (disjoint_left.mp (hS2_disj_b j₁) hj₁ hby).elim
    · rcases mem_iUnion.mp hT1 with ⟨j₁, hj₁⟩
      exact (disjoint_left.mp (S₁.torus_disjoint_bdry j₁) hj₁ hby).elim
    · rcases hB1 with ⟨_, ⟨p, ⟨hp, hple⟩, rfl⟩, rfl⟩
      rcases hby with ⟨q, hq⟩
      have hqp : p = q.1 := isEmbedding_handleToEuc4.injective
        (S₁.injOn_base ⟨p, hp, rfl⟩
          ⟨q.1, outerAnnulus_subset_puncturedDiscBase _ S₁.genus_pos (by
            change (1 / 4 : ℝ) ≤ ‖(q.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num), rfl⟩
          (hq.symm.trans (S₁.agrees_b q).symm))
      have h1 : ‖(p.1 : Euc2)‖ = 1 := by rw [hqp]; exact mem_sphere_zero_iff_norm.mp q.2
      linarith [show ‖(p.1 : Euc2)‖ ≤ 3 / 4 from hple]
    · rcases hB2 with ⟨_, ⟨p, ⟨hpge, hp0⟩, rfl⟩, rfl⟩
      rcases hby with ⟨q, hq⟩
      have hqp : p = q.1 := isEmbedding_handleToEuc4.injective
        (S₁.injOn_base ⟨p, outerAnnulus_subset_puncturedDiscBase _ S₁.genus_pos
            (show (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖ by linarith), rfl⟩
          ⟨q.1, outerAnnulus_subset_puncturedDiscBase _ S₁.genus_pos (by
            change (1 / 4 : ℝ) ≤ ‖(q.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num), rfl⟩
          (hq.symm.trans (S₁.agrees_b q).symm))
      exact ⟨handleToEuc4 p, ⟨p, ⟨by rw [hqp]; exact mem_sphere_zero_iff_norm.mp q.2, hp0⟩, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨p, ⟨hp1, hp0⟩, rfl⟩, rfl⟩
    refine ⟨Or.inr ⟨handleToEuc4 p, ⟨p, ⟨by linarith, hp0⟩, rfl⟩, rfl⟩,
      ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, (S₁.agrees_b ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩).symm⟩⟩

/-! ## Section 3 — Leaf Interior Normal Thinning (Core & Sign-Sum Identical!) -/

/-- Radially thin a `SmoothCap4D b` on `{‖u‖ ≤ r_L}` while fixing `{‖u‖ ≥ (1 + r_L)/2}` and the
entire core (`discCoreMap4D` identically unchanged!), clearing any closed `A_cl` avoiding
`range C.disc.core ∪ C.disc.framing '' {r_L ≤ ‖p.1‖}`. -/
theorem p1bStep3_smoothCap_thinInterior_avoid_closed
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {r_L : ℝ} (hr0 : 0 < r_L) (hr1 : r_L < 1)
    {A_cl : Set M} (hAcl : IsClosed A_cl)
    (hCore : Disjoint (range C.disc.core) A_cl)
    (hCol : Disjoint (C.disc.framing '' {p : StandardHandle | r_L ≤ ‖(p.1 : Euc2)‖}) A_cl) :
    ∃ C' : SmoothCap4D b,
      range C'.disc.framing ⊆ range C.disc.framing ∧
      C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      discCoreMap4D C'.disc = discCoreMap4D C.disc ∧
      (∀ u : ClosedD2, C'.disc.core u = C.disc.core u) ∧
      Disjoint (range C'.disc.framing) A_cl := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
  let K₀ : Set Euc4 := handleToEuc4 '' {p : StandardHandle | (p.2 : Euc2) = 0}
  have hK₀_cpt : IsCompact K₀ :=
    (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).isCompact.image
      isEmbedding_handleToEuc4.continuous
  have hK₀_sub : K₀ ⊆ C.disc.extMap ⁻¹' A_clᶜ := by
    rintro _ ⟨p, hp0, rfl⟩
    change C.disc.extMap (handleToEuc4 p) ∉ A_cl
    rw [C.disc.extMap_eq]
    exact disjoint_left.mp hCore ⟨p.1, congrArg C.disc.framing (Prod.ext rfl (Subtype.ext hp0.symm))⟩
  obtain ⟨r₀, hr₀0, hr₀_sub⟩ :=
    hK₀_cpt.exists_thickening_subset_open (hAcl.isOpen_compl.preimage C.disc.contMDiff_extMap.continuous) hK₀_sub
  let ρ : ℝ := min 1 (r₀ / 2)
  have hρ0 : 0 < ρ := lt_min zero_lt_one (half_pos hr₀0)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  let r₂ : ℝ := (1 + r_L) / 2
  have hden : 0 < r₂ ^ 2 - r_L ^ 2 := by dsimp [r₂]; nlinarith
  let p0 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : Euc2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let lam : Euc2 → ℝ := fun u =>
    ρ + (1 - ρ) * Real.smoothTransition (((u 0) ^ 2 + (u 1) ^ 2 - r_L ^ 2) / (r₂ ^ 2 - r_L ^ 2))
  have hlam_cd : ContDiff ℝ ∞ lam :=
    contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((((p0.contDiff.pow 2).add (p1.contDiff.pow 2)).sub contDiff_const).div_const _)))
  have hlam_bnd (u : Euc2) : ρ ≤ lam u ∧ lam u ≤ 1 := by
    have h0 := Real.smoothTransition.nonneg (((u 0) ^ 2 + (u 1) ^ 2 - r_L ^ 2) / (r₂ ^ 2 - r_L ^ 2))
    have h1 := Real.smoothTransition.le_one (((u 0) ^ 2 + (u 1) ^ 2 - r_L ^ 2) / (r₂ ^ 2 - r_L ^ 2))
    dsimp only [lam]; constructor <;> nlinarith
  have hlam_pos (u : Euc2) : 0 < lam u := lt_of_lt_of_le hρ0 (hlam_bnd u).1
  have hlam_rho {u : Euc2} (hu : ‖u‖ ≤ r_L) : lam u = ρ := by
    dsimp only [lam]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by rw [← ft03c1_euc2_norm_sq u]; nlinarith [norm_nonneg u]) hden.le)]; ring
  have hlam_one {u : Euc2} (hu : r₂ ≤ ‖u‖) : lam u = 1 := by
    dsimp only [lam]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hden).mpr
      (by rw [← ft03c1_euc2_norm_sq u]; have hr2p : 0 < r₂ := by dsimp [r₂]; linarith
          nlinarith [norm_nonneg u, hr2p]))]; ring
  let E : Euc4 → M := C.disc.extMap ∘ baseNormalScale4D lam
  have hE_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E :=
    C.disc.contMDiff_extMap.comp (contDiff_baseNormalScale4D hlam_cd).contMDiff
  let scH (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨lam p.1.1 • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (hlam_pos _).le]
      nlinarith [(hlam_bnd p.1.1).2, mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1])⟩)
  have hE_eq (p : StandardHandle) : E (handleToEuc4 p) = C.disc.framing (scH p) := by
    rw [← C.disc.extMap_eq (scH p)]; rfl
  have hE_bij (p : StandardHandle) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E (handleToEuc4 p)) ∘ E) (handleToEuc4 p)) := by
    let q := scH p
    have hq_eq : baseNormalScale4D lam (handleToEuc4 p) = handleToEuc4 q := by
      simp [baseNormalScale4D, handleToEuc4, q, scH]
    have hcd : ContDiffAt ℝ ∞ (chartAt Euc4 (C.disc.extMap (handleToEuc4 q)) ∘ C.disc.extMap) (handleToEuc4 q) :=
      contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          C.disc.contMDiff_extMap.contMDiffAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (E (handleToEuc4 p)) ∘ C.disc.extMap) ∘
      baseNormalScale4D lam) (handleToEuc4 p))
    have hEp : E (handleToEuc4 p) = C.disc.extMap (handleToEuc4 q) := congrArg C.disc.extMap hq_eq
    rw [hEp, fderiv_comp (handleToEuc4 p) (by rw [hq_eq]; exact hcd.differentiableAt (by simp))
      ((contDiff_baseNormalScale4D hlam_cd).differentiable (by simp) _), hq_eq]
    exact (C.bij_fderiv q).comp (baseNormalScale4D_bijective_fderiv hlam_cd hlam_pos _)
  let D' : CInfFramedDisc b := cinfFramedDisc_of_global_smooth_l4 b E hE_cd
    (fun p => by
      change E (handleToEuc4 p.1) = b.map p
      have h1 : lam p.1.1.1 = 1 := hlam_one (by rw [mem_sphere_zero_iff_norm.mp p.2]; dsimp [r₂]; linarith)
      rw [hE_eq, show scH p.1 = p.1 from Prod.ext rfl (Subtype.ext (by simp [scH, h1]))]
      exact C.disc.agrees_boundary p)
    (by
      rw [disjoint_left]; rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩ hK
      rw [hE_eq] at hK
      exact disjoint_left.mp C.disc.disjoint_K (mem_range_self _) hK)
    hE_bij
  have hD'_open_sub : D'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rintro _ ⟨p, hp, rfl⟩; exact ⟨scH p, hp, (hE_eq p).symm⟩
  let C' : SmoothCap4D b :=
    { disc := D'
      bij_fderiv := hE_bij
      open_disj_bdy := C.open_disj_bdy.mono_left hD'_open_sub }
  have hcore_map : discCoreMap4D C'.disc = discCoreMap4D C.disc := by
    funext u; change C.disc.extMap (baseNormalScale4D lam (euc2ProdToEuc4 (u, 0))) = _
    simp [baseNormalScale4D, euc4ToEuc2Prod_euc2ProdToEuc4, discCoreMap4D]
  refine ⟨C', ?_, hD'_open_sub, hcore_map, fun u => by
      rw [← discCoreMap4D_eq_core C'.disc u, hcore_map, discCoreMap4D_eq_core C.disc u], ?_⟩
  · rintro _ ⟨p, rfl⟩; exact ⟨scH p, (hE_eq p).symm⟩
  · rw [disjoint_left]; rintro _ ⟨p, rfl⟩ hA
    change E (handleToEuc4 p) ∈ A_cl at hA
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ r_L
    · let q0 : StandardHandle := (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hdist : dist (baseNormalScale4D lam (handleToEuc4 p)) (handleToEuc4 q0) < r₀ := by
        rw [dist_eq_norm]
        have hsq : ‖baseNormalScale4D lam (handleToEuc4 p) - handleToEuc4 q0‖ ^ 2 =
            ‖ρ • p.2.1‖ ^ 2 := by
          rw [ft03c1_euc4_sub_norm_sq]
          simp [baseNormalScale4D, handleToEuc4, q0, hlam_rho hle]
        have hle_ρ : ‖ρ • p.2.1‖ ≤ r₀ / 2 := by
          rw [norm_smul, Real.norm_of_nonneg hρ0.le]
          nlinarith [min_le_right (1 : ℝ) (r₀ / 2), mem_closedBall_zero_iff.mp p.2.2, hρ0]
        nlinarith [norm_nonneg (baseNormalScale4D lam (handleToEuc4 p) - handleToEuc4 q0),
          norm_nonneg (ρ • p.2.1), hr₀0]
      exact hr₀_sub (Metric.mem_thickening_iff.mpr ⟨handleToEuc4 q0, ⟨q0, rfl, rfl⟩, hdist⟩) hA
    · push Not at hle
      rw [hE_eq] at hA
      exact disjoint_left.mp hCol ⟨scH p, hle.le, rfl⟩ hA

/-! ## Section 4 — Stage-1 Outer-Boundary Normal Contraction (Preserving Exact Collar Germ!) -/

/-- Precompose `S.baseMap` with `ft03c1_exists_blendedNormalContraction ρ` (`0 < ρ ≤ 1`), shrinking
`b` to `b_ρ` inside `b.map '' {‖v‖ ≤ ρ}` while keeping `torusMap`, `basisA`, `basisB`, `coreSurface`,
and exact `𝓝ˢ attachingCircle` germ **100% unchanged**, with `thickening' ⊆ S.thickening` and
`thickening' ∩ range b.map = range b_ρ.map`! -/
theorem p1bStep3_surfaceStage_contractOuterBdyNormal
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (S : SmoothModelSurfaceStage4D b) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ (b' : FramedDiskBoundary M K_obs) (S' : SmoothModelSurfaceStage4D b'),
      S'.toThickened.genus = S.toThickened.genus ∧
      (∀ (heq : S'.toThickened.genus = S.toThickened.genus) (j : Fin S'.toThickened.genus),
        S'.toThickened.basisA j = S.toThickened.basisA ⟨j.1, heq ▸ j.2⟩ ∧
        S'.toThickened.basisB j = S.toThickened.basisB ⟨j.1, heq ▸ j.2⟩) ∧
      range b'.map ⊆ b.map '' {p : attachingRegion | ‖(p.1.2 : Euc2)‖ ≤ ρ} ∧
      S'.toThickened.thickening ⊆ S.toThickened.thickening ∧
      S'.toThickened.thickening ∩ range b.map = range b'.map ∧
      (S'.baseMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (S.baseMap ∘ complexTwoToEuc4CLE_A8) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ 3 / 4 →
        S'.baseMap (handleToEuc4 p) ∈ S.baseMap '' (handleToEuc4 ''
          {q : StandardHandle | q.1 = p.1 ∧ ‖(q.2 : Euc2)‖ ≤ ‖(p.2 : Euc2)‖})) ∧
      (∀ p : StandardHandle, 3 / 4 ≤ ‖(p.1 : Euc2)‖ →
        S'.baseMap (handleToEuc4 p) ∈ S.baseMap '' (handleToEuc4 ''
          {q : StandardHandle | 3 / 4 ≤ ‖(q.1 : Euc2)‖ ∧ ‖(q.2 : Euc2)‖ ≤ ρ})) ∧
      (∀ (heq : S'.toThickened.genus = S.toThickened.genus) (j : Fin S'.toThickened.genus),
        S'.torusMap j = S.torusMap ⟨j.1, heq ▸ j.2⟩) := by
  classical
  obtain ⟨G, φ, a, ha0, hG_cd, hφ_cd, hG_inj, hφ_inj, hG_bij, hG_fst, hG_in, hG_out,
      hG_idv, hG_norm_v, hφ_le_ρ, hφ_le_norm, hφ0⟩ :=
    ft03c1_exists_blendedNormalContraction hρ0 hρ1
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  let g := S.toThickened.genus
  let hg := S.genus_pos
  let mapAtt : attachingRegion → attachingRegion := fun p =>
    ⟨(p.1.1, ⟨φ p.1.2.1, mem_closedBall_zero_iff.mpr ((hφ_le_norm _).trans (mem_closedBall_zero_iff.mp p.1.2.2))⟩), p.2⟩
  have hmapAtt_cont : Continuous mapAtt := by
    refine Continuous.subtype_mk (Continuous.prodMk (continuous_fst.comp continuous_subtype_val) ?_) _
    exact Continuous.subtype_mk (hφ_cd.continuous.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))) _
  have hmapAtt_inj : Injective mapAtt := fun p q hEq => by
    have h1 := congrArg (fun r : attachingRegion => r.1.1) hEq
    have h2 := congrArg (fun r : attachingRegion => r.1.2.1) hEq
    exact Subtype.ext (Prod.ext h1 (Subtype.ext (hφ_inj h2)))
  let b' : FramedDiskBoundary M K_obs :=
    { map := b.map ∘ mapAtt
      isEmbedding := b.isEmbedding.comp (hmapAtt_cont.isClosedEmbedding hmapAtt_inj).isEmbedding
      disjoint_obstacle := by
        rw [range_comp]; exact b.disjoint_obstacle.mono_left (image_subset_range _ _) }
  let mapH (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨(euc4ToEuc2Prod (G (handleToEuc4 p))).2, mem_closedBall_zero_iff.mpr (by
      have h1 : ‖(euc4ToEuc2Prod (G (handleToEuc4 p))).2‖ ≤ ‖(p.2 : Euc2)‖ := by
        simpa [handleToEuc4] using hG_norm_v (handleToEuc4 p)
      exact h1.trans (mem_closedBall_zero_iff.mp p.2.2))⟩)
  have hG_H (p : StandardHandle) : G (handleToEuc4 p) = handleToEuc4 (mapH p) := by
    have h1 : (euc4ToEuc2Prod (G (handleToEuc4 p))).1 = p.1.1 := by
      rw [hG_fst]; simp [handleToEuc4]
    have hp : euc4ToEuc2Prod (G (handleToEuc4 p)) = (p.1.1, (mapH p).2.1) := Prod.ext h1 rfl
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod (G (handleToEuc4 p)), hp]; rfl
  let baseMap' : Euc4 → M := S.baseMap ∘ G
  let baseOpenDom' : Set Euc4 := G ⁻¹' S.baseOpenDom
  have hdom'_o : IsOpen baseOpenDom' := S.isOpen_baseOpenDom.preimage hG_cd.continuous
  have hsub_dom' : handleToEuc4 '' puncturedDiscBase g hg ⊆ baseOpenDom' := by
    rintro _ ⟨p, hp, rfl⟩; change G (handleToEuc4 p) ∈ S.baseOpenDom
    rw [hG_H p]; exact S.base_subset_dom ⟨mapH p, hp, rfl⟩
  have hbase_cd' : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ baseMap' baseOpenDom' :=
    S.contMDiffOn_baseMap.comp hG_cd.contMDiff.contMDiffOn fun _ hz => hz
  have hbase_bij' (x : Euc4) (hx : x ∈ baseOpenDom') :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (baseMap' x) ∘ baseMap') x) := by
    have hcd : ContDiffAt ℝ ∞ (chartAt Euc4 (S.baseMap (G x)) ∘ S.baseMap) (G x) :=
      contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (G x)
          (S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hx))
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S.baseMap (G x)) ∘ S.baseMap) ∘ G) x)
    rw [fderiv_comp x (hcd.differentiableAt (by simp)) (hG_cd.differentiable (by simp) x)]
    exact (S.bij_fderiv_baseMap (G x) hx).comp (hG_bij x)
  have hbase_inj' : InjOn baseMap' (handleToEuc4 '' puncturedDiscBase g hg) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    exact hG_inj (S.injOn_base (by rw [hG_H]; exact ⟨mapH p₁, hp₁, rfl⟩)
      (by rw [hG_H]; exact ⟨mapH p₂, hp₂, rfl⟩) hEq)
  have hbase_sub : baseMap' '' (handleToEuc4 '' puncturedDiscBase g hg) ⊆
      S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg) := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨handleToEuc4 (mapH p), ⟨mapH p, hp, rfl⟩, congrArg S.baseMap (hG_H p).symm⟩
  have hagrees_b' (p : attachingRegion) : baseMap' (handleToEuc4 p.1) = b'.map p := by
    change S.baseMap (G (handleToEuc4 p.1)) = b.map (mapAtt p)
    rw [hG_out (handleToEuc4 p.1) (by
      simpa [handleToEuc4, mem_sphere_zero_iff_norm.mp p.2] using (by norm_num : (3 / 4 : ℝ) ≤ 1))]
    simpa [mapAtt, handleToEuc4] using S.agrees_b (mapAtt p)
  have hseam_id (j : Fin g) (p : StandardHandle) (hp : p ∈ punctureSeam g j) :
      G (handleToEuc4 p) = handleToEuc4 p :=
    hG_in _ (by simp [handleToEuc4]; linarith [punctureBall_norm_lt_quarter hg j (le_of_eq hp)])
  have hseam_glue' (j : Fin g) (p : attachingRegion) :
      baseMap' (handleToEuc4 (punctureSeamMap g hg j p)) =
        S.torusMap j (torusThickMap (S.seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
          (S.seamParam j ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1) := by
    have hps : punctureSeamMap g hg j p ∈ punctureSeam g j := by
      change ‖(punctureCenter g j + punctureRadius g • (p.1.1 : Euc2)) - punctureCenter g j‖ = punctureRadius g
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (punctureRadius_pos hg).le,
        mem_sphere_zero_iff_norm.mp p.2, mul_one]
    change S.baseMap (G (handleToEuc4 _)) = _; rw [hseam_id j _ hps]; exact S.seam_glue j p
  have hbase_inter_tor' (j : Fin g) :
      (baseMap' '' (handleToEuc4 '' puncturedDiscBase g hg)) ∩ (S.torusMap j '' modelPuncturedTorus4D) =
        baseMap' '' (handleToEuc4 '' punctureSeam g j) := by
    apply Subset.antisymm
    · rintro x ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, hxT⟩
      have hm : S.baseMap (handleToEuc4 (mapH p)) ∈
          (S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) ∩ (S.torusMap j '' modelPuncturedTorus4D) :=
        ⟨⟨_, ⟨mapH p, hp, rfl⟩, rfl⟩, by rwa [← hG_H p]⟩
      rw [S.base_inter_torus j] at hm
      rcases hm with ⟨_, ⟨q, hq, rfl⟩, hEq⟩
      have hqp := isEmbedding_handleToEuc4.injective
        (S.injOn_base ⟨q, punctureSeam_subset_puncturedDiscBase hg j hq, rfl⟩ ⟨mapH p, hp, rfl⟩ hEq)
      have hps : p ∈ punctureSeam g j := by
        have : (mapH p).1.1 = q.1.1 := congrArg (fun r : StandardHandle => r.1.1) hqp.symm
        change ‖p.1.1 - punctureCenter g j‖ = punctureRadius g; rw [show p.1.1 = (mapH p).1.1 from rfl, this]; exact hq
      exact ⟨handleToEuc4 p, ⟨p, hps, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨⟨_, ⟨p, punctureSeam_subset_puncturedDiscBase hg j hp, rfl⟩, rfl⟩, ?_⟩
      change S.baseMap (G (handleToEuc4 p)) ∈ _; rw [hseam_id j p hp]
      have hm : S.baseMap (handleToEuc4 p) ∈ S.baseMap '' (handleToEuc4 '' punctureSeam g j) :=
        ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      rw [← S.base_inter_torus j] at hm; exact hm.2
  let thick' : Set M :=
    baseMap' '' (handleToEuc4 '' puncturedDiscBase g hg) ∪ ⋃ j : Fin g, S.torusMap j '' modelPuncturedTorus4D
  have hthick'_sub : thick' ⊆ S.toThickened.thickening := by
    rw [S.thickening_eq]; exact union_subset_union hbase_sub Subset.rfl
  let int' : Set M :=
    baseMap' '' (handleToEuc4 '' (handleInterior ∩
      {p : StandardHandle | ∀ j : Fin g, punctureRadius g < ‖(p.1 : Euc2) - punctureCenter g j‖})) ∪
    (⋃ j : Fin g, S.torusMap j '' modelPuncturedTorus4DInt) ∪
    (⋃ j : Fin g, baseMap' '' (handleToEuc4 ''
      (punctureSeam g j ∩ {p : StandardHandle | (p.2 : Euc2) ∈ OpenD2})))
  have hint'_sub_S : int' ⊆ S.toThickened.intSet := by
    rw [S.intSet_eq]
    refine union_subset (union_subset ?_ (subset_union_right.trans subset_union_left)) ?_
    · rintro _ ⟨_, ⟨p, ⟨⟨hp1, hp2⟩, hpp⟩, rfl⟩, rfl⟩
      left; left
      refine ⟨handleToEuc4 (mapH p), ⟨mapH p, ⟨⟨hp1, ?_⟩, hpp⟩, rfl⟩, congrArg S.baseMap (hG_H p).symm⟩
      rw [mem_ball_zero_iff]
      exact (show ‖(euc4ToEuc2Prod (G (handleToEuc4 p))).2‖ ≤ ‖(p.2 : Euc2)‖ by
        simpa [handleToEuc4] using hG_norm_v (handleToEuc4 p)).trans_lt (mem_ball_zero_iff.mp hp2)
    · refine (iUnion_mono fun j => ?_).trans subset_union_right
      rintro _ ⟨_, ⟨p, ⟨hps, hpv⟩, rfl⟩, rfl⟩
      exact ⟨handleToEuc4 p, ⟨p, ⟨hps, hpv⟩, rfl⟩, congrArg S.baseMap (hseam_id j p hps).symm⟩
  have hint'_open : IsOpen int' := by
    rw [isOpen_iff_mem_nhds]; rintro x ((hB | hT) | hS)
    · let A : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1} ∩
        ({z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 1} ∩
          ⋂ j : Fin g, {z : Euc4 | punctureRadius g < ‖(euc4ToEuc2Prod z).1 - punctureCenter g j‖})
      have hAo : IsOpen A :=
        (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
          ((isOpen_lt euc4SndCLM.continuous.norm continuous_const).inter
            (isOpen_iInter_of_finite fun j =>
              isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm))
      have hAeq : A = handleToEuc4 '' (handleInterior ∩
          {p : StandardHandle | ∀ j : Fin g, punctureRadius g < ‖(p.1 : Euc2) - punctureCenter g j‖}) := by
        ext z; constructor
        · intro hz
          have hj : ∀ j : Fin g, punctureRadius g < ‖(euc4ToEuc2Prod z).1 - punctureCenter g j‖ :=
            fun j => mem_iInter.mp hz.2.2 j
          exact ⟨(⟨_, mem_closedBall_zero_iff.mpr hz.1.le⟩, ⟨_, mem_closedBall_zero_iff.mpr hz.2.1.le⟩),
            ⟨⟨mem_ball_zero_iff.mpr hz.1, mem_ball_zero_iff.mpr hz.2.1⟩, hj⟩,
            euc2ProdToEuc4_euc4ToEuc2Prod z⟩
        · rintro ⟨p, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
          exact ⟨by simpa [handleToEuc4] using mem_ball_zero_iff.mp h1,
            by simpa [handleToEuc4] using mem_ball_zero_iff.mp h2,
            mem_iInter.mpr fun j => by simpa [handleToEuc4] using h3 j⟩
      rw [← hAeq] at hB
      exact Filter.mem_of_superset
        ((isOpen_image_of_immersion_tb hdom'_o hbase_cd' hbase_bij' hAo
          (hAeq ▸ (image_mono fun _ hp => fun j => (hp.2 j).le).trans hsub_dom')).mem_nhds hB)
        (hAeq ▸ subset_union_left.trans subset_union_left)
    · rcases mem_iUnion.mp hT with ⟨j, hj⟩
      have hTs : modelPuncturedTorus4DInt ⊆ S.torusOpenDom j := by
        rintro _ ⟨⟨q, v⟩, ⟨h1, _⟩, rfl⟩
        exact S.torus_subset_dom j ⟨(q, v), ⟨le_of_lt (show (1 / 16 : ℝ) < _ from h1), mem_univ _⟩, rfl⟩
      exact Filter.mem_of_superset
        ((isOpen_image_of_immersion_tb (S.isOpen_torusOpenDom j) (S.contMDiffOn_torusMap j)
          (S.bij_fderiv_torusMap j) isOpen_modelPuncturedTorus4DInt_tb hTs).mem_nhds hj)
        (fun _ hy => Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hy⟩)))
    · have : CompactSpace StandardHandle := inferInstance
      let K_out_dom : Set StandardHandle := {p : StandardHandle | 1 / 2 ≤ ‖(p.1 : Euc2)‖}
      have hKout_sub : K_out_dom ⊆ puncturedDiscBase g hg := fun p hp =>
        outerAnnulus_subset_puncturedDiscBase g hg
          (show (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖ by have hp' : 1 / 2 ≤ ‖(p.1 : Euc2)‖ := hp; linarith)
      let K_out : Set M := S.baseMap '' (handleToEuc4 '' K_out_dom)
      have hKout_cl : IsClosed K_out :=
        (((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
          isEmbedding_handleToEuc4.continuous).image_of_continuousOn
            (S.contMDiffOn_baseMap.continuousOn.mono ((image_mono hKout_sub).trans S.base_subset_dom))).isClosed
      have hx_in : x ∈ S.toThickened.intSet \ K_out := by
        refine ⟨hint'_sub_S (Or.inr hS), ?_⟩
        rcases mem_iUnion.mp hS with ⟨j, _, ⟨p, ⟨hps, _⟩, rfl⟩, rfl⟩
        rintro ⟨_, ⟨q, hq, rfl⟩, hEq⟩
        change S.baseMap (handleToEuc4 q) = S.baseMap (G (handleToEuc4 p)) at hEq
        rw [hseam_id j p hps] at hEq
        have hqp := isEmbedding_handleToEuc4.injective
          (S.injOn_base ⟨q, hKout_sub hq, rfl⟩
            ⟨p, punctureSeam_subset_puncturedDiscBase hg j hps, rfl⟩ hEq)
        have hlt := punctureBall_norm_lt_quarter hg j (le_of_eq hps)
        rw [← hqp] at hlt; linarith [show 1 / 2 ≤ ‖(q.1 : Euc2)‖ from hq]
      refine Filter.mem_of_superset ((S.toThickened.isOpen_intSet.sdiff hKout_cl).mem_nhds hx_in) ?_
      rintro y ⟨hyS, hyN⟩
      rw [S.intSet_eq] at hyS
      rcases hyS with (⟨_, ⟨q, hq, rfl⟩, rfl⟩ | hT) | hSm
      · have hqlt : ‖(q.1 : Euc2)‖ ≤ 1 / 2 := (not_le.mp fun hge => hyN ⟨_, ⟨q, hge, rfl⟩, rfl⟩).le
        exact Or.inl (Or.inl ⟨handleToEuc4 q, ⟨q, hq, rfl⟩,
          congrArg S.baseMap (hG_in _ (by simpa [handleToEuc4] using hqlt))⟩)
      · exact Or.inl (Or.inr hT)
      · rcases mem_iUnion.mp hSm with ⟨j, _, ⟨q, ⟨hqs, hqv⟩, rfl⟩, rfl⟩
        exact Or.inr (mem_iUnion.mpr ⟨j, handleToEuc4 q, ⟨q, ⟨hqs, hqv⟩, rfl⟩,
          congrArg S.baseMap (hseam_id j q hqs)⟩)
  have hcore_eq :
      baseMap' '' (handleToEuc4 '' (puncturedDiscBase g hg ∩ {p : StandardHandle | (p.2 : Euc2) = 0})) ∪
        ⋃ j : Fin g, S.torusMap j '' modelPuncturedTorusCore = S.toThickened.coreSurface := by
    rw [S.coreSurface_eq]; congr 1; ext y; constructor
    · rintro ⟨_, ⟨p, ⟨hp, hp0⟩, rfl⟩, rfl⟩
      have hp0' : (p.2 : Euc2) = 0 := hp0
      exact ⟨handleToEuc4 p, ⟨p, ⟨hp, hp0⟩, rfl⟩,
        congrArg S.baseMap (hG_idv _ (by
          rw [show (euc4ToEuc2Prod (handleToEuc4 p)).2 = (p.2 : Euc2) by simp [handleToEuc4], hp0', norm_zero]; exact ha0)).symm⟩
    · rintro ⟨_, ⟨p, ⟨hp, hp0⟩, rfl⟩, rfl⟩
      have hp0' : (p.2 : Euc2) = 0 := hp0
      exact ⟨handleToEuc4 p, ⟨p, ⟨hp, hp0⟩, rfl⟩,
        congrArg S.baseMap (hG_idv _ (by
          rw [show (euc4ToEuc2Prod (handleToEuc4 p)).2 = (p.2 : Euc2) by simp [handleToEuc4], hp0', norm_zero]; exact ha0))⟩
  let T' : ThickenedSurface4D b' :=
    { genus := g
      thickening := thick'
      isCompact_thickening :=
        ((((isCompact_puncturedDiscBase g hg).image isEmbedding_handleToEuc4.continuous).image_of_continuousOn
          (hbase_cd'.continuousOn.mono hsub_dom')).union
          (isCompact_iUnion fun j => isCompact_modelPuncturedTorus4D_tb.image_of_continuousOn
            ((S.contMDiffOn_torusMap j).continuousOn.mono (S.torus_subset_dom j))))
      disjoint_K := S.toThickened.disjoint_K.mono_left hthick'_sub
      bdry_subset := by
        rintro _ ⟨p, rfl⟩; left
        exact ⟨handleToEuc4 p.1, ⟨p.1, outerAnnulus_subset_puncturedDiscBase g hg (by
          change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num), rfl⟩,
          hagrees_b' p⟩
      intSet := int'
      isOpen_intSet := hint'_open
      intSet_subset := by
        rintro y ((⟨_, ⟨p, ⟨_, hpp⟩, rfl⟩, rfl⟩ | hT) | hSm)
        · exact Or.inl ⟨handleToEuc4 p, ⟨p, fun j => (hpp j).le, rfl⟩, rfl⟩
        · rcases mem_iUnion.mp hT with ⟨j, _, ⟨⟨q, v⟩, ⟨h1, _⟩, rfl⟩, rfl⟩
          exact Or.inr (mem_iUnion.mpr ⟨j, _, ⟨(q, v),
            ⟨le_of_lt (show (1 / 16 : ℝ) < _ from h1), mem_univ _⟩, rfl⟩, rfl⟩)
        · rcases mem_iUnion.mp hSm with ⟨j, _, ⟨p, ⟨hps, _⟩, rfl⟩, rfl⟩
          exact Or.inl ⟨handleToEuc4 p, ⟨p, punctureSeam_subset_puncturedDiscBase hg j hps, rfl⟩, rfl⟩
      coreSurface := S.toThickened.coreSurface
      isCompact_coreSurface := S.toThickened.isCompact_coreSurface
      coreSurface_subset := by
        rw [← hcore_eq]
        rintro y (⟨_, ⟨p, ⟨hp, _⟩, rfl⟩, rfl⟩ | hT)
        · exact Or.inl ⟨handleToEuc4 p, ⟨p, hp, rfl⟩, rfl⟩
        · rcases mem_iUnion.mp hT with ⟨j, _, ⟨q, hq, rfl⟩, rfl⟩
          exact Or.inr (mem_iUnion.mpr ⟨j, _, ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, mem_univ _⟩, rfl⟩, rfl⟩)
      isSmooth2DTrace_core := S.toThickened.isSmooth2DTrace_core
      core_bdry_subset := by
        rintro y ⟨θ, -, hθ⟩
        have h0 : mapAtt ⟨(boundaryS1ToD2 θ, ⟨0, mem_closedBall_self zero_le_one⟩), θ.2⟩ =
            ⟨(boundaryS1ToD2 θ, ⟨0, mem_closedBall_self zero_le_one⟩), θ.2⟩ :=
          Subtype.ext (Prod.ext rfl (Subtype.ext hφ0))
        exact S.toThickened.core_bdry_subset ⟨θ, mem_univ _, by
          change b.map _ = y; rw [← h0]; exact hθ⟩
      basisA := S.toThickened.basisA
      basisB := S.toThickened.basisB
      basisA_subset := fun j y hy => Or.inr (mem_iUnion.mpr ⟨j, (S.basisA_subset_bdry j hy).1⟩)
      basisB_subset := fun j y hy => Or.inr (mem_iUnion.mpr ⟨j, (S.basisB_subset_bdry j hy).1⟩)
      basis_pairwiseDisjoint := S.toThickened.basis_pairwiseDisjoint }
  let S' : SmoothModelSurfaceStage4D b' :=
    { toThickened := T'
      genus_pos := hg
      baseMap := baseMap'
      baseOpenDom := baseOpenDom'
      isOpen_baseOpenDom := hdom'_o
      contMDiffOn_baseMap := hbase_cd'
      bij_fderiv_baseMap := hbase_bij'
      base_subset_dom := hsub_dom'
      injOn_base := hbase_inj'
      agrees_b := hagrees_b'
      torusMap := S.torusMap
      torusOpenDom := S.torusOpenDom
      isOpen_torusOpenDom := S.isOpen_torusOpenDom
      contMDiffOn_torusMap := S.contMDiffOn_torusMap
      bij_fderiv_torusMap := S.bij_fderiv_torusMap
      torus_subset_dom := S.torus_subset_dom
      injOn_torus := S.injOn_torus
      torus_pw_disjoint := S.torus_pw_disjoint
      seamParam := S.seamParam
      seam_glue := hseam_glue'
      base_inter_torus := hbase_inter_tor'
      thickening_eq := rfl
      intSet_eq := rfl
      coreSurface_eq := hcore_eq.symm
      basisA_subset_bdry := fun j => sdiff_subset_sdiff Subset.rfl hint'_sub_S |> (S.basisA_subset_bdry j).trans
      basisB_subset_bdry := fun j => sdiff_subset_sdiff Subset.rfl hint'_sub_S |> (S.basisB_subset_bdry j).trans
      basisA_eq := S.basisA_eq
      basisB_eq := S.basisB_eq }
  refine ⟨b', S', rfl, fun _ _ => ⟨rfl, rfl⟩, ?_, hthick'_sub, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨mapAtt p, hφ_le_ρ p.1.2.1 (mem_closedBall_zero_iff.mp p.1.2.2), rfl⟩
  · apply Subset.antisymm
    · rintro y ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hT, ⟨q, hq⟩⟩
      · have hqp : mapH p = q.1 := isEmbedding_handleToEuc4.injective
          (S.injOn_base ⟨mapH p, hp, rfl⟩
            ⟨q.1, outerAnnulus_subset_puncturedDiscBase g hg (by
              change (1 / 4 : ℝ) ≤ ‖(q.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num), rfl⟩
            ((congrArg S.baseMap (hG_H p).symm).trans (hq.symm.trans (S.agrees_b q).symm)))
        have hp1 : p.1.1 ∈ BoundaryS1 := by
          change (mapH p).1.1 ∈ BoundaryS1; rw [hqp]; exact q.2
        exact ⟨⟨p, hp1⟩, (hagrees_b' ⟨p, hp1⟩).symm⟩
      · rcases mem_iUnion.mp hT with ⟨j, hj⟩
        exact (disjoint_left.mp (S.torus_disjoint_bdry j) hj ⟨q, hq⟩).elim
    · exact subset_inter T'.bdry_subset (by rw [show b'.map = b.map ∘ mapAtt from rfl, range_comp]; exact image_subset_range _ _)
  · let U_a : Set complexTwoSpace := {p : complexTwoSpace | ‖p.2‖ < a}
    have hUa_o : IsOpen U_a := isOpen_lt continuous_snd.norm continuous_const
    have hatt_Ua : attachingCircle ⊆ U_a := fun p hp => by
      simp [U_a, (attachingCircle_iff.mp hp).2, ha0]
    refine Filter.eventually_of_mem (hUa_o.mem_nhdsSet.mpr hatt_Ua) fun p hp => ?_
    change S.baseMap (G (complexTwoToEuc4CLE_A8 p)) = S.baseMap (complexTwoToEuc4CLE_A8 p)
    have hpa : ‖p.2‖ < a := hp
    congr 1; exact hG_idv _ (by
      simpa [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8_norm] using hpa)
  · intro p _
    exact ⟨handleToEuc4 (mapH p), ⟨mapH p, ⟨rfl, by simpa [mapH, handleToEuc4] using hG_norm_v (handleToEuc4 p)⟩, rfl⟩,
      congrArg S.baseMap (hG_H p).symm⟩
  · intro p hp
    have hGe := hG_out (handleToEuc4 p) (by simpa [handleToEuc4] using hp)
    let q : StandardHandle := (p.1, ⟨φ p.2.1, mem_closedBall_zero_iff.mpr ((hφ_le_norm _).trans (mem_closedBall_zero_iff.mp p.2.2))⟩)
    exact ⟨handleToEuc4 q, ⟨q, ⟨hp, hφ_le_ρ p.2.1 (mem_closedBall_zero_iff.mp p.2.2)⟩, rfl⟩,
      congrArg S.baseMap (by simpa [q, handleToEuc4] using hGe.symm)⟩

/-! ## Section 5 — Complete Exact-Collar Height-2 Grope Thinning Off Closed Sets -/

private lemma ft03c1_discSelfInterSignSum_eq_of_coreMap
    {orient : SmoothOrientation4D M} {K₁ K₂ : Set M}
    {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    {f₁ : CInfFramedDisc b₁} {f₂ : CInfFramedDisc b₂}
    (h : discCoreMap4D f₁ = discCoreMap4D f₂) :
    discSelfInterSignSum orient f₁ = discSelfInterSignSum orient f₂ := by
  unfold discSelfInterSignSum selfInterSignSum4D
  have hfun : (fun x => f₁.extMap (euc2ProdToEuc4 (x, 0))) =
      (fun x => f₂.extMap (euc2ProdToEuc4 (x, 0))) := h
  dsimp only; rw [hfun]

private lemma ft03c1_castGrope_props {K_obs : Set M}
    {b₁ b₂ : FramedDiskBoundary M K_obs} {h : ℕ}
    (hb : b₁ = b₂) (G : SmoothModelGrope4D b₁ h) :
    (hb ▸ G : SmoothModelGrope4D b₂ h).bodyCarrier = G.bodyCarrier ∧
    (hb ▸ G : SmoothModelGrope4D b₂ h).capsCarrier = G.capsCarrier ∧
    (hb ▸ G : SmoothModelGrope4D b₂ h).openCapsCarrier = G.openCapsCarrier ∧
    ∃ e : GropeLeafCapIndex (hb ▸ G : SmoothModelGrope4D b₂ h) ≃ GropeLeafCapIndex G,
      ∀ i,
        range (gropeLeafCap (hb ▸ G : SmoothModelGrope4D b₂ h) i).disc.framing =
          range (gropeLeafCap G (e i)).disc.framing ∧
        (gropeLeafCap (hb ▸ G : SmoothModelGrope4D b₂ h) i).disc.framing ''
          {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
          (gropeLeafCap G (e i)).disc.framing ''
          {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
        discCoreMap4D (gropeLeafCap (hb ▸ G : SmoothModelGrope4D b₂ h) i).disc =
          discCoreMap4D (gropeLeafCap G (e i)).disc ∧
        (∀ u, (gropeLeafCap (hb ▸ G : SmoothModelGrope4D b₂ h) i).disc.core u =
          (gropeLeafCap G (e i)).disc.core u) := by
  subst hb
  exact ⟨rfl, rfl, rfl, Equiv.refl _, fun _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩⟩

private lemma ft03c1_thin_height1_grope {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (H : SmoothModelGrope4D b 1)
    (rA rB : Fin H.stage.toThickened.genus → ℝ)
    (hrA0 : ∀ j, 0 < rA j) (hrA1 : ∀ j, rA j < 1)
    (hrB0 : ∀ j, 0 < rB j) (hrB1 : ∀ j, rB j < 1)
    {A_cl : Set M} (hAcl : IsClosed A_cl)
    (hCA : ∀ j, Disjoint (range (H.childA j).disc.core) A_cl ∧
      Disjoint ((H.childA j).disc.framing '' {p : StandardHandle | rA j ≤ ‖(p.1 : Euc2)‖}) A_cl)
    (hCB : ∀ j, Disjoint (range (H.childB j).disc.core) A_cl ∧
      Disjoint ((H.childB j).disc.framing '' {p : StandardHandle | rB j ≤ ‖(p.1 : Euc2)‖}) A_cl) :
    ∃ H' : SmoothModelGrope4D b 1,
      H'.bodyCarrier = H.bodyCarrier ∧
      H'.capsCarrier ⊆ H.capsCarrier ∧
      H'.openCapsCarrier ⊆ H.openCapsCarrier ∧
      Disjoint H'.capsCarrier A_cl ∧
      ∃ e : GropeLeafCapIndex H' ≃ GropeLeafCapIndex H,
        ∀ i,
          range (gropeLeafCap H' i).disc.framing ⊆ range (gropeLeafCap H (e i)).disc.framing ∧
          (gropeLeafCap H' i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
            (gropeLeafCap H (e i)).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
          discCoreMap4D (gropeLeafCap H' i).disc = discCoreMap4D (gropeLeafCap H (e i)).disc ∧
          (∀ u, (gropeLeafCap H' i).disc.core u = (gropeLeafCap H (e i)).disc.core u) := by
  classical
  have hA := fun j => p1bStep3_smoothCap_thinInterior_avoid_closed (H.childA j) (hrA0 j) (hrA1 j)
    hAcl (hCA j).1 (hCA j).2
  have hB := fun j => p1bStep3_smoothCap_thinInterior_avoid_closed (H.childB j) (hrB0 j) (hrB1 j)
    hAcl (hCB j).1 (hCB j).2
  choose cA hcA_rng hcA_open hcA_cmap hcA_core hcA_disj using hA
  choose cB hcB_rng hcB_open hcB_cmap hcB_core hcB_disj using hB
  let H' : SmoothModelGrope4D b 1 :=
    { stage := H.stage
      childA := cA
      childB := cB
      childA_inter_stage := H.childA_inter_stage
      childB_inter_stage := H.childB_inter_stage
      child_body_pw := H.child_body_pw
      child_openCaps_disj_body := fun x => by
        cases x with
        | inl j => exact (H.child_openCaps_disj_body (Sum.inl j)).mono_left (hcA_open j)
        | inr j => exact (H.child_openCaps_disj_body (Sum.inr j)).mono_left (hcB_open j) }
  refine ⟨H', rfl,
    union_subset_union (iUnion_mono hcA_rng) (iUnion_mono hcB_rng),
    union_subset_union (iUnion_mono hcA_open) (iUnion_mono hcB_open),
    Disjoint.union_left (disjoint_iUnion_left.mpr hcA_disj) (disjoint_iUnion_left.mpr hcB_disj),
    Equiv.refl _, ?_⟩
  rintro ⟨j, (⟨⟩ | ⟨⟩)⟩
  · exact ⟨hcA_rng j, hcA_open j, hcA_cmap j, hcA_core j⟩
  · exact ⟨hcB_rng j, hcB_open j, hcB_cmap j, hcB_core j⟩

/-- **Thin Any `P1BStep3OutletHeight2Grope` Off Any Closed Set Avoiding `Z_G(G, r_L)`
(`p1bStep3_outletHeight2Grope_thin_avoid_closed`)**:
Leaves every torus handle, every Stage-2 body, every leaf core, and the exact `𝓝ˢ attachingCircle`
collar germ untouched; shrinks only Stage-1 outer boundary normal fibers (`{3/4 ≤ ‖u‖}`) and
leaf cap interior normal fibers (`{‖u‖ ≤ r_L i}`)! -/
theorem p1bStep3_outletHeight2Grope_thin_avoid_closed
    {orient : SmoothOrientation4D M} {K_obs : Set M} {g : FramedCircle} {Φ : complexTwoSpace → M}
    (G : P1BStep3OutletHeight2Grope orient K_obs g Φ)
    (r_L : GropeLeafCapIndex G.grope → ℝ)
    (hr0 : ∀ i, 0 < r_L i) (hr1 : ∀ i, r_L i < 1)
    {A_cl : Set M} (hAcl : IsClosed A_cl)
    (hDisj : Disjoint (p1bStep3_height2Grope_guardSet G r_L) A_cl) :
    ∃ G' : P1BStep3OutletHeight2Grope orient K_obs g Φ,
      G'.grope.carrier ⊆ G.grope.carrier ∧
      G'.grope.carrier \ range G'.b.map ⊆ G.grope.carrier \ range G.b.map ∧
      Disjoint G'.grope.carrier A_cl := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
  let S₁ := G.grope.stage
  -- 1. Choose `ρ_b ∈ (0, 1]` so `S₁.baseMap '' {3/4 ≤ ‖u‖, ‖v‖ ≤ ρ_b}` avoids `A_cl`:
  let K_b0 : Set Euc4 := handleToEuc4 '' {p : StandardHandle | 3 / 4 ≤ ‖(p.1 : Euc2)‖ ∧ (p.2 : Euc2) = 0}
  have hKb0_cpt : IsCompact K_b0 :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
      (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)).isCompact.image
      isEmbedding_handleToEuc4.continuous
  have hKb0_sub : K_b0 ⊆ S₁.baseOpenDom ∩ S₁.baseMap ⁻¹' A_clᶜ := by
    rintro _ ⟨p, ⟨hge, hp0⟩, rfl⟩
    refine ⟨S₁.base_subset_dom ⟨p, outerAnnulus_subset_puncturedDiscBase _ S₁.genus_pos
        (show (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖ by linarith), rfl⟩,
      disjoint_left.mp hDisj (Or.inr ⟨_, ⟨p, ⟨hge, hp0⟩, rfl⟩, rfl⟩)⟩
  obtain ⟨r_b, hrb0, hrb_sub⟩ := hKb0_cpt.exists_thickening_subset_open
    (S₁.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage S₁.isOpen_baseOpenDom hAcl.isOpen_compl) hKb0_sub
  let ρ_b : ℝ := min 1 (r_b / 2)
  have hρb0 : 0 < ρ_b := lt_min zero_lt_one (half_pos hrb0)
  have hρb1 : ρ_b ≤ 1 := min_le_left _ _
  obtain ⟨b', S₁', hgen_eq, hbas_eq, _, hS1'_sub, hS1'_inter_b, hS1'_germ, hS1'_in, hS1'_out, htor_eq⟩ :=
    p1bStep3_surfaceStage_contractOuterBdyNormal S₁ hρb0 hρb1
  have hpunc_eq : ∀ (g₁ g₂ : ℕ) (hg : g₁ = g₂) (j : Fin g₂),
      punctureRadius g₂ = punctureRadius g₁ ∧ punctureCenter g₂ j = punctureCenter g₁ ⟨j.1, hg.symm ▸ j.2⟩ := by
    rintro _ _ rfl _; exact ⟨rfl, rfl⟩
  have hS1'_disj_A : Disjoint S₁'.toThickened.thickening A_cl := by
    rw [S₁'.thickening_eq, disjoint_left]; rintro y (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hT) hA
    · by_cases hle : ‖(p.1 : Euc2)‖ ≤ 3 / 4
      · obtain ⟨_, ⟨q, ⟨hq1, _⟩, rfl⟩, hEq⟩ := hS1'_in p hle
        rw [← hEq] at hA
        have hqp : q ∈ puncturedDiscBase _ S₁.genus_pos := fun j => by
          have ⟨hpr, hpc⟩ := hpunc_eq _ _ hgen_eq j
          have := hp ⟨j.1, hgen_eq.symm ▸ j.2⟩
          change punctureRadius _ ≤ ‖q.1.1 - punctureCenter _ j‖
          rw [hq1, hpr, hpc]; exact this
        exact disjoint_left.mp hDisj
          (Or.inl (Or.inr ⟨_, ⟨q, ⟨hqp, by change ‖q.1.1‖ ≤ _; rw [hq1]; exact hle⟩, rfl⟩, rfl⟩)) hA
      · push Not at hle
        obtain ⟨_, ⟨q, ⟨hqge, hqv⟩, rfl⟩, hEq⟩ := hS1'_out p hle.le
        rw [← hEq] at hA
        let q0 : StandardHandle := (q.1, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hdist : dist (handleToEuc4 q) (handleToEuc4 q0) < r_b := by
          rw [dist_eq_norm]
          have hsq : ‖handleToEuc4 q - handleToEuc4 q0‖ ^ 2 = ‖(q.2 : Euc2)‖ ^ 2 := by
            rw [ft03c1_euc4_sub_norm_sq]; simp [handleToEuc4, q0]
          nlinarith [norm_nonneg (handleToEuc4 q - handleToEuc4 q0), norm_nonneg (q.2 : Euc2),
            hqv.trans (min_le_right (1 : ℝ) (r_b / 2)), hrb0]
        exact (hrb_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨q0, ⟨hqge, rfl⟩, rfl⟩, hdist⟩)).2 hA
    · rcases mem_iUnion.mp hT with ⟨j₁, z, hz, rfl⟩
      rw [htor_eq hgen_eq j₁] at hA
      exact disjoint_left.mp hDisj
        (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j₁.1, hgen_eq ▸ j₁.2⟩, z, hz, rfl⟩)))) hA
  -- 2. Thin every leaf cap inside every Stage-2 child grope (keeping all Stage-2 bodies identical):
  have hleaf_disj_core : ∀ i : GropeLeafCapIndex G.grope,
      Disjoint (range (gropeLeafCap G.grope i).disc.core) A_cl := fun i =>
    hDisj.mono_left fun _ hy => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨i, hy⟩)))))
  have hleaf_disj_col : ∀ i : GropeLeafCapIndex G.grope,
      Disjoint ((gropeLeafCap G.grope i).disc.framing '' {p : StandardHandle | r_L i ≤ ‖(p.1 : Euc2)‖}) A_cl := fun i =>
    hDisj.mono_left fun _ hy => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, hy⟩)))))
  have hthinA := fun j₁ : Fin S₁.toThickened.genus =>
    ft03c1_thin_height1_grope (G.grope.childA j₁)
      (fun j₂ => r_L ⟨j₁, Sum.inl ⟨j₂, Sum.inl ()⟩⟩)
      (fun j₂ => r_L ⟨j₁, Sum.inl ⟨j₂, Sum.inr ()⟩⟩)
      (fun j₂ => hr0 ⟨j₁, Sum.inl ⟨j₂, Sum.inl ()⟩⟩)
      (fun j₂ => hr1 ⟨j₁, Sum.inl ⟨j₂, Sum.inl ()⟩⟩)
      (fun j₂ => hr0 ⟨j₁, Sum.inl ⟨j₂, Sum.inr ()⟩⟩)
      (fun j₂ => hr1 ⟨j₁, Sum.inl ⟨j₂, Sum.inr ()⟩⟩)
      hAcl
      (fun j₂ => ⟨hleaf_disj_core ⟨j₁, Sum.inl ⟨j₂, Sum.inl ()⟩⟩,
        hleaf_disj_col ⟨j₁, Sum.inl ⟨j₂, Sum.inl ()⟩⟩⟩)
      (fun j₂ => ⟨hleaf_disj_core ⟨j₁, Sum.inl ⟨j₂, Sum.inr ()⟩⟩,
        hleaf_disj_col ⟨j₁, Sum.inl ⟨j₂, Sum.inr ()⟩⟩⟩)
  have hthinB := fun j₁ : Fin S₁.toThickened.genus =>
    ft03c1_thin_height1_grope (G.grope.childB j₁)
      (fun j₂ => r_L ⟨j₁, Sum.inr ⟨j₂, Sum.inl ()⟩⟩)
      (fun j₂ => r_L ⟨j₁, Sum.inr ⟨j₂, Sum.inr ()⟩⟩)
      (fun j₂ => hr0 ⟨j₁, Sum.inr ⟨j₂, Sum.inl ()⟩⟩)
      (fun j₂ => hr1 ⟨j₁, Sum.inr ⟨j₂, Sum.inl ()⟩⟩)
      (fun j₂ => hr0 ⟨j₁, Sum.inr ⟨j₂, Sum.inr ()⟩⟩)
      (fun j₂ => hr1 ⟨j₁, Sum.inr ⟨j₂, Sum.inr ()⟩⟩)
      hAcl
      (fun j₂ => ⟨hleaf_disj_core ⟨j₁, Sum.inr ⟨j₂, Sum.inl ()⟩⟩,
        hleaf_disj_col ⟨j₁, Sum.inr ⟨j₂, Sum.inl ()⟩⟩⟩)
      (fun j₂ => ⟨hleaf_disj_core ⟨j₁, Sum.inr ⟨j₂, Sum.inr ()⟩⟩,
        hleaf_disj_col ⟨j₁, Sum.inr ⟨j₂, Sum.inr ()⟩⟩⟩)
  choose cA0 hcA0_body hcA0_caps hcA0_open hcA0_disj eA0 heA0 using hthinA
  choose cB0 hcB0_body hcB0_caps hcB0_open hcB0_disj eB0 heB0 using hthinB
  let idx (j₁ : Fin S₁'.toThickened.genus) : Fin S₁.toThickened.genus := ⟨j₁.1, hgen_eq ▸ j₁.2⟩
  let idxEquiv : Fin S₁'.toThickened.genus ≃ Fin S₁.toThickened.genus :=
    { toFun := idx
      invFun := fun j => ⟨j.1, hgen_eq.symm ▸ j.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let cA (j₁ : Fin S₁'.toThickened.genus) : SmoothModelGrope4D (S₁'.toThickened.basisA j₁) 1 :=
    (hbas_eq hgen_eq j₁).1.symm ▸ cA0 (idx j₁)
  let cB (j₁ : Fin S₁'.toThickened.genus) : SmoothModelGrope4D (S₁'.toThickened.basisB j₁) 1 :=
    (hbas_eq hgen_eq j₁).2.symm ▸ cB0 (idx j₁)
  have hcA_cast := fun j₁ => ft03c1_castGrope_props (hbas_eq hgen_eq j₁).1.symm (cA0 (idx j₁))
  have hcB_cast := fun j₁ => ft03c1_castGrope_props (hbas_eq hgen_eq j₁).2.symm (cB0 (idx j₁))
  have hcA_body (j₁) : SmoothModelGrope4D.bodyCarrier (cA j₁) =
      SmoothModelGrope4D.bodyCarrier (G.grope.childA (idx j₁)) :=
    (hcA_cast j₁).1.trans (hcA0_body (idx j₁))
  have hcB_body (j₁) : SmoothModelGrope4D.bodyCarrier (cB j₁) =
      SmoothModelGrope4D.bodyCarrier (G.grope.childB (idx j₁)) :=
    (hcB_cast j₁).1.trans (hcB0_body (idx j₁))
  have hcA_caps (j₁) : SmoothModelGrope4D.capsCarrier (cA j₁) ⊆
      SmoothModelGrope4D.capsCarrier (G.grope.childA (idx j₁)) :=
    (Eq.subset (hcA_cast j₁).2.1).trans (hcA0_caps (idx j₁))
  have hcB_caps (j₁) : SmoothModelGrope4D.capsCarrier (cB j₁) ⊆
      SmoothModelGrope4D.capsCarrier (G.grope.childB (idx j₁)) :=
    (Eq.subset (hcB_cast j₁).2.1).trans (hcB0_caps (idx j₁))
  have hcA_open (j₁) : SmoothModelGrope4D.openCapsCarrier (cA j₁) ⊆
      SmoothModelGrope4D.openCapsCarrier (G.grope.childA (idx j₁)) :=
    (Eq.subset (hcA_cast j₁).2.2.1).trans (hcA0_open (idx j₁))
  have hcB_open (j₁) : SmoothModelGrope4D.openCapsCarrier (cB j₁) ⊆
      SmoothModelGrope4D.openCapsCarrier (G.grope.childB (idx j₁)) :=
    (Eq.subset (hcB_cast j₁).2.2.1).trans (hcB0_open (idx j₁))
  have hbody_sub :
      (S₁'.toThickened.thickening ∪ (⋃ j₁, SmoothModelGrope4D.bodyCarrier (cA j₁)) ∪
        (⋃ j₁, SmoothModelGrope4D.bodyCarrier (cB j₁))) ⊆
        G.grope.bodyCarrier := by
    refine union_subset (union_subset (hS1'_sub.trans (subset_union_left.trans subset_union_left)) ?_) ?_
    · exact iUnion_subset fun j₁ => by
        rw [hcA_body j₁]
        exact (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G.grope.childA l)) (idx j₁)).trans
          (subset_union_right.trans subset_union_left)
    · exact iUnion_subset fun j₁ => by
        rw [hcB_body j₁]
        exact (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G.grope.childB l)) (idx j₁)).trans
          subset_union_right
  -- 3. Assemble thinned `SmoothModelGrope4D b' 2`:
  let grope' : SmoothModelGrope4D b' 2 :=
    { stage := S₁'
      childA := cA
      childB := cB
      childA_inter_stage := fun j₁ => by
        apply Subset.antisymm
        · calc SmoothModelGrope4D.bodyCarrier (cA j₁) ∩ S₁'.toThickened.thickening
              ⊆ SmoothModelGrope4D.bodyCarrier (G.grope.childA (idx j₁)) ∩ S₁.toThickened.thickening := by
                rw [hcA_body j₁]; exact inter_subset_inter Subset.rfl hS1'_sub
            _ = range (S₁.toThickened.basisA (idx j₁)).map := G.grope.childA_inter_stage (idx j₁)
            _ = range (S₁'.toThickened.basisA j₁).map := by rw [(hbas_eq hgen_eq j₁).1]
        · exact subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (cA j₁)) (S₁'.toThickened.basisA_subset j₁)
      childB_inter_stage := fun j₁ => by
        apply Subset.antisymm
        · calc SmoothModelGrope4D.bodyCarrier (cB j₁) ∩ S₁'.toThickened.thickening
              ⊆ SmoothModelGrope4D.bodyCarrier (G.grope.childB (idx j₁)) ∩ S₁.toThickened.thickening := by
                rw [hcB_body j₁]; exact inter_subset_inter Subset.rfl hS1'_sub
            _ = range (S₁.toThickened.basisB (idx j₁)).map := G.grope.childB_inter_stage (idx j₁)
            _ = range (S₁'.toThickened.basisB j₁).map := by rw [(hbas_eq hgen_eq j₁).2]
        · exact subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (cB j₁)) (S₁'.toThickened.basisB_subset j₁)
      child_body_pw := fun x y hxy => by
        let f : Fin S₁'.toThickened.genus ⊕ Fin S₁'.toThickened.genus →
            Fin S₁.toThickened.genus ⊕ Fin S₁.toThickened.genus :=
          Sum.map idx idx
        have hfinj : Injective f := Sum.map_injective.mpr ⟨idxEquiv.injective, idxEquiv.injective⟩
        have hpw := G.grope.child_body_pw (hfinj.ne hxy)
        cases x <;> cases y <;> simpa [f, hcA_body, hcB_body] using hpw
      child_openCaps_disj_body := fun x => by
        cases x with
        | inl j₁ => exact (G.grope.child_openCaps_disj_body (Sum.inl (idx j₁))).mono (hcA_open j₁) hbody_sub
        | inr j₁ => exact (G.grope.child_openCaps_disj_body (Sum.inr (idx j₁))).mono (hcB_open j₁) hbody_sub }
  -- 4. Build leaf-index equivalence `eLeaf : GropeLeafCapIndex grope' ≃ GropeLeafCapIndex G.grope`:
  choose eAc heAc using fun j₁ => (hcA_cast j₁).2.2.2
  choose eBc heBc using fun j₁ => (hcB_cast j₁).2.2.2
  let eLeaf : GropeLeafCapIndex grope' ≃ GropeLeafCapIndex G.grope :=
    Equiv.sigmaCongr idxEquiv fun j₁ =>
      Equiv.sumCongr ((eAc j₁).trans (eA0 (idx j₁))) ((eBc j₁).trans (eB0 (idx j₁)))
  have heLeaf_props (i : GropeLeafCapIndex grope') :
      range (gropeLeafCap grope' i).disc.framing ⊆ range (gropeLeafCap G.grope (eLeaf i)).disc.framing ∧
      (gropeLeafCap grope' i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (gropeLeafCap G.grope (eLeaf i)).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      discCoreMap4D (gropeLeafCap grope' i).disc = discCoreMap4D (gropeLeafCap G.grope (eLeaf i)).disc ∧
      (∀ u, (gropeLeafCap grope' i).disc.core u = (gropeLeafCap G.grope (eLeaf i)).disc.core u) := by
    rcases i with ⟨j₁, ia | ib⟩
    · have h1 := heAc j₁ ia
      have h2 := heA0 (idx j₁) (eAc j₁ ia)
      exact ⟨(Eq.subset h1.1).trans h2.1, (Eq.subset h1.2.1).trans h2.2.1,
        h1.2.2.1.trans h2.2.2.1, fun u => (h1.2.2.2 u).trans (h2.2.2.2 u)⟩
    · have h1 := heBc j₁ ib
      have h2 := heB0 (idx j₁) (eBc j₁ ib)
      exact ⟨(Eq.subset h1.1).trans h2.1, (Eq.subset h1.2.1).trans h2.2.1,
        h1.2.2.1.trans h2.2.2.1, fun u => (h1.2.2.2 u).trans (h2.2.2.2 u)⟩
  have hcaps_sub : grope'.capsCarrier ⊆ G.grope.capsCarrier :=
    union_subset_union
      (iUnion_subset fun j₁ => (hcA_caps j₁).trans
        (subset_iUnion (fun l => SmoothModelGrope4D.capsCarrier (G.grope.childA l)) (idx j₁)))
      (iUnion_subset fun j₁ => (hcB_caps j₁).trans
        (subset_iUnion (fun l => SmoothModelGrope4D.capsCarrier (G.grope.childB l)) (idx j₁)))
  have hcar_sub : grope'.carrier ⊆ G.grope.carrier := union_subset_union hbody_sub hcaps_sub
  -- 5. Check `P1BStep3OutletHeight2Grope` fields:
  let G' : P1BStep3OutletHeight2Grope orient K_obs g Φ :=
    { b := b'
      grope := grope'
      collar := G.collar.trans hS1'_germ.symm
      leaf_pw := fun i j hij =>
        (G.leaf_pw (eLeaf.injective.ne hij)).mono (heLeaf_props i).1 (heLeaf_props j).1
      leaf_open_body := fun i =>
        (G.leaf_open_body (eLeaf i)).mono (heLeaf_props i).2.1 hbody_sub
      leaf_transverse := fun i u v huv hEq => by
        rw [(heLeaf_props i).2.2.1]
        exact G.leaf_transverse (eLeaf i) u v huv (by rwa [← (heLeaf_props i).2.2.2 u, ← (heLeaf_props i).2.2.2 v])
      leaf_fin := fun i => by
        have heq : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
            (gropeLeafCap grope' i).disc.core p.1 = (gropeLeafCap grope' i).disc.core p.2} =
            {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
            (gropeLeafCap G.grope (eLeaf i)).disc.core p.1 = (gropeLeafCap G.grope (eLeaf i)).disc.core p.2} := by
          ext p; simp [(heLeaf_props i).2.2.2]
        rw [heq]; exact G.leaf_fin (eLeaf i)
      leaf_no_triple := fun i u v w h1 h2 =>
        G.leaf_no_triple (eLeaf i) u v w
          (by rwa [← (heLeaf_props i).2.2.2 u, ← (heLeaf_props i).2.2.2 v])
          (by rwa [← (heLeaf_props i).2.2.2 u, ← (heLeaf_props i).2.2.2 w])
      leaf_balanced := fun i =>
        (ft03c1_discSelfInterSignSum_eq_of_coreMap (heLeaf_props i).2.2.1).trans (G.leaf_balanced (eLeaf i))
      obs_clear := G.obs_clear.mono_left hcar_sub }
  -- 6. Stage-2 bodies equal their stage thickenings (since height-0 bodyCarrier = range basis ⊆ thickening):
  have hS2_body_eq_thick : ∀ {b₂ : FramedDiskBoundary M K_obs} (H : SmoothModelGrope4D b₂ 1),
      H.bodyCarrier = H.stage.toThickened.thickening := fun H => by
    apply Subset.antisymm
    · refine union_subset (union_subset Subset.rfl ?_) ?_
      · exact iUnion_subset fun j₂ => H.stage.toThickened.basisA_subset j₂
      · exact iUnion_subset fun j₂ => H.stage.toThickened.basisB_subset j₂
    · exact subset_union_left.trans subset_union_left
  have hS2_disj_b : ∀ j₁ : Fin S₁.toThickened.genus,
      Disjoint (SmoothModelGrope4D.bodyCarrier (G.grope.childA j₁) ∪
        SmoothModelGrope4D.bodyCarrier (G.grope.childB j₁)) (range G.b.map) := fun j₁ => by
    refine Disjoint.union_left ?_ ?_
    · rw [disjoint_left]; intro y hy hby
      have hm : y ∈ SmoothModelGrope4D.bodyCarrier (G.grope.childA j₁) ∩ S₁.toThickened.thickening :=
        ⟨hy, S₁.toThickened.bdry_subset hby⟩
      rw [G.grope.childA_inter_stage j₁] at hm
      exact disjoint_left.mp (S₁.torus_disjoint_bdry j₁) (S₁.basisA_subset_bdry j₁ hm).1 hby
    · rw [disjoint_left]; intro y hy hby
      have hm : y ∈ SmoothModelGrope4D.bodyCarrier (G.grope.childB j₁) ∩ S₁.toThickened.thickening :=
        ⟨hy, S₁.toThickened.bdry_subset hby⟩
      rw [G.grope.childB_inter_stage j₁] at hm
      exact disjoint_left.mp (S₁.torus_disjoint_bdry j₁) (S₁.basisB_subset_bdry j₁ hm).1 hby
  refine ⟨G', hcar_sub, ?_, ?_⟩
  · -- `G'.grope.carrier \ range b'.map ⊆ G.grope.carrier \ range G.b.map`
    rintro y ⟨hy, hynot⟩
    refine ⟨hcar_sub hy, fun hby => hynot ?_⟩
    rcases hy with (((hS1 | hA) | hB) | hCaps)
    · rw [← hS1'_inter_b]; exact ⟨hS1, hby⟩
    · rcases mem_iUnion.mp hA with ⟨j₁, hj₁⟩
      have hj₁' : y ∈ SmoothModelGrope4D.bodyCarrier (G.grope.childA (idx j₁)) :=
        (Eq.subset (hcA_body j₁)) hj₁
      exact (disjoint_left.mp (hS2_disj_b (idx j₁)) (Or.inl hj₁') hby).elim
    · rcases mem_iUnion.mp hB with ⟨j₁, hj₁⟩
      have hj₁' : y ∈ SmoothModelGrope4D.bodyCarrier (G.grope.childB (idx j₁)) :=
        (Eq.subset (hcB_body j₁)) hj₁
      exact (disjoint_left.mp (hS2_disj_b (idx j₁)) (Or.inr hj₁') hby).elim
    · have hcap_mem : ∃ i : GropeLeafCapIndex G.grope, y ∈ range (gropeLeafCap G.grope i).disc.framing := by
        have hC := hcaps_sub hCaps
        rcases hC with hCA | hCB
        · rcases mem_iUnion.mp hCA with ⟨j₁, hAA | hAB⟩
          · rcases mem_iUnion.mp hAA with ⟨j₂, hj₂⟩; exact ⟨⟨j₁, Sum.inl ⟨j₂, Sum.inl ()⟩⟩, hj₂⟩
          · rcases mem_iUnion.mp hAB with ⟨j₂, hj₂⟩; exact ⟨⟨j₁, Sum.inl ⟨j₂, Sum.inr ()⟩⟩, hj₂⟩
        · rcases mem_iUnion.mp hCB with ⟨j₁, hBA | hBB⟩
          · rcases mem_iUnion.mp hBA with ⟨j₂, hj₂⟩; exact ⟨⟨j₁, Sum.inr ⟨j₂, Sum.inl ()⟩⟩, hj₂⟩
          · rcases mem_iUnion.mp hBB with ⟨j₂, hj₂⟩; exact ⟨⟨j₁, Sum.inr ⟨j₂, Sum.inr ()⟩⟩, hj₂⟩
      rcases hcap_mem with ⟨i, p, rfl⟩
      by_cases hp : (p.1 : Euc2) ∈ OpenD2
      · exact (disjoint_left.mp (G.leaf_open_body i) ⟨p, hp, rfl⟩ (G.grope.bdry_subset_bodyCarrier hby)).elim
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp fun h => hp (mem_ball_zero_iff.mpr h))
        obtain ⟨j₁, hj₁⟩ := p1bStep3_gropeLeafCap_bdy_subset_torus2 G.grope i
        have hm := hj₁ ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, ((gropeLeafCap G.grope i).disc.agrees_boundary _).symm⟩
        rw [← hS2_body_eq_thick (G.grope.childA j₁), ← hS2_body_eq_thick (G.grope.childB j₁)] at hm
        exact (disjoint_left.mp (hS2_disj_b j₁) hm hby).elim
  · -- `Disjoint G'.grope.carrier A_cl`
    refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left hS1'_disj_A ?_) ?_) ?_
    · refine disjoint_iUnion_left.mpr fun j₁ => ?_
      exact hDisj.mono_left (fun _ hy =>
        Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨idx j₁,
          Or.inl ((Eq.subset ((hcA_body j₁).trans (hS2_body_eq_thick (G.grope.childA (idx j₁))))) hy)⟩)))))
    · refine disjoint_iUnion_left.mpr fun j₁ => ?_
      exact hDisj.mono_left (fun _ hy =>
        Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨idx j₁,
          Or.inr ((Eq.subset ((hcB_body j₁).trans (hS2_body_eq_thick (G.grope.childB (idx j₁))))) hy)⟩)))))
    · refine Disjoint.union_left (disjoint_iUnion_left.mpr fun j₁ => ?_) (disjoint_iUnion_left.mpr fun j₁ => ?_)
      · exact (hcA0_disj (idx j₁)).mono_left (Eq.subset (hcA_cast j₁).2.1)
      · exact (hcB0_disj (idx j₁)).mono_left (Eq.subset (hcB_cast j₁).2.1)

end GropeGuardAndThin

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_gropeLeafCollarRadius
#print axioms Poincare4DModern.Core.p1bStep3_height2Grope_guardSet_isCompact
#print axioms Poincare4DModern.Core.p1bStep3_height2Grope_guardSet_inter_bdy_eq
#print axioms Poincare4DModern.Core.p1bStep3_smoothCap_thinInterior_avoid_closed
#print axioms Poincare4DModern.Core.p1bStep3_surfaceStage_contractOuterBdyNormal
#print axioms Poincare4DModern.Core.p1bStep3_outletHeight2Grope_thin_avoid_closed
