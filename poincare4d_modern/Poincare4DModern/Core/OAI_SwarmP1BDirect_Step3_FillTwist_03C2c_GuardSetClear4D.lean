import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03C2b2_SurfaceThickClear4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_05A_LeafCapClear4D
import Batteries.Tactic.OpenPrivate

/-!
# Pillar 1B Direct V2 Step 3A — Fill & Twist 03C2c:
# Complete Height-2 Grope Guard-Set Clearing (`OAI_SwarmP1BDirect_Step3_FillTwist_03C2c_GuardSetClear4D`)

Combines:
- `RouteB_05A.routeB_clear_single_leafCap_core_and_collar` (Pieces 1 & 2: all leaf cores & embedded collars),
- `FillTwist_03C2b2.p1bStep3_clear_surfaceStage_fullThickening` (Piece 3: all `2 * g₁` Stage-2 thickenings,
  AND Pieces 4–6 on Stage-1 `S₁'` after outer-collar normal contraction above `‖u‖ = 3/4`),
into a single theorem **`p1bStep3_clear_single_height2Grope_guardSet`** that clears ANY generic
`C : SmoothCap4D b_C` off ALL 6 pieces of `p1bStep3_height2Grope_guardSet G r_L` via ONE compactly
supported ambient diffeomorphism inside `Ω_G \ K_prot`, requiring ONLY
`G.grope.carrier \ range G.b.map ⊆ Ω_G` and `G.b.map '' {v = 0} ⊆ Ω_G`!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open scoped Manifold ContDiff Topology Real InnerProductSpace
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop Poincare4DModern.Outer

open private isOpen_image_of_immersion_tb isCompact_modelPuncturedTorus4D_tb
  isOpen_modelPuncturedTorus4DInt_tb from Poincare4DModern.Core.OAI_SwarmSep_ThinBodyModel4D

open private ft03c1_euc2_norm_sq ft03c1_euc2_coord_le
  from Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03C1_GropeThinToSkel4D

open private ft03c2b2_basis_disj_base
  from Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03C2b2_SurfaceThickClear4D

section GuardSetClear

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — Outer-Collar Normal Contraction Fixing `{‖u‖ ≤ 3/4}` Identically -/

/-- Blended normal-fiber contraction `G : Euc4 → Euc4` equal to `id` on `{‖u‖ ≤ 3/4}` AND on
`{‖v‖ < a}`, and equal to `(u, φ v)` with `‖φ v‖ ≤ ρ` on `{7/8 ≤ ‖u‖}`. -/
private lemma ft03c2c_exists_blendedNormalContraction_above34 {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ (G : Euc4 → Euc4) (φ : Euc2 → Euc2) (a : ℝ),
      0 < a ∧
      ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ φ ∧
      Injective G ∧ Injective φ ∧
      (∀ z : Euc4, Function.Bijective (fderiv ℝ G z)) ∧
      (∀ z : Euc4, (euc4ToEuc2Prod (G z)).1 = (euc4ToEuc2Prod z).1) ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 4 → G z = z) ∧
      (∀ z : Euc4, 7 / 8 ≤ ‖(euc4ToEuc2Prod z).1‖ →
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
    Real.smoothTransition (((u 0) ^ 2 + (u 1) ^ 2 - (3 / 4 : ℝ) ^ 2) / ((7 / 8 : ℝ) ^ 2 - (3 / 4 : ℝ) ^ 2))
  have hsw_cd : ContDiff ℝ ∞ sw :=
    Real.smoothTransition.contDiff.comp ((((p0.contDiff.pow 2).add (p1.contDiff.pow 2)).sub contDiff_const).div_const _)
  have hsw_bnd (u : Euc2) : 0 ≤ sw u ∧ sw u ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hsw_zero {u : Euc2} (hu : ‖u‖ ≤ 3 / 4) : sw u = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by rw [← ft03c1_euc2_norm_sq u]; nlinarith [norm_nonneg u]) (by norm_num))
  have hsw_one {u : Euc2} (hu : 7 / 8 ≤ ‖u‖) : sw u = 1 :=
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

set_option maxHeartbeats 1200000 in
/-- Variant of `p1bStep3_surfaceStage_contractOuterBdyNormal` (`03C1`) that fixes `{‖u‖ ≤ 3/4}`
**identically** (contracting only on `{3/4 < ‖u‖ ≤ 1}`), so `S'.toThickened.thickening` STILL
CONTAINS Pieces 4, 5, and 6 of `p1bStep3_height2Grope_guardSet` while shrinking `range b'.map`
into `b.map '' {‖v‖ ≤ ρ}`! -/
theorem p1bStep3_surfaceStage_contractOuterBdyNormal_above34
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (S : SmoothModelSurfaceStage4D b) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ (b' : FramedDiskBoundary M K_obs) (S' : SmoothModelSurfaceStage4D b'),
      S'.toThickened.genus = S.toThickened.genus ∧
      (∀ (heq : S'.toThickened.genus = S.toThickened.genus) (j : Fin S'.toThickened.genus),
        S'.toThickened.basisA j = S.toThickened.basisA ⟨j.1, heq ▸ j.2⟩ ∧
        S'.toThickened.basisB j = S.toThickened.basisB ⟨j.1, heq ▸ j.2⟩) ∧
      range b'.map ⊆ b.map '' {p : attachingRegion | ‖(p.1.2 : Euc2)‖ ≤ ρ} ∧
      S'.toThickened.thickening ⊆ (S.toThickened.thickening \ range b.map) ∪ range b'.map ∧
      S'.toThickened.thickening ⊆ S.toThickened.thickening ∧
      (S'.baseMap '' (handleToEuc4 '' puncturedDiscBase S'.toThickened.genus S'.genus_pos) ⊆
        S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ 3 / 4 →
        S'.baseMap (handleToEuc4 p) = S.baseMap (handleToEuc4 p)) ∧
      (∀ p : StandardHandle, (p.2 : Euc2) = 0 →
        S'.baseMap (handleToEuc4 p) = S.baseMap (handleToEuc4 p)) ∧
      (∀ (heq : S'.toThickened.genus = S.toThickened.genus) (j : Fin S'.toThickened.genus),
        S'.torusMap j = S.torusMap ⟨j.1, heq ▸ j.2⟩) := by
  classical
  obtain ⟨G, φ, a, ha0, hG_cd, hφ_cd, hG_inj, hφ_inj, hG_bij, hG_fst, hG_in, hG_out,
      hG_idv, hG_norm_v, hφ_le_ρ, hφ_le_norm, hφ0⟩ :=
    ft03c2c_exists_blendedNormalContraction_above34 hρ0 hρ1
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
      disjoint_obstacle := by rw [range_comp]; exact b.disjoint_obstacle.mono_left (image_subset_range _ _) }
  let mapH (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨(euc4ToEuc2Prod (G (handleToEuc4 p))).2, mem_closedBall_zero_iff.mpr (by
      have h1 : ‖(euc4ToEuc2Prod (G (handleToEuc4 p))).2‖ ≤ ‖(p.2 : Euc2)‖ := by
        simpa [handleToEuc4] using hG_norm_v (handleToEuc4 p)
      exact h1.trans (mem_closedBall_zero_iff.mp p.2.2))⟩)
  have hG_H (p : StandardHandle) : G (handleToEuc4 p) = handleToEuc4 (mapH p) := by
    have h1 : (euc4ToEuc2Prod (G (handleToEuc4 p))).1 = p.1.1 := by rw [hG_fst]; simp [handleToEuc4]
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
      simpa [handleToEuc4, mem_sphere_zero_iff_norm.mp p.2] using (by norm_num : (7 / 8 : ℝ) ≤ 1))]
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
        (fun _ hy => Or.inl (Or.inl (hAeq ▸ hy)))
    · rcases mem_iUnion.mp hT with ⟨j, hj⟩
      have hTs : modelPuncturedTorus4DInt ⊆ S.torusOpenDom j := by
        rintro _ ⟨⟨q, v⟩, ⟨h1, _⟩, rfl⟩
        exact S.torus_subset_dom j ⟨(q, v), ⟨le_of_lt (show (1 / 16 : ℝ) < _ from h1), mem_univ _⟩, rfl⟩
      exact Filter.mem_of_superset
        ((isOpen_image_of_immersion_tb (S.isOpen_torusOpenDom j) (S.contMDiffOn_torusMap j)
          (S.bij_fderiv_torusMap j) isOpen_modelPuncturedTorus4DInt_tb hTs).mem_nhds hj)
        (fun _ hy => Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hy⟩)))
    · have : CompactSpace StandardHandle := inferInstance
      let K_out_dom : Set StandardHandle := {p : StandardHandle | 3 / 4 ≤ ‖(p.1 : Euc2)‖}
      have hKout_sub : K_out_dom ⊆ puncturedDiscBase g hg := fun p hp =>
        outerAnnulus_subset_puncturedDiscBase g hg
          (show (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖ by have hp' : 3 / 4 ≤ ‖(p.1 : Euc2)‖ := hp; linarith)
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
        rw [← hqp] at hlt; linarith [show 3 / 4 ≤ ‖(q.1 : Euc2)‖ from hq]
      refine Filter.mem_of_superset ((S.toThickened.isOpen_intSet.sdiff hKout_cl).mem_nhds hx_in) ?_
      rintro y ⟨hyS, hyN⟩
      rw [S.intSet_eq] at hyS
      rcases hyS with (⟨_, ⟨q, hq, rfl⟩, rfl⟩ | hT) | hSm
      · have hqlt : ‖(q.1 : Euc2)‖ ≤ 3 / 4 := (not_le.mp fun hge => hyN ⟨_, ⟨q, hge, rfl⟩, rfl⟩).le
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
        exact S.toThickened.core_bdry_subset ⟨θ, mem_univ _, by change b.map _ = y; rw [← h0]; exact hθ⟩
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
  refine ⟨b', S', rfl, fun _ _ => ⟨rfl, rfl⟩, ?_, ?_, hthick'_sub, hbase_sub, ?_, ?_, fun _ _ => rfl⟩
  · rintro _ ⟨p, rfl⟩
    exact ⟨mapAtt p, hφ_le_ρ p.1.2.1 (mem_closedBall_zero_iff.mp p.1.2.2), rfl⟩
  · rintro y hy
    by_cases hyb : y ∈ range b.map
    · right
      rcases hy with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hT
      · rcases hyb with ⟨q, hq⟩
        have hqp : mapH p = q.1 := isEmbedding_handleToEuc4.injective
          (S.injOn_base ⟨mapH p, hp, rfl⟩
            ⟨q.1, outerAnnulus_subset_puncturedDiscBase g hg (by
              change (1 / 4 : ℝ) ≤ ‖(q.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num), rfl⟩
            ((congrArg S.baseMap (hG_H p).symm).trans (hq.symm.trans (S.agrees_b q).symm)))
        have hp1 : p.1.1 ∈ BoundaryS1 := by change (mapH p).1.1 ∈ BoundaryS1; rw [hqp]; exact q.2
        exact ⟨⟨p, hp1⟩, (hagrees_b' ⟨p, hp1⟩).symm⟩
      · rcases mem_iUnion.mp hT with ⟨j, hj⟩
        exact (disjoint_left.mp (S.torus_disjoint_bdry j) hj hyb).elim
    · exact Or.inl ⟨hthick'_sub hy, hyb⟩
  · intro p hp
    change S.baseMap (G (handleToEuc4 p)) = S.baseMap (handleToEuc4 p)
    rw [hG_in _ (by simpa [handleToEuc4] using hp)]
  · intro p hp0
    change S.baseMap (G (handleToEuc4 p)) = S.baseMap (handleToEuc4 p)
    rw [hG_idv _ (by rw [show (euc4ToEuc2Prod (handleToEuc4 p)).2 = (p.2 : Euc2) by simp [handleToEuc4], hp0, norm_zero]; exact ha0)]

/-! ## Section 2 — Complete Height-2 Grope Guard-Set Clearing (`p1bStep3_clear_single_height2Grope_guardSet`) -/

private lemma ft03c2c_child_disj_outer_bdy
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} (G : SmoothModelGrope4D b 2) :
    (∀ j₁ : Fin G.stage.toThickened.genus,
      Disjoint (G.childA j₁).stage.toThickened.thickening (range b.map) ∧
      Disjoint (G.childB j₁).stage.toThickened.thickening (range b.map)) := fun j₁ => by
  constructor
  · rw [disjoint_left]; intro y hyA hyb
    have hmem : y ∈ (smoothModelGropeLevel K_obs 1).bodyCarrier (G.childA j₁) ∩ G.stage.toThickened.thickening :=
      ⟨Or.inl (Or.inl hyA), G.stage.toThickened.bdry_subset hyb⟩
    rw [G.childA_inter_stage j₁] at hmem
    exact disjoint_left.mp (G.stage.torus_disjoint_bdry j₁) ((G.stage.basisA_subset_bdry j₁ hmem).1) hyb
  · rw [disjoint_left]; intro y hyB hyb
    have hmem : y ∈ (smoothModelGropeLevel K_obs 1).bodyCarrier (G.childB j₁) ∩ G.stage.toThickened.thickening :=
      ⟨Or.inl (Or.inl hyB), G.stage.toThickened.bdry_subset hyb⟩
    rw [G.childB_inter_stage j₁] at hmem
    exact disjoint_left.mp (G.stage.torus_disjoint_bdry j₁) ((G.stage.basisB_subset_bdry j₁ hmem).1) hyb

private lemma ft03c2c_leaf_sub_carrier_sdiff_bdy
    {orient : SmoothOrientation4D M} {K_obs : Set M} {g : FramedCircle} {ψ : complexTwoSpace → M}
    (G : P1BStep3OutletHeight2Grope orient K_obs g ψ) (i : GropeLeafCapIndex G.grope) :
    range (gropeLeafCap G.grope i).disc.framing ⊆ G.grope.carrier \ range G.b.map := by
  rintro y ⟨p, rfl⟩
  refine ⟨Or.inr (p1bStep3_gropeLeafCap_range_subset_caps G.grope i (mem_range_self p)), fun hyb => ?_⟩
  by_cases hpo : (p.1 : Euc2) ∈ OpenD2
  · exact disjoint_left.mp (G.leaf_open_body i) ⟨p, hpo, rfl⟩
      (Or.inl (Or.inl (G.grope.stage.toThickened.bdry_subset hyb)))
  · have hp1 : ‖(p.1 : Euc2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp fun h => hpo (mem_ball_zero_iff.mpr h))
    have hmem_bdy : (gropeLeafCap G.grope i).disc.framing p ∈ range (gropeLeafBoundary G.grope i).map :=
      ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, ((gropeLeafCap G.grope i).disc.agrees_boundary _).symm⟩
    obtain ⟨j₁, hj₁⟩ := p1bStep3_gropeLeafCap_bdy_subset_torus2 G.grope i
    rcases hj₁ hmem_bdy with hA | hB
    · exact disjoint_left.mp (ft03c2c_child_disj_outer_bdy G.grope j₁).1 hA hyb
    · exact disjoint_left.mp (ft03c2c_child_disj_outer_bdy G.grope j₁).2 hB hyb

set_option maxHeartbeats 2400000 in
/-- **Complete Height-2 Grope Guard-Set Clearing (`p1bStep3_clear_single_height2Grope_guardSet`)**:
Clears ANY generic `C : SmoothCap4D b_C` off ALL 6 pieces of `p1bStep3_height2Grope_guardSet G r_L`
via ONE compactly supported ambient diffeomorphism inside `Ω_G \ K_prot`, preserving
`P1BStep2GenericCap`, `discSelfInterSignSum`, `𝓝ˢ attachingCircle` germ, and `K_prot`-disjointness!
Crucially requires ONLY `G.grope.carrier \ range G.b.map ⊆ Ω_G` and `G.b.map '' {v = 0} ⊆ Ω_G`
(so `Ω_G` need NOT contain the thick outer boundary `range G.b.map \ G.b.map '' {v = 0}`). -/
theorem p1bStep3_clear_single_height2Grope_guardSet
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {g : FramedCircle} {ψ : complexTwoSpace → M}
    (G : P1BStep3OutletHeight2Grope orient K_obs g ψ)
    (r_L δ_L : GropeLeafCapIndex G.grope → ℝ)
    (hrL_lo : ∀ i, 1 / 2 < r_L i) (hrL_lt1 : ∀ i, r_L i < 1)
    (hδL_pos : ∀ i, 0 < δ_L i) (hδL_small : ∀ i, 2 * δ_L i < r_L i - 1 / 2)
    (hCol_bij : ∀ i (z : Euc4), r_L i - 2 * δ_L i ≤ ‖(euc4ToEuc2Prod z).1‖ →
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_L i → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_L i →
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((gropeLeafCap G.grope i).disc.extMap z) ∘
        (gropeLeafCap G.grope i).disc.extMap) z))
    (hCol_inj : ∀ i, InjOn (gropeLeafCap G.grope i).disc.extMap
      {z : Euc4 | r_L i - 2 * δ_L i ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_L i ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_L i})
    (hCol_disj_in : ∀ i, Disjoint
      ((gropeLeafCap G.grope i).disc.extMap '' {z : Euc4 | r_L i - δ_L i ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + δ_L i ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + δ_L i})
      ((gropeLeafCap G.grope i).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ < r_L i - δ_L i}))
    {b_C : FramedDiskBoundary M K_obs} (C : SmoothCap4D b_C)
    (hGen : P1BStep2GenericCap orient C)
    {Ω_G K_prot : Set M}
    (hΩ_open : IsOpen Ω_G) (hΩ_obs : Disjoint Ω_G K_obs) (hΩ_bdy : Disjoint Ω_G (range b_C.map))
    (hG_sub_Ω : G.grope.carrier \ range G.b.map ⊆ Ω_G)
    (hGbdy0_sub_Ω : G.b.map '' {p : attachingRegion | (p.1.2 : Euc2) = 0} ⊆ Ω_G)
    (hKprot_cpt : IsCompact K_prot)
    (hKprot_disj_G : Disjoint K_prot (G.grope.carrier \ range G.b.map))
    (hKprot_disj_bdy0 : Disjoint K_prot (G.b.map '' {p : attachingRegion | (p.1.2 : Euc2) = 0}))
    (hC_disj_Kprot : Disjoint (range C.disc.core) K_prot) :
    ∃ (K_supp : Set M) (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b_C),
      IsCompact K_supp ∧ K_supp ⊆ Ω_G \ K_prot ∧
      (∀ x ∉ K_supp, Φ x = x) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range C'.disc.core) (K_prot ∪ p1bStep3_height2Grope_guardSet G r_L) := by
  classical
  let _ : Finite (GropeLeafCapIndex G.grope) := p1bStep3_gropeLeafCapIndex_finite G.grope
  let _ : Fintype (GropeLeafCapIndex G.grope) := Fintype.ofFinite _
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  let Ω_work : Set M := Ω_G \ K_prot
  have hΩw_o : IsOpen Ω_work := hΩ_open.sdiff hKprot_cpt.isClosed
  have hΩw_obs : Disjoint Ω_work K_obs := hΩ_obs.mono_left sdiff_subset
  have hΩw_bdy : Disjoint Ω_work (range b_C.map) := hΩ_bdy.mono_left sdiff_subset
  have hG_sub_Ωw : G.grope.carrier \ range G.b.map ⊆ Ω_work := fun y hy =>
    ⟨hG_sub_Ω hy, fun hK => disjoint_left.mp hKprot_disj_G hK hy⟩
  let S₁ := G.grope.stage
  let g₁ := S₁.toThickened.genus
  -- Stage A: Clear ALL leaf-cap cores & embedded collars inside `Ω_work` via `routeB_clear_single_leafCap_core_and_collar`!
  let leafSet (i : GropeLeafCapIndex G.grope) : Set M :=
    range (gropeLeafCap G.grope i).disc.core ∪
      (gropeLeafCap G.grope i).disc.framing '' {p : StandardHandle | r_L i ≤ ‖(p.1 : Euc2)‖}
  have hLeaf_cpt (i : GropeLeafCapIndex G.grope) : IsCompact (leafSet i) :=
    (isCompact_range (gropeLeafCap G.grope i).disc.core.continuous).union
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
        (gropeLeafCap G.grope i).disc.framing.continuous)
  have hLeaf_sub_fr (i : GropeLeafCapIndex G.grope) : leafSet i ⊆ range (gropeLeafCap G.grope i).disc.framing :=
    union_subset (fun _ ⟨u, hu⟩ => ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), hu⟩) (image_subset_range _ _)
  have hStageA : ∀ s : Finset (GropeLeafCapIndex G.grope),
      ∃ (K_s : Set M) (Φ_s : SmoothDiffeo4D M) (C_s : SmoothCap4D b_C),
        IsCompact K_s ∧ K_s ⊆ Ω_work ∧ (∀ x ∉ K_s, Φ_s x = x) ∧
        range C_s.disc.framing = Φ_s '' range C.disc.framing ∧
        range C_s.disc.core = Φ_s '' range C.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C_s.disc u = Φ_s (discCoreMap4D C.disc u)) ∧
        P1BStep2GenericCap orient C_s ∧
        discSelfInterSignSum orient C_s.disc = discSelfInterSignSum orient C.disc ∧
        ((C_s.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Disjoint (range C_s.disc.core) (K_prot ∪ ⋃ i ∈ s, leafSet i) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      refine ⟨∅, SmoothDiffeo4D.refl M, C, isCompact_empty, empty_subset _, fun _ _ => rfl,
        by simp [SmoothDiffeo4D.refl], by simp [SmoothDiffeo4D.refl], fun _ => rfl, hGen, rfl, EventuallyEq.rfl, by simpa using hC_disj_Kprot⟩
    | @insert i₀ s hi₀ ih =>
      obtain ⟨K_s, Φ_s, C_s, hKs_cpt, hKs_sub, hΦs_out, hFr_s, hCo_s, hCopt_s, hG_s, hsi_s, hgm_s, hDisj_s⟩ := ih
      let K_p : Set M := K_prot ∪ ⋃ i ∈ s, leafSet i
      have hKp_cl : IsClosed K_p := hKprot_cpt.isClosed.union (isClosed_biUnion_finset fun i _ => (hLeaf_cpt i).isClosed)
      have hKp_disj_L : Disjoint K_p (range (gropeLeafCap G.grope i₀).disc.framing) := by
        refine Disjoint.union_left (hKprot_disj_G.mono_right (ft03c2c_leaf_sub_carrier_sdiff_bdy G i₀)) ?_
        refine disjoint_iUnion₂_left.mpr fun i hi => ?_
        exact (G.leaf_pw (show i ≠ i₀ from fun h => hi₀ (h ▸ hi))).mono_left (hLeaf_sub_fr i)
      obtain ⟨K_i, Φ_i, C_i, hKi_cpt, hKi_sub, hΦi_out, hFr_i, _, hCo_i, hCopt_i, hG_i, hsi_i, hgm_i, hKp_i, hLeaf_i⟩ :=
        routeB_clear_single_leafCap_core_and_collar orient (gropeLeafCap G.grope i₀) (G.leaf_fin i₀)
          (hrL_lo i₀) (hrL_lt1 i₀) (hδL_pos i₀) (hδL_small i₀)
          (hCol_bij i₀) (hCol_inj i₀) (hCol_disj_in i₀)
          C_s hG_s hΩw_o hΩw_obs hΩw_bdy ((ft03c2c_leaf_sub_carrier_sdiff_bdy G i₀).trans hG_sub_Ωw)
          hKp_cl hKp_disj_L hDisj_s
      refine ⟨K_s ∪ K_i, Φ_s.trans Φ_i, C_i, hKs_cpt.union hKi_cpt,
        union_subset hKs_sub (hKi_sub.trans sdiff_subset),
        fun x hx => by change Φ_i (Φ_s x) = x; rw [hΦs_out x (fun h => hx (Or.inl h)), hΦi_out x (fun h => hx (Or.inr h))],
        by rw [hFr_i, hFr_s, ← image_comp]; rfl,
        by rw [hCo_i, hCo_s, ← image_comp]; rfl,
        fun u => by change discCoreMap4D C_i.disc u = Φ_i (Φ_s (discCoreMap4D C.disc u)); rw [hCopt_i, hCopt_s],
        hG_i, hsi_i.trans hsi_s, hgm_i.trans hgm_s, ?_⟩
      rw [disjoint_left]; intro y hyC hyU
      rcases hyU with hyK | hyS
      · exact disjoint_left.mp hKp_i hyC (Or.inl hyK)
      · rcases mem_iUnion₂.mp hyS with ⟨i, hi, hyi⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact disjoint_left.mp hLeaf_i hyC hyi
        · exact disjoint_left.mp hKp_i hyC (Or.inr (mem_iUnion₂.mpr ⟨i, his, hyi⟩))
  obtain ⟨K_A, Φ_A, C_A, hKA_cpt, hKA_sub, hΦA_out, hFrA, hCoA, hCoptA, hGA, hsiA, hgmA, hCA_disj⟩ :=
    hStageA Finset.univ
  let K_leaves : Set M := ⋃ i : GropeLeafCapIndex G.grope, leafSet i
  have hKl_cpt : IsCompact K_leaves := isCompact_iUnion hLeaf_cpt
  have hCA_KL : Disjoint (range C_A.disc.core) (K_prot ∪ K_leaves) := by
    refine hCA_disj.mono_right (union_subset_union Subset.rfl ?_)
    rintro y hy; rcases mem_iUnion.mp hy with ⟨i, hyi⟩; exact mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hyi⟩
  -- Key helper: `leafSet i` meets any Stage-2 child `S₂` ONLY on `S₂`'s `basisA` / `basisB` attaching regions!
  have hLeaf_bdy_of_mem_body : ∀ (i : GropeLeafCapIndex G.grope) (y : M),
      y ∈ leafSet i → y ∈ G.grope.bodyCarrier → y ∈ range (gropeLeafBoundary G.grope i).map := fun i y hyL hyB => by
    obtain ⟨p, rfl⟩ := hLeaf_sub_fr i hyL
    by_cases hpo : (p.1 : Euc2) ∈ OpenD2
    · exact absurd hyB (disjoint_left.mp (G.leaf_open_body i) ⟨p, hpo, rfl⟩)
    · have hp1 : ‖(p.1 : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp fun h => hpo (mem_ball_zero_iff.mpr h))
      exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, ((gropeLeafCap G.grope i).disc.agrees_boundary _).symm⟩
  have hBdy2_sub_KL_A : ∀ (j₁ : Fin g₁) (j₂ : Fin (G.grope.childA j₁).stage.toThickened.genus),
      range ((G.grope.childA j₁).stage.toThickened.basisA j₂).map ∪
      range ((G.grope.childA j₁).stage.toThickened.basisB j₂).map ⊆ K_leaves := fun j₁ j₂ => by
    rintro y (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · let i : GropeLeafCapIndex G.grope := ⟨j₁, Sum.inl ⟨j₂, Sum.inl ()⟩⟩
      refine mem_iUnion.mpr ⟨i, Or.inr ⟨p.1, ?_, (gropeLeafCap G.grope i).disc.agrees_boundary p⟩⟩
      change r_L i ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; exact (hrL_lt1 i).le
    · let i : GropeLeafCapIndex G.grope := ⟨j₁, Sum.inl ⟨j₂, Sum.inr ()⟩⟩
      refine mem_iUnion.mpr ⟨i, Or.inr ⟨p.1, ?_, (gropeLeafCap G.grope i).disc.agrees_boundary p⟩⟩
      change r_L i ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; exact (hrL_lt1 i).le
  have hBdy2_sub_KL_B : ∀ (j₁ : Fin g₁) (j₂ : Fin (G.grope.childB j₁).stage.toThickened.genus),
      range ((G.grope.childB j₁).stage.toThickened.basisA j₂).map ∪
      range ((G.grope.childB j₁).stage.toThickened.basisB j₂).map ⊆ K_leaves := fun j₁ j₂ => by
    rintro y (⟨p, rfl⟩ | ⟨p, rfl⟩)
    · let i : GropeLeafCapIndex G.grope := ⟨j₁, Sum.inr ⟨j₂, Sum.inl ()⟩⟩
      refine mem_iUnion.mpr ⟨i, Or.inr ⟨p.1, ?_, (gropeLeafCap G.grope i).disc.agrees_boundary p⟩⟩
      change r_L i ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; exact (hrL_lt1 i).le
    · let i : GropeLeafCapIndex G.grope := ⟨j₁, Sum.inr ⟨j₂, Sum.inr ()⟩⟩
      refine mem_iUnion.mpr ⟨i, Or.inr ⟨p.1, ?_, (gropeLeafCap G.grope i).disc.agrees_boundary p⟩⟩
      change r_L i ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; exact (hrL_lt1 i).le
  -- Stage B: Clear ALL `2 * g₁` Stage-2 thickenings (`childA j₁` and `childB j₁`) via `p1bStep3_clear_surfaceStage_fullThickening`!
  let childThick (x : Fin g₁ ⊕ Fin g₁) : Set M :=
    match x with
    | Sum.inl j₁ => (G.grope.childA j₁).stage.toThickened.thickening
    | Sum.inr j₁ => (G.grope.childB j₁).stage.toThickened.thickening
  have hCT_cpt (x : Fin g₁ ⊕ Fin g₁) : IsCompact (childThick x) := by
    cases x with
    | inl j₁ => exact (G.grope.childA j₁).stage.toThickened.isCompact_thickening
    | inr j₁ => exact (G.grope.childB j₁).stage.toThickened.isCompact_thickening
  have hCT_sub_body (x : Fin g₁ ⊕ Fin g₁) : childThick x ⊆ G.grope.bodyCarrier := by
    cases x with
    | inl j₁ => exact fun y hy => Or.inl (Or.inr (mem_iUnion.mpr ⟨j₁, Or.inl (Or.inl hy)⟩))
    | inr j₁ => exact fun y hy => Or.inr (mem_iUnion.mpr ⟨j₁, Or.inl (Or.inl hy)⟩)
  have hCT_sub_Ωw (x : Fin g₁ ⊕ Fin g₁) : childThick x ⊆ Ω_work := fun y hy => by
    refine hG_sub_Ωw ⟨Or.inl (hCT_sub_body x hy), fun hyb => ?_⟩
    cases x with
    | inl j₁ => exact disjoint_left.mp (ft03c2c_child_disj_outer_bdy G.grope j₁).1 hy hyb
    | inr j₁ => exact disjoint_left.mp (ft03c2c_child_disj_outer_bdy G.grope j₁).2 hy hyb
  have hCT_pw : Pairwise fun x y : Fin g₁ ⊕ Fin g₁ => Disjoint (childThick x) (childThick y) := fun x y hne => by
    have h := G.grope.child_body_pw hne
    cases x <;> cases y <;> exact h.mono (fun _ hz => Or.inl (Or.inl hz)) (fun _ hz => Or.inl (Or.inl hz))
  have hStageB : ∀ s : Finset (Fin g₁ ⊕ Fin g₁),
      ∃ (K_s : Set M) (Φ_s : SmoothDiffeo4D M) (C_s : SmoothCap4D b_C),
        IsCompact K_s ∧ K_s ⊆ Ω_work ∧ (∀ x ∉ K_s, Φ_s x = x) ∧
        range C_s.disc.framing = Φ_s '' range C_A.disc.framing ∧
        range C_s.disc.core = Φ_s '' range C_A.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C_s.disc u = Φ_s (discCoreMap4D C_A.disc u)) ∧
        P1BStep2GenericCap orient C_s ∧
        discSelfInterSignSum orient C_s.disc = discSelfInterSignSum orient C_A.disc ∧
        ((C_s.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C_A.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Disjoint (range C_s.disc.core) (K_prot ∪ K_leaves ∪ ⋃ x ∈ s, childThick x) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      refine ⟨∅, SmoothDiffeo4D.refl M, C_A, isCompact_empty, empty_subset _, fun _ _ => rfl,
        by simp [SmoothDiffeo4D.refl], by simp [SmoothDiffeo4D.refl], fun _ => rfl, hGA, rfl, EventuallyEq.rfl, by simpa using hCA_KL⟩
    | @insert x₀ s hx₀ ih =>
      obtain ⟨K_s, Φ_s, C_s, hKs_cpt, hKs_sub, hΦs_out, hFr_s, hCo_s, hCopt_s, hG_s, hsi_s, hgm_s, hDisj_s⟩ := ih
      let K_p : Set M := K_prot ∪ K_leaves ∪ ⋃ x ∈ s, childThick x
      have hKp_cpt : IsCompact K_p :=
        (hKprot_cpt.union hKl_cpt).union (s.isCompact_biUnion fun x _ => hCT_cpt x)
      -- Helper to clear either `childA j₁` or `childB j₁`:
      have hClearOne : ∃ (K_x : Set M) (Φ_x : SmoothDiffeo4D M) (C_x : SmoothCap4D b_C),
          IsCompact K_x ∧ K_x ⊆ Ω_work ∧ (∀ x ∉ K_x, Φ_x x = x) ∧
          range C_x.disc.framing = Φ_x '' range C_s.disc.framing ∧
          range C_x.disc.core = Φ_x '' range C_s.disc.core ∧
          (∀ u : Euc2, discCoreMap4D C_x.disc u = Φ_x (discCoreMap4D C_s.disc u)) ∧
          P1BStep2GenericCap orient C_x ∧
          discSelfInterSignSum orient C_x.disc = discSelfInterSignSum orient C_s.disc ∧
          ((C_x.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
            (C_s.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
          Disjoint (range C_x.disc.core) (K_p ∪ childThick x₀) := by
        cases x₀ with
        | inl j₁ =>
          let S₂ := (G.grope.childA j₁).stage
          have hKp_base : Disjoint K_p (S₂.baseMap '' (handleToEuc4 '' puncturedDiscBase S₂.toThickened.genus S₂.genus_pos)) := by
            rw [disjoint_left]; intro y hyKp hyBase
            have hyCT : y ∈ childThick (Sum.inl j₁) := by
              change y ∈ S₂.toThickened.thickening; rw [S₂.thickening_eq]; exact Or.inl hyBase
            rcases hyKp with (hK | hL) | hS
            · exact (hCT_sub_Ωw (Sum.inl j₁) hyCT).2 hK
            · rcases mem_iUnion.mp hL with ⟨i, hyi⟩
              have hbdy := hLeaf_bdy_of_mem_body i y hyi (hCT_sub_body (Sum.inl j₁) hyCT)
              rcases i with ⟨l₁, ⟨l₂, (⟨⟩ | ⟨⟩)⟩ | ⟨l₂, (⟨⟩ | ⟨⟩)⟩⟩
              · by_cases hlj : l₁ = j₁
                · subst hlj; exact disjoint_left.mp (ft03c2b2_basis_disj_base S₂ l₂) (Or.inl hbdy) hyBase
                · exact disjoint_left.mp (hCT_pw (show Sum.inl l₁ ≠ Sum.inl j₁ by simp [hlj]))
                    ((G.grope.childA l₁).stage.toThickened.basisA_subset l₂ hbdy) hyCT
              · by_cases hlj : l₁ = j₁
                · subst hlj; exact disjoint_left.mp (ft03c2b2_basis_disj_base S₂ l₂) (Or.inr hbdy) hyBase
                · exact disjoint_left.mp (hCT_pw (show Sum.inl l₁ ≠ Sum.inl j₁ by simp [hlj]))
                    ((G.grope.childA l₁).stage.toThickened.basisB_subset l₂ hbdy) hyCT
              · exact disjoint_left.mp (hCT_pw (by simp : Sum.inr l₁ ≠ Sum.inl j₁))
                  ((G.grope.childB l₁).stage.toThickened.basisA_subset l₂ hbdy) hyCT
              · exact disjoint_left.mp (hCT_pw (by simp : Sum.inr l₁ ≠ Sum.inl j₁))
                  ((G.grope.childB l₁).stage.toThickened.basisB_subset l₂ hbdy) hyCT
            · rcases mem_iUnion₂.mp hS with ⟨x, hxs, hyx⟩
              exact disjoint_left.mp (hCT_pw (show x ≠ Sum.inl j₁ from fun h => hx₀ (h ▸ hxs))) hyx hyCT
          have hKp_tor : ∀ j₂ : Fin S₂.toThickened.genus, Disjoint K_p
              (S₂.torusMap j₂ '' modelPuncturedTorus4D \
                (range (S₂.toThickened.basisA j₂).map ∪ range (S₂.toThickened.basisB j₂).map)) := fun j₂ => by
            rw [disjoint_left]; rintro y hyKp ⟨hyTor, hyNBas⟩
            have hyCT : y ∈ childThick (Sum.inl j₁) := by
              change y ∈ S₂.toThickened.thickening; rw [S₂.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j₂, hyTor⟩)
            rcases hyKp with (hK | hL) | hS
            · exact (hCT_sub_Ωw (Sum.inl j₁) hyCT).2 hK
            · rcases mem_iUnion.mp hL with ⟨i, hyi⟩
              have hbdy := hLeaf_bdy_of_mem_body i y hyi (hCT_sub_body (Sum.inl j₁) hyCT)
              rcases i with ⟨l₁, ⟨l₂, (⟨⟩ | ⟨⟩)⟩ | ⟨l₂, (⟨⟩ | ⟨⟩)⟩⟩
              · by_cases hlj : l₁ = j₁
                · subst hlj
                  by_cases hl2 : l₂ = j₂
                  · subst hl2; exact hyNBas (Or.inl hbdy)
                  · exact disjoint_left.mp (S₂.torus_pw_disjoint hl2) ((S₂.basisA_subset_bdry l₂ hbdy).1) hyTor
                · exact disjoint_left.mp (hCT_pw (show Sum.inl l₁ ≠ Sum.inl j₁ by simp [hlj]))
                    ((G.grope.childA l₁).stage.toThickened.basisA_subset l₂ hbdy) hyCT
              · by_cases hlj : l₁ = j₁
                · subst hlj
                  by_cases hl2 : l₂ = j₂
                  · subst hl2; exact hyNBas (Or.inr hbdy)
                  · exact disjoint_left.mp (S₂.torus_pw_disjoint hl2) ((S₂.basisB_subset_bdry l₂ hbdy).1) hyTor
                · exact disjoint_left.mp (hCT_pw (show Sum.inl l₁ ≠ Sum.inl j₁ by simp [hlj]))
                    ((G.grope.childA l₁).stage.toThickened.basisB_subset l₂ hbdy) hyCT
              · exact disjoint_left.mp (hCT_pw (by simp : Sum.inr l₁ ≠ Sum.inl j₁))
                  ((G.grope.childB l₁).stage.toThickened.basisA_subset l₂ hbdy) hyCT
              · exact disjoint_left.mp (hCT_pw (by simp : Sum.inr l₁ ≠ Sum.inl j₁))
                  ((G.grope.childB l₁).stage.toThickened.basisB_subset l₂ hbdy) hyCT
            · rcases mem_iUnion₂.mp hS with ⟨x, hxs, hyx⟩
              exact disjoint_left.mp (hCT_pw (show x ≠ Sum.inl j₁ from fun h => hx₀ (h ▸ hxs))) hyx hyCT
          exact p1bStep3_clear_surfaceStage_fullThickening orient S₂ hΩw_o hKp_cpt
            (hCT_sub_Ωw (Sum.inl j₁)) hΩw_obs hΩw_bdy hKp_base hKp_tor C_s hG_s hDisj_s
            (fun j₂ => hDisj_s.mono_right ((hBdy2_sub_KL_A j₁ j₂).trans (subset_union_right.trans subset_union_left)))
        | inr j₁ =>
          let S₂ := (G.grope.childB j₁).stage
          have hKp_base : Disjoint K_p (S₂.baseMap '' (handleToEuc4 '' puncturedDiscBase S₂.toThickened.genus S₂.genus_pos)) := by
            rw [disjoint_left]; intro y hyKp hyBase
            have hyCT : y ∈ childThick (Sum.inr j₁) := by
              change y ∈ S₂.toThickened.thickening; rw [S₂.thickening_eq]; exact Or.inl hyBase
            rcases hyKp with (hK | hL) | hS
            · exact (hCT_sub_Ωw (Sum.inr j₁) hyCT).2 hK
            · rcases mem_iUnion.mp hL with ⟨i, hyi⟩
              have hbdy := hLeaf_bdy_of_mem_body i y hyi (hCT_sub_body (Sum.inr j₁) hyCT)
              rcases i with ⟨l₁, ⟨l₂, (⟨⟩ | ⟨⟩)⟩ | ⟨l₂, (⟨⟩ | ⟨⟩)⟩⟩
              · exact disjoint_left.mp (hCT_pw (by simp : Sum.inl l₁ ≠ Sum.inr j₁))
                  ((G.grope.childA l₁).stage.toThickened.basisA_subset l₂ hbdy) hyCT
              · exact disjoint_left.mp (hCT_pw (by simp : Sum.inl l₁ ≠ Sum.inr j₁))
                  ((G.grope.childA l₁).stage.toThickened.basisB_subset l₂ hbdy) hyCT
              · by_cases hlj : l₁ = j₁
                · subst hlj; exact disjoint_left.mp (ft03c2b2_basis_disj_base S₂ l₂) (Or.inl hbdy) hyBase
                · exact disjoint_left.mp (hCT_pw (show Sum.inr l₁ ≠ Sum.inr j₁ by simp [hlj]))
                    ((G.grope.childB l₁).stage.toThickened.basisA_subset l₂ hbdy) hyCT
              · by_cases hlj : l₁ = j₁
                · subst hlj; exact disjoint_left.mp (ft03c2b2_basis_disj_base S₂ l₂) (Or.inr hbdy) hyBase
                · exact disjoint_left.mp (hCT_pw (show Sum.inr l₁ ≠ Sum.inr j₁ by simp [hlj]))
                    ((G.grope.childB l₁).stage.toThickened.basisB_subset l₂ hbdy) hyCT
            · rcases mem_iUnion₂.mp hS with ⟨x, hxs, hyx⟩
              exact disjoint_left.mp (hCT_pw (show x ≠ Sum.inr j₁ from fun h => hx₀ (h ▸ hxs))) hyx hyCT
          have hKp_tor : ∀ j₂ : Fin S₂.toThickened.genus, Disjoint K_p
              (S₂.torusMap j₂ '' modelPuncturedTorus4D \
                (range (S₂.toThickened.basisA j₂).map ∪ range (S₂.toThickened.basisB j₂).map)) := fun j₂ => by
            rw [disjoint_left]; rintro y hyKp ⟨hyTor, hyNBas⟩
            have hyCT : y ∈ childThick (Sum.inr j₁) := by
              change y ∈ S₂.toThickened.thickening; rw [S₂.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j₂, hyTor⟩)
            rcases hyKp with (hK | hL) | hS
            · exact (hCT_sub_Ωw (Sum.inr j₁) hyCT).2 hK
            · rcases mem_iUnion.mp hL with ⟨i, hyi⟩
              have hbdy := hLeaf_bdy_of_mem_body i y hyi (hCT_sub_body (Sum.inr j₁) hyCT)
              rcases i with ⟨l₁, ⟨l₂, (⟨⟩ | ⟨⟩)⟩ | ⟨l₂, (⟨⟩ | ⟨⟩)⟩⟩
              · exact disjoint_left.mp (hCT_pw (by simp : Sum.inl l₁ ≠ Sum.inr j₁))
                  ((G.grope.childA l₁).stage.toThickened.basisA_subset l₂ hbdy) hyCT
              · exact disjoint_left.mp (hCT_pw (by simp : Sum.inl l₁ ≠ Sum.inr j₁))
                  ((G.grope.childA l₁).stage.toThickened.basisB_subset l₂ hbdy) hyCT
              · by_cases hlj : l₁ = j₁
                · subst hlj
                  by_cases hl2 : l₂ = j₂
                  · subst hl2; exact hyNBas (Or.inl hbdy)
                  · exact disjoint_left.mp (S₂.torus_pw_disjoint hl2) ((S₂.basisA_subset_bdry l₂ hbdy).1) hyTor
                · exact disjoint_left.mp (hCT_pw (show Sum.inr l₁ ≠ Sum.inr j₁ by simp [hlj]))
                    ((G.grope.childB l₁).stage.toThickened.basisA_subset l₂ hbdy) hyCT
              · by_cases hlj : l₁ = j₁
                · subst hlj
                  by_cases hl2 : l₂ = j₂
                  · subst hl2; exact hyNBas (Or.inr hbdy)
                  · exact disjoint_left.mp (S₂.torus_pw_disjoint hl2) ((S₂.basisB_subset_bdry l₂ hbdy).1) hyTor
                · exact disjoint_left.mp (hCT_pw (show Sum.inr l₁ ≠ Sum.inr j₁ by simp [hlj]))
                    ((G.grope.childB l₁).stage.toThickened.basisB_subset l₂ hbdy) hyCT
            · rcases mem_iUnion₂.mp hS with ⟨x, hxs, hyx⟩
              exact disjoint_left.mp (hCT_pw (show x ≠ Sum.inr j₁ from fun h => hx₀ (h ▸ hxs))) hyx hyCT
          exact p1bStep3_clear_surfaceStage_fullThickening orient S₂ hΩw_o hKp_cpt
            (hCT_sub_Ωw (Sum.inr j₁)) hΩw_obs hΩw_bdy hKp_base hKp_tor C_s hG_s hDisj_s
            (fun j₂ => hDisj_s.mono_right ((hBdy2_sub_KL_B j₁ j₂).trans (subset_union_right.trans subset_union_left)))
      obtain ⟨K_x, Φ_x, C_x, hKx_cpt, hKx_sub, hΦx_out, hFrx, hCox, hCoptx, hGx, hsix, hgmx, hCx_disj⟩ := hClearOne
      refine ⟨K_s ∪ K_x, Φ_s.trans Φ_x, C_x, hKs_cpt.union hKx_cpt, union_subset hKs_sub hKx_sub,
        fun x hx => by change Φ_x (Φ_s x) = x; rw [hΦs_out x (fun h => hx (Or.inl h)), hΦx_out x (fun h => hx (Or.inr h))],
        by rw [hFrx, hFr_s, ← image_comp]; rfl,
        by rw [hCox, hCo_s, ← image_comp]; rfl,
        fun u => by change discCoreMap4D C_x.disc u = Φ_x (Φ_s (discCoreMap4D C_A.disc u)); rw [hCoptx, hCopt_s],
        hGx, hsix.trans hsi_s, hgmx.trans hgm_s, ?_⟩
      refine hCx_disj.mono_right ?_
      rintro y ((hK | hL) | hU)
      · exact Or.inl (Or.inl (Or.inl hK))
      · exact Or.inl (Or.inl (Or.inr hL))
      · rcases mem_iUnion₂.mp hU with ⟨x, hx, hyx⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact Or.inr hyx
        · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨x, hxs, hyx⟩))
  obtain ⟨K_B, Φ_B, C_B, hKB_cpt, hKB_sub, hΦB_out, hFrB, hCoB, hCoptB, hGB, hsiB, hgmB, hCB_disj⟩ :=
    hStageB Finset.univ
  let K_stage2 : Set M := ⋃ x : Fin g₁ ⊕ Fin g₁, childThick x
  have hKs2_cpt : IsCompact K_stage2 := isCompact_iUnion hCT_cpt
  let K_prot_C : Set M := K_prot ∪ K_leaves ∪ K_stage2
  have hKpC_cpt : IsCompact K_prot_C := (hKprot_cpt.union hKl_cpt).union hKs2_cpt
  have hCB_KpC : Disjoint (range C_B.disc.core) K_prot_C := by
    refine hCB_disj.mono_right (union_subset_union Subset.rfl ?_)
    rintro y hy; rcases mem_iUnion.mp hy with ⟨x, hyx⟩; exact mem_iUnion₂.mpr ⟨x, Finset.mem_univ x, hyx⟩
  -- Stage C: Shrink Stage-1 `S₁` on `{3/4 < ‖u‖ ≤ 1}` down to `ρ` so `S₁'.thickening ⊆ Ω_work`,
  -- then call `p1bStep3_clear_surfaceStage_fullThickening` on `S₁'`!
  have hGb0_sub_Ωw : G.b.map '' {p : attachingRegion | (p.1.2 : Euc2) = 0} ⊆ Ω_work := fun y hy =>
    ⟨hGbdy0_sub_Ω hy, fun hK => disjoint_left.mp hKprot_disj_bdy0 hK hy⟩
  let A0 : Set attachingRegion := {p : attachingRegion | (p.1.2 : Euc2) = 0}
  have hA0_cpt : IsCompact A0 :=
    (isClosed_eq (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)) continuous_const).isCompact
  have hA0_pre : A0 ⊆ G.b.map ⁻¹' Ω_work := fun p hp => hGb0_sub_Ωw ⟨p, hp, rfl⟩
  have hρ_ex : ∃ ρ ∈ Ioc (0 : ℝ) 1, G.b.map '' {p : attachingRegion | ‖(p.1.2 : Euc2)‖ ≤ ρ} ⊆ Ω_work := by
    let E_bad : Set attachingRegion := (G.b.map ⁻¹' Ω_work)ᶜ
    have hEb_cl : IsClosed E_bad := (hΩw_o.preimage G.b.isEmbedding.continuous).isClosed_compl
    have hEb_cpt : IsCompact E_bad := hEb_cl.isCompact
    by_cases hne : E_bad.Nonempty
    · obtain ⟨p₀, hp₀E, hp₀min⟩ := hEb_cpt.exists_isMinOn hne
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).norm.continuousOn
      have hpos : 0 < ‖(p₀.1.2 : Euc2)‖ := norm_pos_iff.mpr fun h0 => hp₀E (hA0_pre h0)
      let ρ : ℝ := min 1 (‖(p₀.1.2 : Euc2)‖ / 2)
      refine ⟨ρ, ⟨lt_min zero_lt_one (half_pos hpos), min_le_left _ _⟩, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      by_contra hnot
      have hle : ‖(p₀.1.2 : Euc2)‖ ≤ ‖(p.1.2 : Euc2)‖ := hp₀min hnot
      have h1 : ‖(p.1.2 : Euc2)‖ ≤ ρ := hp
      have h2 : ρ ≤ ‖(p₀.1.2 : Euc2)‖ / 2 := min_le_right _ _
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, ⟨zero_lt_one, le_rfl⟩, ?_⟩
      rintro _ ⟨p, _, rfl⟩
      by_contra hnot; have hm : p ∈ E_bad := hnot; rw [hne] at hm; exact hm
  obtain ⟨ρ, ⟨hρ0, hρ1⟩, hρ_sub⟩ := hρ_ex
  obtain ⟨b', S₁', hgen_eq, hbas_eq, hb'_sub, hS1'_sdiff, hS1'_sub, hS1'_base_sub, hS1'_in34, hS1'_v0, htor_eq⟩ :=
    p1bStep3_surfaceStage_contractOuterBdyNormal_above34 S₁ hρ0 hρ1
  have hS1'_sub_Ωw : S₁'.toThickened.thickening ⊆ Ω_work := fun y hy => by
    rcases hS1'_sdiff hy with ⟨hyS1, hynB⟩ | hyb'
    · exact hG_sub_Ωw ⟨Or.inl (Or.inl (Or.inl hyS1)), hynB⟩
    · exact hρ_sub (hb'_sub hyb')
  have hKpC_disj_base1 : Disjoint K_prot_C
      (S₁'.baseMap '' (handleToEuc4 '' puncturedDiscBase S₁'.toThickened.genus S₁'.genus_pos)) := by
    rw [disjoint_left]; intro y hyKp hyBase'
    have hyT1' : y ∈ S₁'.toThickened.thickening := S₁'.thickening_eq ▸ Or.inl hyBase'
    have hyBase : y ∈ S₁.baseMap '' (handleToEuc4 '' puncturedDiscBase g₁ S₁.genus_pos) := hS1'_base_sub hyBase'
    rcases hyKp with (hK | hL) | hS2
    · exact (hS1'_sub_Ωw hyT1').2 hK
    · rcases mem_iUnion.mp hL with ⟨i, hyi⟩
      have hbdy := hLeaf_bdy_of_mem_body i y hyi (Or.inl (Or.inl (hS1'_sub hyT1')))
      obtain ⟨j₁, hj₁⟩ := p1bStep3_gropeLeafCap_bdy_subset_torus2 G.grope i
      rcases hj₁ hbdy with hA | hB
      · have hm : y ∈ (smoothModelGropeLevel K_obs 1).bodyCarrier (G.grope.childA j₁) ∩ S₁.toThickened.thickening :=
          ⟨Or.inl (Or.inl hA), hS1'_sub hyT1'⟩
        rw [G.grope.childA_inter_stage j₁] at hm
        exact disjoint_left.mp (ft03c2b2_basis_disj_base S₁ j₁) (Or.inl hm) hyBase
      · have hm : y ∈ (smoothModelGropeLevel K_obs 1).bodyCarrier (G.grope.childB j₁) ∩ S₁.toThickened.thickening :=
          ⟨Or.inl (Or.inl hB), hS1'_sub hyT1'⟩
        rw [G.grope.childB_inter_stage j₁] at hm
        exact disjoint_left.mp (ft03c2b2_basis_disj_base S₁ j₁) (Or.inr hm) hyBase
    · rcases mem_iUnion.mp hS2 with ⟨x, hyx⟩
      cases x with
      | inl j₁ =>
        have hm : y ∈ (smoothModelGropeLevel K_obs 1).bodyCarrier (G.grope.childA j₁) ∩ S₁.toThickened.thickening :=
          ⟨Or.inl (Or.inl hyx), hS1'_sub hyT1'⟩
        rw [G.grope.childA_inter_stage j₁] at hm
        exact disjoint_left.mp (ft03c2b2_basis_disj_base S₁ j₁) (Or.inl hm) hyBase
      | inr j₁ =>
        have hm : y ∈ (smoothModelGropeLevel K_obs 1).bodyCarrier (G.grope.childB j₁) ∩ S₁.toThickened.thickening :=
          ⟨Or.inl (Or.inl hyx), hS1'_sub hyT1'⟩
        rw [G.grope.childB_inter_stage j₁] at hm
        exact disjoint_left.mp (ft03c2b2_basis_disj_base S₁ j₁) (Or.inr hm) hyBase
  have hKpC_disj_tor1 : ∀ j₁ : Fin S₁'.toThickened.genus, Disjoint K_prot_C
      (S₁'.torusMap j₁ '' modelPuncturedTorus4D \
        (range (S₁'.toThickened.basisA j₁).map ∪ range (S₁'.toThickened.basisB j₁).map)) := fun j₁ => by
    let j₁' : Fin g₁ := j₁.cast hgen_eq
    rw [disjoint_left]; intro y hyKp ⟨hyTor', hyNBas'⟩
    have hyT1' : y ∈ S₁'.toThickened.thickening := S₁'.thickening_eq ▸ Or.inr (mem_iUnion.mpr ⟨j₁, hyTor'⟩)
    have hyTor : y ∈ S₁.torusMap j₁' '' modelPuncturedTorus4D := by rwa [htor_eq hgen_eq j₁] at hyTor'
    have hyNBas : y ∉ range (S₁.toThickened.basisA j₁').map ∪ range (S₁.toThickened.basisB j₁').map := by
      rwa [(hbas_eq hgen_eq j₁).1, (hbas_eq hgen_eq j₁).2] at hyNBas'
    rcases hyKp with (hK | hL) | hS2
    · exact (hS1'_sub_Ωw hyT1').2 hK
    · rcases mem_iUnion.mp hL with ⟨i, hyi⟩
      have hbdy := hLeaf_bdy_of_mem_body i y hyi (Or.inl (Or.inl (hS1'_sub hyT1')))
      obtain ⟨l₁, hl₁⟩ := p1bStep3_gropeLeafCap_bdy_subset_torus2 G.grope i
      rcases hl₁ hbdy with hA | hB
      · have hm : y ∈ (smoothModelGropeLevel K_obs 1).bodyCarrier (G.grope.childA l₁) ∩ S₁.toThickened.thickening :=
          ⟨Or.inl (Or.inl hA), hS1'_sub hyT1'⟩
        rw [G.grope.childA_inter_stage l₁] at hm
        by_cases hlj : l₁ = j₁'
        · subst hlj; exact hyNBas (Or.inl hm)
        · exact disjoint_left.mp (S₁.torus_pw_disjoint hlj) ((S₁.basisA_subset_bdry l₁ hm).1) hyTor
      · have hm : y ∈ (smoothModelGropeLevel K_obs 1).bodyCarrier (G.grope.childB l₁) ∩ S₁.toThickened.thickening :=
          ⟨Or.inl (Or.inl hB), hS1'_sub hyT1'⟩
        rw [G.grope.childB_inter_stage l₁] at hm
        by_cases hlj : l₁ = j₁'
        · subst hlj; exact hyNBas (Or.inr hm)
        · exact disjoint_left.mp (S₁.torus_pw_disjoint hlj) ((S₁.basisB_subset_bdry l₁ hm).1) hyTor
    · rcases mem_iUnion.mp hS2 with ⟨x, hyx⟩
      cases x with
      | inl l₁ =>
        have hm : y ∈ (smoothModelGropeLevel K_obs 1).bodyCarrier (G.grope.childA l₁) ∩ S₁.toThickened.thickening :=
          ⟨Or.inl (Or.inl hyx), hS1'_sub hyT1'⟩
        rw [G.grope.childA_inter_stage l₁] at hm
        by_cases hlj : l₁ = j₁'
        · subst hlj; exact hyNBas (Or.inl hm)
        · exact disjoint_left.mp (S₁.torus_pw_disjoint hlj) ((S₁.basisA_subset_bdry l₁ hm).1) hyTor
      | inr l₁ =>
        have hm : y ∈ (smoothModelGropeLevel K_obs 1).bodyCarrier (G.grope.childB l₁) ∩ S₁.toThickened.thickening :=
          ⟨Or.inl (Or.inl hyx), hS1'_sub hyT1'⟩
        rw [G.grope.childB_inter_stage l₁] at hm
        by_cases hlj : l₁ = j₁'
        · subst hlj; exact hyNBas (Or.inr hm)
        · exact disjoint_left.mp (S₁.torus_pw_disjoint hlj) ((S₁.basisB_subset_bdry l₁ hm).1) hyTor
  have hCB_bas1 : ∀ j₁ : Fin S₁'.toThickened.genus,
      Disjoint (range C_B.disc.core)
        (range (S₁'.toThickened.basisA j₁).map ∪ range (S₁'.toThickened.basisB j₁).map) := fun j₁ => by
    let j₁' : Fin g₁ := j₁.cast hgen_eq
    rw [(hbas_eq hgen_eq j₁).1, (hbas_eq hgen_eq j₁).2]
    refine hCB_KpC.mono_right (union_subset ?_ ?_)
    · exact ((G.grope.childA j₁').stage.toThickened.bdry_subset.trans
        (subset_iUnion childThick (Sum.inl j₁'))).trans subset_union_right
    · exact ((G.grope.childB j₁').stage.toThickened.bdry_subset.trans
        (subset_iUnion childThick (Sum.inr j₁'))).trans subset_union_right
  obtain ⟨K_C, Φ_C, C_out, hKC_cpt, hKC_sub, hΦC_out, hFrC, hCoC, hCoptC, hGC, hsiC, hgmC, hCout_disj⟩ :=
    p1bStep3_clear_surfaceStage_fullThickening orient S₁' hΩw_o hKpC_cpt hS1'_sub_Ωw
      hΩw_obs hΩw_bdy hKpC_disj_base1 hKpC_disj_tor1 C_B hGB hCB_KpC hCB_bas1
  -- Final assembly: verify `p1bStep3_height2Grope_guardSet G r_L ⊆ K_leaves ∪ K_stage2 ∪ S₁'.toThickened.thickening`!
  refine ⟨K_A ∪ (K_B ∪ K_C), Φ_A.trans (Φ_B.trans Φ_C), C_out,
    hKA_cpt.union (hKB_cpt.union hKC_cpt),
    union_subset hKA_sub (union_subset hKB_sub hKC_sub),
    fun x hx => by
      change Φ_C (Φ_B (Φ_A x)) = x
      rw [hΦA_out x (fun h => hx (Or.inl h)), hΦB_out x (fun h => hx (Or.inr (Or.inl h))),
        hΦC_out x (fun h => hx (Or.inr (Or.inr h)))],
    by rw [hFrC, hFrB, hFrA, ← image_comp, ← image_comp]; rfl,
    by rw [hCoC, hCoB, hCoA, ← image_comp, ← image_comp]; rfl,
    fun u => by change discCoreMap4D C_out.disc u = Φ_C (Φ_B (Φ_A (discCoreMap4D C.disc u))); rw [hCoptC, hCoptB, hCoptA],
    hGC, (hsiC.trans hsiB).trans hsiA, (hgmC.trans hgmB).trans hgmA, ?_⟩
  refine hCout_disj.mono_right ?_
  rintro y (hKp | (((((hP1 | hP2) | hP3) | hP4) | hP5) | hP6))
  · exact Or.inl (Or.inl (Or.inl hKp))
  · rcases mem_iUnion.mp hP1 with ⟨i, hi⟩
    exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, Or.inl hi⟩)))
  · rcases mem_iUnion.mp hP2 with ⟨i, hi⟩
    exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, Or.inr hi⟩)))
  · rcases mem_iUnion.mp hP3 with ⟨j₁, hA | hB⟩
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨Sum.inl j₁, hA⟩))
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨Sum.inr j₁, hB⟩))
  · rcases mem_iUnion.mp hP4 with ⟨j₁, z, hz, rfl⟩
    right; rw [S₁'.thickening_eq]; right
    let j₁' : Fin S₁'.toThickened.genus := j₁.cast hgen_eq.symm
    refine mem_iUnion.mpr ⟨j₁', z, hz, ?_⟩
    rw [htor_eq hgen_eq j₁']
    rfl
  · rcases hP5 with ⟨_, ⟨p, ⟨hp_base, hp34⟩, rfl⟩, rfl⟩
    right; rw [S₁'.thickening_eq]; left
    have hp_base' : p ∈ puncturedDiscBase S₁'.toThickened.genus S₁'.genus_pos := by
      intro j; have := hp_base (j.cast hgen_eq)
      have heq1 : punctureRadius S₁'.toThickened.genus = punctureRadius g₁ := congrArg punctureRadius hgen_eq
      have heq2 : punctureCenter S₁'.toThickened.genus j = punctureCenter g₁ (j.cast hgen_eq) := by
        ext i; fin_cases i <;> simp [punctureCenter, hgen_eq, g₁]
      change punctureRadius S₁'.toThickened.genus ≤ ‖(p.1 : Euc2) - punctureCenter S₁'.toThickened.genus j‖
      rw [heq1, heq2]; exact this
    exact ⟨handleToEuc4 p, ⟨p, hp_base', rfl⟩, hS1'_in34 p hp34⟩
  · rcases hP6 with ⟨_, ⟨p, ⟨hp34, hpv0⟩, rfl⟩, rfl⟩
    right; rw [S₁'.thickening_eq]; left
    have hp_base' : p ∈ puncturedDiscBase S₁'.toThickened.genus S₁'.genus_pos :=
      outerAnnulus_subset_puncturedDiscBase _ S₁'.genus_pos (show (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖ by linarith)
    exact ⟨handleToEuc4 p, ⟨p, hp_base', rfl⟩, hS1'_v0 p hpv0⟩

end GuardSetClear

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_surfaceStage_contractOuterBdyNormal_above34
#print axioms Poincare4DModern.Core.p1bStep3_clear_single_height2Grope_guardSet
