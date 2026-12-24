import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01A0_TurnPrimitives4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` Exterior Annulus — Module 01A1: Taylor Straightening, Speed Blend & Quarter-Turn Strip
(`BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01A1_TaylorAndSpeed4D`)

Modular building blocks for the Euclidean framing-turn model:
1. `childBAnn_taylor_homotopy_regular`: first-order convex straightening homotopy from
   `Ψ p₀ + δ • DΨ(p₀) w` to `Ψ (p₀ + δ • w)` with bijective `fderiv` on `ball 0 (3/2)` and
   global injectivity on `ClosedD2`.
2. `childBAnn_speedReparam`: strictly monotone `C^∞` speed-change reparametrization with exact
   linear tails at both ends.
3. `childBAnn_orient_strip_diffeo`: optional `y`-reflection fixing `(-1/4, y)`, `(1/4, y)`, and
   the strip box while ensuring `0 < det (DΨ_adj(1/4, y) ∘ tgReflY2D flipW)`.
4. `childBAnn_turnStrip3D_regular`: smoothness, `fderiv`-bijectivity, and injectivity of the
   composed 3D quarter-turn + strip map `G(s, w₀, w₁) = (Ψ_adj(s₀ - F_q(τ s, σ w₀)_1, y + δ w₁), R₀ - F_q(τ s, σ w₀)_0)`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Local Taylor Straightening & Smooth 1D Speed Blend -/

section TaylorAndSpeed

/-- **First-Order Taylor Straightening Homotopy (`childBAnn_taylor_homotopy_regular`)**:
For any `Ψ : SmoothEucDiffeo 2` and `p₀ : Euc 2`, with `M := fderiv ℝ Ψ.toEquiv p₀`, there is
`δ_max > 0` such that for every `0 < δ ≤ δ_max` and every `χ ∈ [0, 1]`, the convex blend
`w ↦ (1 - χ) • (Ψ p₀ + δ • M w) + χ • Ψ (p₀ + δ • w)` has bijective 2D `fderiv` on `ball 0 (3/2)`
and is globally injective on `ClosedD2`. -/
theorem childBAnn_taylor_homotopy_regular (Ψ : SmoothEucDiffeo 2) (p₀ : Euc 2) :
    let M : Euc 2 →L[ℝ] Euc 2 := fderiv ℝ Ψ.toEquiv p₀
    ∃ δ_max : ℝ, 0 < δ_max ∧
      ∀ {δ χ : ℝ}, 0 < δ → δ ≤ δ_max → 0 ≤ χ → χ ≤ 1 →
        let f : Euc 2 → Euc 2 := fun w =>
          (1 - χ) • (Ψ.toEquiv p₀ + δ • M w) + χ • Ψ.toEquiv (p₀ + δ • w)
        ContDiff ℝ ∞ f ∧
        (∀ w : Euc 2, ‖w‖ < 3 / 2 → Function.Bijective (fderiv ℝ f w)) ∧
        Set.InjOn f ClosedD2 := by
  intro M
  let Minv : Euc 2 →L[ℝ] Euc 2 := fderiv ℝ Ψ.toEquiv.symm (Ψ.toEquiv p₀)
  have hcomp : Minv.comp M = ContinuousLinearMap.id ℝ (Euc 2) := by
    have hd1 : DifferentiableAt ℝ Ψ.toEquiv p₀ := Ψ.contDiff_toFun.differentiable (by simp) p₀
    have hd2 : DifferentiableAt ℝ Ψ.toEquiv.symm (Ψ.toEquiv p₀) :=
      Ψ.contDiff_invFun.differentiable (by simp) (Ψ.toEquiv p₀)
    have hid : (Ψ.toEquiv.symm ∘ Ψ.toEquiv) = id := funext Ψ.toEquiv.symm_apply_apply
    have h := fderiv_comp p₀ hd2 hd1
    rw [hid, fderiv_id] at h
    exact h.symm
  have hMinv_left : ∀ v : Euc 2, Minv (M v) = v := fun v => by
    have := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v) hcomp; simpa using this
  let c : ℝ := 1 / (2 * (‖Minv‖ + 1))
  have hc0 : 0 < c := by dsimp only [c]; positivity
  have hfd_cont : Continuous (fderiv ℝ Ψ.toEquiv) := Ψ.contDiff_toFun.continuous_fderiv (by simp)
  obtain ⟨r₀, hr₀0, hr₀⟩ := Metric.continuousAt_iff.mp hfd_cont.continuousAt c hc0
  refine ⟨r₀ / 2, half_pos hr₀0, fun {δ χ} hδ0 hδle hχ0 hχ1 => ?_⟩
  intro f
  have hf_cd : ContDiff ℝ ∞ f := by
    dsimp only [f]
    exact ((contDiff_const.add (M.contDiff.const_smul δ)).const_smul (1 - χ)).add
      ((Ψ.contDiff_toFun.comp (contDiff_const.add (contDiff_id.const_smul δ))).const_smul χ)
  have hderiv_err : ∀ w : Euc 2, ‖w‖ < 3 / 2 → ‖fderiv ℝ Ψ.toEquiv (p₀ + δ • w) - M‖ < c :=
    fun w hw => by
      have hdist : dist (p₀ + δ • w) p₀ < r₀ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
        nlinarith
      simpa [dist_eq_norm, M] using hr₀ hdist
  have hf_fderiv : ∀ w : Euc 2, fderiv ℝ f w =
      δ • ((1 - χ) • M + χ • fderiv ℝ Ψ.toEquiv (p₀ + δ • w)) := fun w => by
    have h1 : HasFDerivAt (fun x : Euc 2 => Ψ.toEquiv p₀ + δ • M x) (δ • M) w := by
      simpa using (M.hasFDerivAt.const_smul δ).const_add (Ψ.toEquiv p₀)
    have h2 : HasFDerivAt (fun x : Euc 2 => p₀ + δ • x)
        (δ • ContinuousLinearMap.id ℝ (Euc 2)) w :=
      ((hasFDerivAt_id w).const_smul δ).const_add p₀
    have h3 : HasFDerivAt (fun x : Euc 2 => Ψ.toEquiv (p₀ + δ • x))
        ((fderiv ℝ Ψ.toEquiv (p₀ + δ • w)).comp (δ • ContinuousLinearMap.id ℝ (Euc 2))) w :=
      (Ψ.contDiff_toFun.differentiable (by simp) _).hasFDerivAt.comp w h2
    have h4 : HasFDerivAt f
        ((1 - χ) • (δ • M) +
          χ • ((fderiv ℝ Ψ.toEquiv (p₀ + δ • w)).comp (δ • ContinuousLinearMap.id ℝ (Euc 2)))) w :=
      (h1.const_smul (1 - χ)).add (h3.const_smul χ)
    rw [h4.fderiv]
    apply ContinuousLinearMap.ext; intro v
    change (1 - χ) • (δ • M v) + χ • (fderiv ℝ Ψ.toEquiv (p₀ + δ • w) (δ • v)) =
      δ • ((1 - χ) • M v + χ • fderiv ℝ Ψ.toEquiv (p₀ + δ • w) v)
    rw [map_smul, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      mul_comm (1 - χ) δ, mul_comm χ δ]
  have hf_bij : ∀ w : Euc 2, ‖w‖ < 3 / 2 → Function.Bijective (fderiv ℝ f w) := fun w hw => by
    suffices hinj : Function.Injective (fderiv ℝ f w) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [hf_fderiv w] at hv
    have hv' : ((1 - χ) • M + χ • fderiv ℝ Ψ.toEquiv (p₀ + δ • w)) v = 0 :=
      (smul_eq_zero.mp hv).resolve_left hδ0.ne'
    have hsplit : M v = -(χ • (fderiv ℝ Ψ.toEquiv (p₀ + δ • w) - M) v) := by
      have : M v + χ • (fderiv ℝ Ψ.toEquiv (p₀ + δ • w) - M) v = 0 := by
        rw [← hv']; simp [sub_smul, one_smul, smul_sub]; abel
      exact eq_neg_of_add_eq_zero_left this
    have hnv : ‖v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
      calc ‖v‖ = ‖Minv (M v)‖ := by rw [hMinv_left]
        _ = ‖Minv (-(χ • (fderiv ℝ Ψ.toEquiv (p₀ + δ • w) - M) v))‖ := by rw [hsplit]
        _ ≤ ‖Minv‖ * ‖-(χ • (fderiv ℝ Ψ.toEquiv (p₀ + δ • w) - M) v)‖ := Minv.le_opNorm _
        _ = ‖Minv‖ * (χ * ‖(fderiv ℝ Ψ.toEquiv (p₀ + δ • w) - M) v‖) := by
            rw [norm_neg, norm_smul, Real.norm_of_nonneg hχ0]
        _ ≤ ‖Minv‖ * (1 * (c * ‖v‖)) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            refine mul_le_mul hχ1 ((ContinuousLinearMap.le_opNorm _ v).trans
              (mul_le_mul_of_nonneg_right (hderiv_err w hw).le (norm_nonneg v)))
              (norm_nonneg _) zero_le_one
        _ ≤ (1 / 2 : ℝ) * ‖v‖ := by
            have hmc : ‖Minv‖ * c ≤ 1 / 2 := by
              dsimp only [c]; rw [mul_one_div,
                div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (‖Minv‖ + 1))]; linarith
            nlinarith [norm_nonneg v]
    exact norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg v))
  have hf_inj : Set.InjOn f ClosedD2 := by
    intro w₁ hw₁ w₂ hw₂ hEq
    let g : Euc 2 → Euc 2 := fun w => f w - δ • M w
    have hg_diff : ∀ w ∈ ClosedD2, DifferentiableAt ℝ g w := fun w _ =>
      (hf_cd.differentiable (by simp) w).sub (M.differentiableAt.const_smul δ)
    have hg_bound : ∀ w ∈ ClosedD2, ‖fderiv ℝ g w‖ ≤ δ * c := fun w hw => by
      have hwlt : ‖w‖ < 3 / 2 := (mem_closedBall_zero_iff.mp hw).trans_lt (by norm_num)
      have hfdg : fderiv ℝ g w = (δ * χ) • (fderiv ℝ Ψ.toEquiv (p₀ + δ • w) - M) := by
        have h1 : HasFDerivAt f (fderiv ℝ f w) w := (hf_cd.differentiable (by simp) w).hasFDerivAt
        have h2 : HasFDerivAt (fun x => δ • M x) (δ • M) w := M.hasFDerivAt.const_smul δ
        have h3 : HasFDerivAt g (fderiv ℝ f w - δ • M) w := h1.sub h2
        rw [h3.fderiv, hf_fderiv w]
        ext v; simp [sub_smul, smul_sub, smul_add, mul_smul]; abel
      rw [hfdg, norm_smul, Real.norm_of_nonneg (mul_nonneg hδ0.le hχ0)]
      calc δ * χ * ‖fderiv ℝ Ψ.toEquiv (p₀ + δ • w) - M‖
          ≤ δ * 1 * c := mul_le_mul (mul_le_mul_of_nonneg_left hχ1 hδ0.le) (hderiv_err w hwlt).le
            (norm_nonneg _) (by positivity)
        _ = δ * c := by ring
    have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le hg_diff hg_bound
      (convex_closedBall 0 1) hw₁ hw₂
    have hg_sub : g w₂ - g w₁ = -(δ • M (w₂ - w₁)) := by
      dsimp only [g]; rw [hEq, map_sub, smul_sub]; abel
    rw [hg_sub, norm_neg, norm_smul, Real.norm_of_nonneg hδ0.le] at hlip
    have hlb : ‖w₂ - w₁‖ ≤ ‖Minv‖ * ‖M (w₂ - w₁)‖ := by
      calc ‖w₂ - w₁‖ = ‖Minv (M (w₂ - w₁))‖ := by rw [hMinv_left]
        _ ≤ ‖Minv‖ * ‖M (w₂ - w₁)‖ := Minv.le_opNorm _
    have hM_le : ‖M (w₂ - w₁)‖ ≤ c * ‖w₂ - w₁‖ :=
      le_of_mul_le_mul_left (by simpa [mul_assoc] using hlip) hδ0
    have hmc : ‖Minv‖ * c ≤ 1 / 2 := by
      dsimp only [c]; rw [mul_one_div,
        div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (‖Minv‖ + 1))]; linarith
    have hle : ‖w₂ - w₁‖ ≤ (1 / 2 : ℝ) * ‖w₂ - w₁‖ := by
      calc ‖w₂ - w₁‖ ≤ ‖Minv‖ * (c * ‖w₂ - w₁‖) :=
            hlb.trans (mul_le_mul_of_nonneg_left hM_le (norm_nonneg _))
        _ = (‖Minv‖ * c) * ‖w₂ - w₁‖ := by ring
        _ ≤ (1 / 2 : ℝ) * ‖w₂ - w₁‖ := mul_le_mul_of_nonneg_right hmc (norm_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))).symm
  exact ⟨hf_cd, hf_bij, hf_inj⟩

/-- Smooth strictly increasing 1D speed-change reparametrization `τ : ℝ → ℝ` with exact linear
tail `c₁ * (s - a)` near `s ≤ a + η`, exact target `τ b = L_tot`, and exact linear exit
`L_tot + c₂ * (s - b)` near `s ≥ b - η`. -/
theorem childBAnn_speedReparam {a b c₁ L_tot : ℝ}
    (hab : a < b) (hc₁ : 0 < c₁) (hL : 0 < L_tot) :
    ∃ (η c₂ : ℝ) (τ : ℝ → ℝ),
      0 < η ∧ 4 * η < b - a ∧ 0 < c₂ ∧
      ContDiff ℝ ∞ τ ∧
      (∀ s, 0 < deriv τ s) ∧
      StrictMono τ ∧
      (∀ s ≤ a + η, τ s = c₁ * (s - a)) ∧
      (∀ s, b - η ≤ s → τ s = L_tot + c₂ * (s - b)) := by
  let η : ℝ := min ((b - a) / 8) (L_tot / (6 * c₁))
  have hη0 : 0 < η := lt_min (by linarith) (by positivity)
  have h4η : 4 * η < b - a := by have := min_le_left ((b - a) / 8) (L_tot / (6 * c₁)); linarith
  have h3ηc : 3 * η * c₁ ≤ L_tot / 2 := by
    have h1 : η ≤ L_tot / (6 * c₁) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * c₁)).mp h1
    linarith
  let b_f : ℝ → ℝ := fun x => Real.smoothTransition ((x - (a + η)) / η)
  have hbf_cd : ContDiff ℝ ∞ b_f :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const η)
  have hbf_0 : ∀ x ≤ a + η, b_f x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη0.le)
  have hbf_1 : ∀ x, a + 2 * η ≤ x → b_f x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le ((one_le_div hη0).mpr (by linarith))
  have hbf_bd : ∀ x, 0 ≤ b_f x ∧ b_f x ≤ 1 := fun x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let I₀ : ℝ := ∫ x in a..b, (1 - b_f x)
  let I₁ : ℝ := ∫ x in a..b, b_f x
  have hInt0 : IntervalIntegrable (fun x => 1 - b_f x) MeasureTheory.volume a b :=
    (continuous_const.sub hbf_cd.continuous).intervalIntegrable a b
  have hInt1 : IntervalIntegrable b_f MeasureTheory.volume a b :=
    hbf_cd.continuous.intervalIntegrable a b
  have hsum : I₀ + I₁ = b - a := by
    dsimp only [I₀, I₁]; rw [← intervalIntegral.integral_add hInt0 hInt1]
    simp [intervalIntegral.integral_const]
  have hI₀_le : I₀ ≤ 2 * η := by
    have hf_cont : Continuous (fun x : ℝ => 1 - b_f x) := continuous_const.sub hbf_cd.continuous
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hf_cont.intervalIntegrable a (a + 2 * η)) (hf_cont.intervalIntegrable (a + 2 * η) b)
    have hzero : ∫ x in (a + 2 * η)..b, (1 - b_f x) = 0 :=
      (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun x hx => by
        rw [Set.uIcc_of_le (by linarith)] at hx; rw [hbf_1 x hx.1, sub_self]).trans
        intervalIntegral.integral_zero
    have hle1 : ∫ x in a..(a + 2 * η), (1 - b_f x) ≤ 2 * η := by
      have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
        (by linarith : a ≤ a + 2 * η) (hf_cont.intervalIntegrable a (a + 2 * η))
        ((continuous_const (y := (1 : ℝ))).intervalIntegrable a (a + 2 * η))
        (fun x _ => by linarith [(hbf_bd x).1])
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h; linarith
    dsimp only [I₀]; linarith
  have hI₁_pos : 0 < I₁ := by linarith
  let c₂ : ℝ := (L_tot - c₁ * I₀) / I₁
  have hc₂0 : 0 < c₂ := div_pos (by nlinarith) hI₁_pos
  let v : ℝ → ℝ := fun x => c₁ * (1 - b_f x) + c₂ * b_f x
  have hv_cd : ContDiff ℝ ∞ v :=
    (contDiff_const.mul (contDiff_const.sub hbf_cd)).add (contDiff_const.mul hbf_cd)
  have hv_pos : ∀ x, 0 < v x := fun x => by
    dsimp only [v]; obtain ⟨h0, h1⟩ := hbf_bd x
    have hmin : min c₁ c₂ ≤ c₁ * (1 - b_f x) + c₂ * b_f x := by
      have h1' : min c₁ c₂ * (1 - b_f x) ≤ c₁ * (1 - b_f x) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
      have h2' : min c₁ c₂ * b_f x ≤ c₂ * b_f x :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) h0
      linarith
    exact lt_of_lt_of_le (lt_min hc₁ hc₂0) hmin
  let τ : ℝ → ℝ := fun s => ∫ x in a..s, v x
  obtain ⟨hτ_cd, hτ_d⟩ := s31c_contDiff_integral hv_cd a
  have hτ_b : τ b = L_tot := by
    dsimp only [τ, v]
    rw [intervalIntegral.integral_add (hInt0.const_mul c₁) (hInt1.const_mul c₂),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    change c₁ * I₀ + c₂ * I₁ = L_tot
    dsimp only [c₂]; field_simp [hI₁_pos.ne']; ring
  refine ⟨η, c₂, τ, hη0, h4η, hc₂0, hτ_cd, fun s => by rw [(hτ_d s).deriv]; exact hv_pos s,
    strictMono_of_deriv_pos fun s => by rw [(hτ_d s).deriv]; exact hv_pos s,
    fun s hs => ?_, fun s hs => ?_⟩
  · have hcon : ∀ x ∈ Set.uIcc a s, v x = c₁ := fun x hx => by
      have hxle : x ≤ a + η := by
        rcases le_total a s with h | h
        · rw [Set.uIcc_of_le h] at hx; linarith [hx.2]
        · rw [Set.uIcc_of_ge h] at hx; linarith [hx.2]
      dsimp only [v]; rw [hbf_0 x hxle]; ring
    dsimp only [τ]
    rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_const, smul_eq_mul]; ring
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hv_cd.continuous.intervalIntegrable a b) (hv_cd.continuous.intervalIntegrable b s)
    have hcon : ∀ x ∈ Set.uIcc b s, v x = c₂ := fun x hx => by
      have hxge : a + 2 * η ≤ x := by
        rcases le_total b s with h | h
        · rw [Set.uIcc_of_le h] at hx; linarith [hx.1]
        · rw [Set.uIcc_of_ge h] at hx; linarith [hx.1]
      dsimp only [v]; rw [hbf_1 x hxge]; ring
    dsimp only [τ] at hτ_b ⊢
    rw [← hsplit, hτ_b, intervalIntegral.integral_congr hcon, intervalIntegral.integral_const,
      smul_eq_mul]; ring

end TaylorAndSpeed

/-! ## Section 2: Strip Orientation & Composed 3D Quarter-Turn Strip Regularity -/

section StripOrientAndTurn

/-- Adjust a `SmoothEucDiffeo 2` by optional reflection `t ↦ 2y - t` so that
`0 < det (fderiv ℝ Ψ_adj (1/4, y) ∘ tgReflY2D flipW)`, while fixing `(-1/4, y)`, `(1/4, y)`
and the strip box `{|v 0| ≤ 1/4 + d, |v 1 - y| ≤ d}` setwise. -/
lemma childBAnn_orient_strip_diffeo (Ψ : SmoothEucDiffeo 2) (y : ℝ) (flipW : Bool) :
    ∃ Ψ_adj : SmoothEucDiffeo 2,
      Ψ_adj.toEquiv (WithLp.toLp 2 ![-(1 / 4 : ℝ), y]) =
        Ψ.toEquiv (WithLp.toLp 2 ![-(1 / 4 : ℝ), y]) ∧
      Ψ_adj.toEquiv (WithLp.toLp 2 ![(1 / 4 : ℝ), y]) =
        Ψ.toEquiv (WithLp.toLp 2 ![(1 / 4 : ℝ), y]) ∧
      (∀ d : ℝ, ∀ v : Euc 2, |v 0| ≤ 1 / 4 + d → |v 1 - y| ≤ d →
        ∃ v' : Euc 2, |v' 0| ≤ 1 / 4 + d ∧ |v' 1 - y| ≤ d ∧ Ψ_adj.toEquiv v = Ψ.toEquiv v') ∧
      0 < LinearMap.det ((fderiv ℝ Ψ_adj.toEquiv (WithLp.toLp 2 ![(1 / 4 : ℝ), y])).comp
        (tgReflY2D flipW)).toLinearMap := by
  let p_hit : Euc 2 := WithLp.toLp 2 ![(1 / 4 : ℝ), y]
  let M₀ : Euc 2 →L[ℝ] Euc 2 := (fderiv ℝ Ψ.toEquiv p_hit).comp (tgReflY2D flipW)
  have hM₀_bij : Function.Bijective M₀ := by
    have hΨ_bij : Function.Bijective (fderiv ℝ Ψ.toEquiv p_hit) := by
      have hd1 := Ψ.contDiff_toFun.differentiable (by simp) p_hit
      have hd2 := Ψ.contDiff_invFun.differentiable (by simp) (Ψ.toEquiv p_hit)
      have hc := fderiv_comp p_hit hd2 hd1
      rw [show Ψ.toEquiv.symm ∘ Ψ.toEquiv = id from funext Ψ.toEquiv.symm_apply_apply,
        fderiv_id] at hc
      have hinj : Function.Injective (fderiv ℝ Ψ.toEquiv p_hit) := fun a b hab => by
        have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L a) hc
        have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L b) hc
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
        rw [h1, h2, hab]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hR_bij : Function.Bijective (tgReflY2D flipW) :=
      Function.bijective_iff_has_inverse.mpr
        ⟨tgReflY2D flipW, tgReflY2D_invol flipW, tgReflY2D_invol flipW⟩
    exact hΨ_bij.comp hR_bij
  have hdet_ne : LinearMap.det M₀.toLinearMap ≠ 0 := by
    intro h0
    let L_inv := (LinearEquiv.ofBijective M₀.toLinearMap hM₀_bij).symm.toLinearMap
    have h1 : LinearMap.det (L_inv.comp M₀.toLinearMap) = 1 := by
      rw [show L_inv.comp M₀.toLinearMap = LinearMap.id from
        LinearMap.ext fun v =>
          LinearEquiv.symm_apply_apply (LinearEquiv.ofBijective M₀.toLinearMap hM₀_bij) v,
        LinearMap.det_id]
    rw [LinearMap.det_comp, h0, mul_zero] at h1; norm_num at h1
  rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
  · let R_y : Euc 2 → Euc 2 := fun v => WithLp.toLp 2 ![v 0, 2 * y - v 1]
    have hRy_invol : Function.Involutive R_y := fun v => by ext i; fin_cases i <;> simp [R_y]
    have hRy_cd : ContDiff ℝ ∞ R_y := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    let eRy : Euc 2 ≃ Euc 2 := ⟨R_y, R_y, hRy_invol, hRy_invol⟩
    let Ψ_adj : SmoothEucDiffeo 2 :=
      { toEquiv := eRy.trans Ψ.toEquiv
        contDiff_toFun := Ψ.contDiff_toFun.comp hRy_cd
        contDiff_invFun := hRy_cd.comp Ψ.contDiff_invFun }
    have hRy_p : R_y p_hit = p_hit := by ext i; fin_cases i <;> (simp [R_y, p_hit]; try ring)
    have hRy_fd : fderiv ℝ R_y p_hit = tgReflY2D false := by
      have h : HasFDerivAt R_y (tgReflY2D false) p_hit := by
        have hlin : R_y = fun v => WithLp.toLp 2 ![(0 : ℝ), 2 * y] + tgReflY2D false v := by
          ext v i; fin_cases i <;> (simp [R_y, tgReflY2D]; try ring)
        rw [hlin]; exact (tgReflY2D false).hasFDerivAt.const_add _
      exact h.fderiv
    have hdet_refl : LinearMap.det (tgReflY2D false).toLinearMap = -1 := by
      let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two]
      simp [b2, tgReflY2D, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
    refine ⟨Ψ_adj, ?_, ?_, fun d v h0 h1 => ⟨R_y v, ?_, ?_, rfl⟩, ?_⟩
    · change Ψ.toEquiv (R_y _) = _; congr 1; ext i; fin_cases i <;> (simp [R_y]; try ring)
    · change Ψ.toEquiv (R_y p_hit) = _; rw [hRy_p]
    · simpa [R_y] using h0
    · change |2 * y - v 1 - y| ≤ d
      rwa [show 2 * y - v 1 - y = -(v 1 - y) by ring, abs_neg]
    · have hcomp_fd : fderiv ℝ Ψ_adj.toEquiv p_hit =
          (fderiv ℝ Ψ.toEquiv p_hit).comp (tgReflY2D false) := by
        change fderiv ℝ (Ψ.toEquiv ∘ R_y) p_hit = _
        rw [fderiv_comp p_hit (Ψ.contDiff_toFun.differentiable (by simp) (R_y p_hit))
          (hRy_cd.differentiable (by simp) p_hit), hRy_p, hRy_fd]
      rw [hcomp_fd]
      have h1 : (((fderiv ℝ Ψ.toEquiv p_hit).comp (tgReflY2D false)).comp
          (tgReflY2D flipW)).toLinearMap = M₀.toLinearMap.comp (tgReflY2D false).toLinearMap := by
        ext v i; fin_cases i <;> cases flipW <;> simp [M₀, tgReflY2D]
      rw [h1, LinearMap.det_comp, hdet_refl]; linarith
  · exact ⟨Ψ, rfl, rfl, fun _ v h0 h1 => ⟨v, h0, h1, rfl⟩, hpos⟩

/-- Smoothness, `fderiv`-bijectivity, and injectivity of the composed 3D quarter-turn map
`G(s, w₀, w₁) = (Ψ(s₀ - (F_q (τ s, σ * w₀)) 1, y + δ_w * w₁), R₀ - (F_q (τ s, σ * w₀)) 0)`
(parameterized by `σ ∈ {-1, +1}` and `swap : Bool` so it serves both entry and exit turns!). -/
lemma childBAnn_turnStrip3D_regular
    (Ψ : SmoothEucDiffeo 2) (F_q : Euc 2 → Euc 2) (τ : ℝ → ℝ)
    (s₀ y R₀ δ_w σ : ℝ) (hδw0 : 0 < δ_w) (hσ : σ ≠ 0)
    (hFq_cd : ContDiff ℝ ∞ F_q)
    (hFq_bij : ∀ q : Euc 2, |q 1| ≤ 3 / 2 → Function.Bijective (fderiv ℝ F_q q))
    (hFq_inj : Set.InjOn F_q {q : Euc 2 | |q 1| ≤ 1})
    (hτ_cd : ContDiff ℝ ∞ τ) (hτ_dpos : ∀ s, 0 < deriv τ s) (hτ_mono : StrictMono τ)
    (swap : Bool) :
    let G : Euc 3 → Euc 3 := fun p =>
      let fq := F_q (WithLp.toLp 2 ![τ (p 0), σ * p 1])
      let pt := Ψ.toEquiv (WithLp.toLp 2 ![s₀ - (if swap then fq 0 else fq 1), y + δ_w * p 2])
      WithLp.toLp 2 ![pt 0, pt 1, R₀ - (if swap then fq 1 else fq 0)]
    ContDiff ℝ ∞ G ∧
    (∀ p : Euc 3, |σ * p 1| ≤ 3 / 2 → Function.Bijective (fderiv ℝ G p)) ∧
    Set.InjOn G {p : Euc 3 | |σ * p 1| ≤ 1} := by
  intro G
  let E_pre : Euc 3 → Euc 3 := fun q =>
    let fq := F_q (WithLp.toLp 2 ![τ (q 0), σ * q 1])
    WithLp.toLp 2 ![fq 0, fq 1, y + δ_w * q 2]
  let E_post : Euc 3 → Euc 3 := fun q =>
    let pt := Ψ.toEquiv (WithLp.toLp 2 ![s₀ - (if swap then q 0 else q 1), q 2])
    WithLp.toLp 2 ![pt 0, pt 1, R₀ - (if swap then q 1 else q 0)]
  let E_post_inv : Euc 3 → Euc 3 := fun q =>
    let uv := Ψ.toEquiv.symm (WithLp.toLp 2 ![q 0, q 1])
    WithLp.toLp 2 ![if swap then s₀ - uv 0 else R₀ - q 2,
                    if swap then R₀ - q 2 else s₀ - uv 0, uv 1]
  have hcomp_eq : G = E_post ∘ E_pre := by
    funext q; ext i; fin_cases i <;> cases swap <;> rfl
  have hEpost_cd : ContDiff ℝ ∞ E_post := by
    have hp0 : ContDiff ℝ ∞ (fun q : Euc 3 => q 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun q : Euc 3 => q 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    have hp2 : ContDiff ℝ ∞ (fun q : Euc 3 => q 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    have hcoordA : ContDiff ℝ ∞ (fun q : Euc 3 => if swap then q 0 else q 1) := by
      cases swap; exact hp1; exact hp0
    have hcoordB : ContDiff ℝ ∞ (fun q : Euc 3 => if swap then q 1 else q 0) := by
      cases swap; exact hp0; exact hp1
    have hpt : ContDiff ℝ ∞ (fun q : Euc 3 =>
        Ψ.toEquiv (WithLp.toLp 2 ![s₀ - (if swap then q 0 else q 1), q 2])) :=
      Ψ.contDiff_toFun.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
        (contDiff_pi.mpr fun i => by fin_cases i; exact contDiff_const.sub hcoordA; exact hp2))
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hpt
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hpt
      · exact contDiff_const.sub hcoordB)
  have hEpost_inv_cd : ContDiff ℝ ∞ E_post_inv := by
    have hp0 : ContDiff ℝ ∞ (fun q : Euc 3 => q 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun q : Euc 3 => q 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    have hp2 : ContDiff ℝ ∞ (fun q : Euc 3 => q 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    have huv : ContDiff ℝ ∞ (fun q : Euc 3 => Ψ.toEquiv.symm (WithLp.toLp 2 ![q 0, q 1])) :=
      Ψ.contDiff_invFun.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
        (contDiff_pi.mpr fun i => by fin_cases i; exact hp0; exact hp1))
    have h0 : ContDiff ℝ ∞ (fun q : Euc 3 => s₀ - (Ψ.toEquiv.symm (WithLp.toLp 2 ![q 0, q 1])) 0) :=
      contDiff_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp huv)
    have h2 : ContDiff ℝ ∞ (fun q : Euc 3 => R₀ - q 2) := contDiff_const.sub hp2
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · cases swap; exact h2; exact h0
      · cases swap; exact h0; exact h2
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp huv)
  have hEpost_left : E_post_inv ∘ E_post = id := by
    funext q
    have hsymm : Ψ.toEquiv.symm (WithLp.toLp 2 ![(E_post q) 0, (E_post q) 1]) =
        WithLp.toLp 2 ![s₀ - (if swap then q 0 else q 1), q 2] := by
      rw [show (WithLp.toLp 2 ![(E_post q) 0, (E_post q) 1] : Euc 2) =
          Ψ.toEquiv (WithLp.toLp 2 ![s₀ - (if swap then q 0 else q 1), q 2]) by
        ext j; fin_cases j <;> rfl, Ψ.toEquiv.symm_apply_apply]
    ext i; fin_cases i <;> cases swap
    · change R₀ - (R₀ - q 0) = q 0; ring
    · change s₀ - (Ψ.toEquiv.symm (WithLp.toLp 2 ![(E_post q) 0, (E_post q) 1])) 0 = q 0
      rw [hsymm]; simp
    · change s₀ - (Ψ.toEquiv.symm (WithLp.toLp 2 ![(E_post q) 0, (E_post q) 1])) 0 = q 1
      rw [hsymm]; simp
    · change R₀ - (R₀ - q 1) = q 1; ring
    · change (Ψ.toEquiv.symm (WithLp.toLp 2 ![(E_post q) 0, (E_post q) 1])) 1 = q 2
      rw [hsymm]; rfl
    · change (Ψ.toEquiv.symm (WithLp.toLp 2 ![(E_post q) 0, (E_post q) 1])) 1 = q 2
      rw [hsymm]; rfl
  have hEpre_cd : ContDiff ℝ ∞ E_pre := by
    have hp0 : ContDiff ℝ ∞ (fun q : Euc 3 => q 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun q : Euc 3 => q 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
    have hp2 : ContDiff ℝ ∞ (fun q : Euc 3 => q 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
    have hfq : ContDiff ℝ ∞ (fun q : Euc 3 => F_q (WithLp.toLp 2 ![τ (q 0), σ * q 1])) :=
      hFq_cd.comp ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
        (contDiff_pi.mpr fun i => by
          fin_cases i; exact hτ_cd.comp hp0; exact contDiff_const.mul hp1))
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hfq
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hfq
      · exact contDiff_const.add (contDiff_const.mul hp2))
  refine ⟨hcomp_eq ▸ hEpost_cd.comp hEpre_cd, fun p hp => ?_, fun a ha b hb hEq => ?_⟩
  · suffices hinj : Function.Injective (fderiv ℝ G p) from
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    rw [hcomp_eq, fderiv_comp p (hEpost_cd.differentiable (by simp) _)
      (hEpre_cd.differentiable (by simp) p)]
    have hEpost_inj : Function.Injective (fderiv ℝ E_post (E_pre p)) := by
      have hc := fderiv_comp (E_pre p) (hEpost_inv_cd.differentiable (by simp) _)
        (hEpost_cd.differentiable (by simp) _)
      rw [hEpost_left, fderiv_id] at hc
      intro u v huv
      have h1 := congrArg (fun L : Euc 3 →L[ℝ] Euc 3 => L u) hc
      have h2 := congrArg (fun L : Euc 3 →L[ℝ] Euc 3 => L v) hc
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [h1, h2, huv]
    refine hEpost_inj.comp ?_
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hγ := hv ▸ childBAnn_hasDerivAt_comp_line (hEpre_cd.differentiable (by simp) p)
    have hv2 : v 2 = 0 := by
      have h1 : HasDerivAt (fun t : ℝ => y + δ_w * (p 2 + t * v 2)) (δ_w * v 2) 0 :=
        (((((hasDerivAt_id (0 : ℝ)).mul_const (v 2)).const_add (p 2)).congr_deriv
          (one_mul _)).const_mul δ_w).const_add y
      have h2 : HasDerivAt (fun t : ℝ => y + δ_w * (p 2 + t * v 2)) 0 0 :=
        (childBAnn_hasDerivAt_proj hγ 2).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => by simp [E_pre])
      exact (mul_eq_zero.mp (h1.unique h2)).resolve_left hδw0.ne'
    let q₂ : Euc 2 := WithLp.toLp 2 ![τ (p 0), σ * p 1]
    let dq₂ : Euc 2 := WithLp.toLp 2 ![deriv τ (p 0) * v 0, σ * v 1]
    have hq₂_d : HasDerivAt (fun t : ℝ =>
        (WithLp.toLp 2 ![τ (p 0 + t * v 0), σ * (p 1 + t * v 1)] : Euc 2)) dq₂ 0 := by
      have ha : HasDerivAt (fun t : ℝ => p 0 + t * v 0) (v 0) 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (v 0)).const_add (p 0)).congr_deriv (one_mul _)
      have hτd : HasDerivAt (fun t : ℝ => τ (p 0 + t * v 0)) (deriv τ (p 0) * v 0) 0 :=
        HasDerivAt.comp (h₂ := τ) 0
          (by simpa using (hτ_cd.differentiable (by simp) (p 0)).hasDerivAt) ha
      have h1d : HasDerivAt (fun t : ℝ => σ * (p 1 + t * v 1)) (σ * v 1) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).mul_const (v 1)).const_add (p 1)).congr_deriv
          (one_mul _)).const_mul σ
      have hpi : HasDerivAt (fun t : ℝ => fun i : Fin 2 => match i with
          | ⟨0, _⟩ => τ (p 0 + t * v 0) | ⟨1, _⟩ => σ * (p 1 + t * v 1))
          (fun i : Fin 2 => match i with
            | ⟨0, _⟩ => deriv τ (p 0) * v 0 | ⟨1, _⟩ => σ * v 1) 0 :=
        hasDerivAt_pi.mpr fun i => by fin_cases i; exact hτd; exact h1d
      exact (((EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0
        hpi).congr_deriv (by ext i; fin_cases i <;> rfl)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => by ext i; fin_cases i <;> rfl)
    have hFqγ : HasDerivAt (fun t : ℝ =>
        F_q (WithLp.toLp 2 ![τ (p 0 + t * v 0), σ * (p 1 + t * v 1)]))
        (fderiv ℝ F_q q₂ dq₂) 0 := by
      have h1 : HasFDerivAt F_q (fderiv ℝ F_q q₂)
          (WithLp.toLp 2 ![τ (p 0 + (0 : ℝ) * v 0), σ * (p 1 + (0 : ℝ) * v 1)]) := by
        simpa [q₂] using (hFq_cd.differentiable (by simp) q₂).hasFDerivAt
      exact h1.comp_hasDerivAt 0 hq₂_d
    have hf0 : (fderiv ℝ F_q q₂ dq₂) 0 = 0 :=
      (childBAnn_hasDerivAt_proj hFqγ 0).unique
        ((childBAnn_hasDerivAt_proj hγ 0).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => by simp [E_pre]))
    have hf1 : (fderiv ℝ F_q q₂ dq₂) 1 = 0 :=
      (childBAnn_hasDerivAt_proj hFqγ 1).unique
        ((childBAnn_hasDerivAt_proj hγ 1).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => by simp [E_pre]))
    have hdq₂0 : dq₂ = 0 := (injective_iff_map_eq_zero _).mp (hFq_bij q₂ (by simpa [q₂] using hp)).1
      dq₂ (by ext i; fin_cases i; exact hf0; exact hf1)
    have hv0 : v 0 = 0 := by
      have h := congrArg (fun x : Euc 2 => x 0) hdq₂0
      exact (mul_eq_zero.mp (by simpa [dq₂] using h)).resolve_left (hτ_dpos (p 0)).ne'
    have hv1 : v 1 = 0 := by
      have h := congrArg (fun x : Euc 2 => x 1) hdq₂0
      exact (mul_eq_zero.mp (by simpa [dq₂] using h)).resolve_left hσ
    ext i; fin_cases i; exact hv0; exact hv1; exact hv2
  · have hEpre_eq : E_pre a = E_pre b := by
      have h := congrArg E_post_inv (by simpa [hcomp_eq] using hEq)
      simpa only [← Function.comp_apply (f := E_post_inv) (g := E_post), hEpost_left, id_eq] using h
    have hfq0 : (F_q (WithLp.toLp 2 ![τ (a 0), σ * a 1])) 0 =
        (F_q (WithLp.toLp 2 ![τ (b 0), σ * b 1])) 0 := by
      simpa [E_pre] using congrArg (fun v : Euc 3 => v 0) hEpre_eq
    have hfq1 : (F_q (WithLp.toLp 2 ![τ (a 0), σ * a 1])) 1 =
        (F_q (WithLp.toLp 2 ![τ (b 0), σ * b 1])) 1 := by
      simpa [E_pre] using congrArg (fun v : Euc 3 => v 1) hEpre_eq
    have h2eq : a 2 = b 2 := by
      have h := congrArg (fun v : Euc 3 => v 2) hEpre_eq
      simp only [E_pre, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
      exact mul_left_cancel₀ hδw0.ne' (add_left_cancel h)
    have hqeq : (WithLp.toLp 2 ![τ (a 0), σ * a 1] : Euc 2) = WithLp.toLp 2 ![τ (b 0), σ * b 1] :=
      hFq_inj (by simpa using ha) (by simpa using hb) (by ext i; fin_cases i; exact hfq0; exact hfq1)
    have h0eq : a 0 = b 0 := hτ_mono.injective (by simpa using congrArg (fun v : Euc 2 => v 0) hqeq)
    have h1eq : a 1 = b 1 :=
      mul_left_cancel₀ hσ (by simpa using congrArg (fun v : Euc 2 => v 1) hqeq)
    ext i; fin_cases i; exact h0eq; exact h1eq; exact h2eq

end StripOrientAndTurn

#print axioms childBAnn_taylor_homotopy_regular
#print axioms childBAnn_speedReparam
#print axioms childBAnn_orient_strip_diffeo
#print axioms childBAnn_turnStrip3D_regular

end Poincare4DModern.Core
