import Poincare4DModern.Outer.BKKPR20_Step1_Close6_Lv3b_BadSet
import Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade01A_SmoothProj
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeNoCrossingSpread5D

/-!
# Close6 Lv3c — a clean nudge at one surviving index-three point

Let `x` be an index-three critical point with an adapted chart of radius `r`, and `b > f x + r²/8`.
Assume every critical point `z` of the compact trap `K_T = {f x ≤ f ≤ b, r_sm ≤ r_sm x + 1 + R}`
with `f z > f x` is an *obstacle* (index `2` or `3`, exact linear-model field chart).

`close6Lv_exists_clean_nudge` produces a field `X'`, equal to `X` outside a compact chart ball and
above the level `f x + r²/32`, gradient-like with the same critical points and bounded spread,
such that for *every* complete flow `Φ'` of a field agreeing with `X'` on an open `W' ⊇ K_T ∪ chart`,
every point of the local ascending circle of radius `√η₀` reaches the level `b` through regular
points of `W'`.  The direction of the nudge is chosen outside the `volume`-null bad set of Lv3b.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function MeasureTheory
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold

section Close6LvCleanHelpers

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Euc 5) M]
  [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]

omit [T2Space M] in
/-- Inside an adapted chart every non-central point is regular. -/
lemma close6Lv_chart_pos {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ f)
    (X : SmoothVectorField 5 M) {x : M} {φ : OpenPartialHomeomorph M (Euc 5)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ M) {r : ℝ}
    (hcb : Metric.closedBall (0 : Euc 5) r ⊆ φ.target) {k : ℕ}
    (hF : ∀ y ∈ Metric.closedBall (0 : Euc 5) r, f (φ.symm y) = f x + morseQuad k 5 y)
    (hXm : ∀ y ∈ Metric.closedBall (0 : Euc 5) r, chartVec φ X.toFun y = morseGrad2 k y)
    {y : Euc 5} (hy : y ∈ Metric.ball (0 : Euc 5) r) (hy0 : y ≠ 0) :
    0 < X.lieDeriv f (φ.symm y) := by
  have hyt : y ∈ φ.target := hcb (Metric.ball_subset_closedBall hy)
  rw [X.lieDeriv_chart hf hφ hyt, hXm y (Metric.ball_subset_closedBall hy)]
  have hev : f ∘ φ.symm =ᶠ[𝓝 y] fun z => f x + morseQuad k 5 z := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    exact hF z (Metric.ball_subset_closedBall hz)
  rw [hev.fderiv_eq, fderiv_const_add, fderiv_morseQuad_morseGrad2]
  have : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  positivity

omit [T2Space M] in
/-- An integral curve of `Y` along which `Y = X` is an integral curve of `X`. -/
lemma close6Lv_integralCurve_of_eq {X Y : SmoothVectorField 5 M} {γ : ℝ → M} {I J : Set ℝ}
    (hγ : Y.IsIntegralCurve γ I) (hJI : J ⊆ I)
    (heq : ∀ t ∈ J, Y.toFun (γ t) = X.toFun (γ t)) : X.IsIntegralCurve γ J := by
  refine ⟨hγ.1.mono hJI, fun t ht e he hs => ?_⟩
  have h := hγ.2 t (hJI ht) e he hs
  unfold chartVec at h ⊢
  rw [e.left_inv hs] at h ⊢
  rwa [← heq t ht]

end Close6LvCleanHelpers

section Close6LvShellConstants

/-- The shell constants used at a survivor of chart radius `r`: `c₁ = r²/64`, `c₂ = r²/32`,
`η₀ = r²/2048`; beyond `T₂` (with `e^{4T₂} = 64`) the shell profile vanishes and the
displacement `κ(T₂)` is positive. -/
lemma close6Lv_shell_const {r : ℝ} (hr : 0 < r) (h12 : r ^ 2 / 64 < r ^ 2 / 32) :
    ∃ T₂ : ℝ, Real.exp (4 * T₂) = 64 ∧
      (∀ s ≥ T₂, close6LvShellBump h12 (r ^ 2 / 2048 * Real.exp (4 * s)) = 0) ∧
      0 < close6LvKappa (close6LvShellBump h12) (r ^ 2 / 2048) T₂ := by
  have hr2 : 0 < r ^ 2 := by positivity
  set η₀ : ℝ := r ^ 2 / 2048 with hη₀
  have hη₀pos : 0 < η₀ := by positivity
  refine ⟨Real.log 64 / 4, ?_, ?_, ?_⟩
  · rw [show 4 * (Real.log 64 / 4) = Real.log 64 by ring, Real.exp_log (by norm_num)]
  · intro s hs
    apply close6LvShellBump_eq_zero_of_ge
    have h1 : Real.exp (4 * (Real.log 64 / 4)) ≤ Real.exp (4 * s) := Real.exp_le_exp.mpr (by linarith)
    rw [show 4 * (Real.log 64 / 4) = Real.log 64 by ring, Real.exp_log (by norm_num)] at h1
    rw [hη₀]; nlinarith
  · have hl : ∀ q : ℝ, 0 < q → Real.exp (4 * (Real.log q / 4)) = q := fun q hq => by
      rw [show 4 * (Real.log q / 4) = Real.log q by ring, Real.exp_log hq]
    refine close6Lv_kappa_pos (close6LvShellBump h12).continuous
      (fun s => (close6LvShellBump h12).nonneg) (a := Real.log 44 / 4) (b := Real.log 52 / 4)
      (by have := Real.log_nonneg (show (1 : ℝ) ≤ 44 by norm_num); linarith)
      (by have := Real.log_lt_log (by norm_num : (0 : ℝ) < 44) (by norm_num : (44 : ℝ) < 52); linarith)
      (by have := Real.log_le_log (by norm_num : (0 : ℝ) < 52) (by norm_num : (52 : ℝ) ≤ 64); linarith) ?_
    intro s hs
    apply close6LvShellBump_one_near
    have h1 : Real.exp (4 * (Real.log 44 / 4)) ≤ Real.exp (4 * s) := Real.exp_le_exp.mpr (by linarith [hs.1])
    have h2 : Real.exp (4 * s) ≤ Real.exp (4 * (Real.log 52 / 4)) := Real.exp_le_exp.mpr (by linarith [hs.2])
    rw [hl 44 (by norm_num)] at h1
    rw [hl 52 (by norm_num)] at h2
    rw [abs_le, hη₀]
    constructor <;> nlinarith

/-- A displacement vector in the descending block realizing a prescribed invariant. -/
lemma close6Lv_nudge_vector {K r : ℝ} (hK : 0 < K) {v : Euc 3} (hv : ‖v‖ < K * (r / 64)) :
    ∃ w : Euc 5, w 3 = 0 ∧ w 4 = 0 ∧ ‖w‖ < r / 64 ∧ K • close6LvDvec w = v := by
  set wD : Euc 3 := K⁻¹ • v with hwD
  have hwDn : ‖wD‖ < r / 64 := by
    rw [hwD, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hK, inv_mul_lt_iff₀ hK]
    exact hv
  refine ⟨mkEuc5 (wD 0) (wD 1) (wD 2) 0 0, rfl, rfl, ?_, ?_⟩
  · have h1 : ‖mkEuc5 (wD 0) (wD 1) (wD 2) 0 0‖ ^ 2 = ‖wD‖ ^ 2 := by
      rw [norm_sq_euc5, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
    rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1]; exact hwDn
  · have hD : close6LvDvec (mkEuc5 (wD 0) (wD 1) (wD 2) 0 0) = wD := by
      ext i; fin_cases i <;> rfl
    rw [hD, hwD, smul_smul, mul_inv_cancel₀ hK.ne', one_smul]

/-- Exit of the nudged circle through the transversal level `f x + r²/16`, inside the chart. -/
lemma close6Lv_curve_exit {r : ℝ} (hr : 0 < r) (h12 : r ^ 2 / 64 < r ^ 2 / 32)
    {w : Euc 5} (hw3 : w 3 = 0) (hw4 : w 4 = 0) (hwr : ‖w‖ < r / 64) {T₂ : ℝ}
    (hT₂e : Real.exp (4 * T₂) = 64) :
    ∃ TL : ℝ, T₂ ≤ TL ∧
      (∀ θ, morseQuad 3 5 (close6LvNudgeCurve (close6LvKappa (close6LvShellBump h12) (r ^ 2 / 2048))
        (r ^ 2 / 2048) θ w TL) = r ^ 2 / 16) ∧
      (∀ θ t, t < TL + Real.log 2 / 4 → ‖close6LvNudgeCurve (close6LvKappa (close6LvShellBump h12) (r ^ 2 / 2048))
        (r ^ 2 / 2048) θ w t‖ < r / 2) := by
  set η₀ : ℝ := r ^ 2 / 2048 with hη₀
  have hη₀pos : 0 < η₀ := by positivity
  set κ := close6LvKappa (close6LvShellBump h12) η₀ with hκ
  have hβc := (close6LvShellBump h12).continuous
  have hβz : ∀ s ≤ η₀, (close6LvShellBump h12) s = 0 := fun s hs =>
    close6LvShellBump_eq_zero_of_le h12 (by rw [hη₀] at hs; linarith)
  have hκm : ∀ t, 0 ≤ κ t ∧ κ t ≤ 1 / 2 := close6Lv_kappa_mem hβc hη₀pos
    (fun s => (close6LvShellBump h12).nonneg) (fun s => (close6LvShellBump h12).le_one) hβz
  have hκc : Continuous κ := continuous_iff_continuousAt.mpr fun t =>
    (close6Lv_kappa_hasDerivAt hβc η₀ t).continuousAt
  have hq : ∀ θ t, morseQuad 3 5 (close6LvNudgeCurve κ η₀ θ w t) =
      -(κ t ^ 2 * ‖w‖ ^ 2) + η₀ * Real.exp (4 * t) := fun θ t => by
    rw [close6Lv_morseQuad_three, close6Lv_nudgeCurve_D2 κ η₀ θ hw3 hw4, close6Lv_nudgeCurve_A2 κ hη₀pos.le]
  have hn : ∀ θ t, ‖close6LvNudgeCurve κ η₀ θ w t‖ ^ 2 = κ t ^ 2 * ‖w‖ ^ 2 + η₀ * Real.exp (4 * t) :=
    fun θ t => by
      rw [← close6Lv_nudgeCurve_D2 κ η₀ θ hw3 hw4, ← close6Lv_nudgeCurve_A2 κ hη₀pos.le θ w t,
        norm_sq_euc5]
      unfold close6LvD2 close6LvA2; ring
  set g : ℝ → ℝ := fun t => -(κ t ^ 2 * ‖w‖ ^ 2) + η₀ * Real.exp (4 * t) with hg
  have hgc : Continuous g :=
    ((hκc.pow 2).mul continuous_const).neg.add
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hw2 : ‖w‖ ^ 2 < r ^ 2 / 4096 := by
    have := norm_nonneg w; nlinarith
  have hgT : g T₂ ≤ r ^ 2 / 16 := by
    simp only [hg, hT₂e, hη₀]; nlinarith [sq_nonneg (κ T₂), sq_nonneg ‖w‖]
  have he4 : (5 : ℝ) ≤ Real.exp 4 := by
    have := Real.add_one_le_exp (4 : ℝ); linarith
  have hgT1 : r ^ 2 / 16 ≤ g (T₂ + 1) := by
    have hexp : Real.exp (4 * (T₂ + 1)) = 64 * Real.exp 4 := by
      rw [show 4 * (T₂ + 1) = 4 * T₂ + 4 by ring, Real.exp_add, hT₂e]
    have hk := hκm (T₂ + 1)
    have hk2 : κ (T₂ + 1) ^ 2 ≤ 1 / 4 := by nlinarith [hk.1, hk.2]
    simp only [hg, hexp, hη₀]
    nlinarith [sq_nonneg ‖w‖]
  obtain ⟨TL, hTL, hgTL⟩ := intermediate_value_Icc (by linarith : T₂ ≤ T₂ + 1) hgc.continuousOn
    ⟨hgT, hgT1⟩
  refine ⟨TL, hTL.1, fun θ => by rw [hq]; exact hgTL, fun θ t ht => ?_⟩
  have hk := hκm t
  have hkTL := hκm TL
  have hgTL' : η₀ * Real.exp (4 * TL) = r ^ 2 / 16 + κ TL ^ 2 * ‖w‖ ^ 2 := by
    have : g TL = r ^ 2 / 16 := hgTL
    simp only [hg] at this; linarith
  have hexp : Real.exp (4 * t) ≤ 2 * Real.exp (4 * TL) := by
    have h1 : Real.exp (4 * t) ≤ Real.exp (4 * TL + Real.log 2) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_add, Real.exp_log (by norm_num)] at h1
    linarith
  have hsq : ‖close6LvNudgeCurve κ η₀ θ w t‖ ^ 2 < (r / 2) ^ 2 := by
    rw [hn]
    have hk2 : κ t ^ 2 ≤ 1 / 4 := by nlinarith [hk.1, hk.2]
    have hkTL2 : κ TL ^ 2 ≤ 1 / 4 := by nlinarith [hkTL.1, hkTL.2]
    have h1 : η₀ * Real.exp (4 * t) ≤ 2 * (r ^ 2 / 16 + κ TL ^ 2 * ‖w‖ ^ 2) := by
      rw [← hgTL']; nlinarith
    nlinarith [sq_nonneg ‖w‖]
  have hr2 : 0 ≤ r / 2 := by linarith
  exact (sq_lt_sq₀ (norm_nonneg _) hr2).mp hsq

end Close6LvShellConstants

section Close6LvCurveIntegral

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Euc 5) M]
  [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]

omit [T2Space M] in
/-- At a critical point every field derivative vanishes. -/
lemma close6Lv_lieDeriv_crit {f : M → ℝ} (Y : SmoothVectorField 5 M) {p : M}
    (hp : IsCriticalPt 5 f p) : Y.lieDeriv f p = 0 := by
  unfold SmoothVectorField.lieDeriv
  rw [← mfderivReal_eq_zero_iff 5] at hp
  rw [hp]; rfl

omit [T2Space M] in
/-- The nudged circle, read through the chart, is an integral curve of the nudged field. -/
lemma close6Lv_curve_integral {X' : SmoothVectorField 5 M} {φ : OpenPartialHomeomorph M (Euc 5)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ M) {r : ℝ}
    (hcb : Metric.closedBall (0 : Euc 5) r ⊆ φ.target)
    {c₁ c₂ σ : ℝ} (h12 : c₁ < c₂) (hσ : 0 < σ) {w : Euc 5} (hw3 : w 3 = 0) (hw4 : w 4 = 0)
    (hwσ : ‖w‖ ≤ σ) {η : ℝ} (hη : 0 < η) (hηc : η ≤ c₁)
    (hX'chart : ∀ y ∈ Metric.closedBall (0 : Euc 5) r,
      chartVec φ X'.toFun y = morseGrad2 3 y + close6LvNudge h12 hσ w y)
    (θ : ℝ) {I : Set ℝ} (hI : IsOpen I)
    (hball : ∀ t ∈ I, close6LvNudgeCurve (close6LvKappa (close6LvShellBump h12) η) η θ w t ∈
      Metric.closedBall (0 : Euc 5) r) :
    X'.IsIntegralCurve
      (fun t => φ.symm (close6LvNudgeCurve (close6LvKappa (close6LvShellBump h12) η) η θ w t)) I := by
  set γ := close6LvNudgeCurve (close6LvKappa (close6LvShellBump h12) η) η θ w with hγ
  have hder : ∀ t, HasDerivAt γ (morseGrad2 3 (γ t) + close6LvNudge h12 hσ w (γ t)) t :=
    fun t => close6Lv_nudgeCurve_hasDerivAt h12 hσ hη hηc hw3 hw4 hwσ θ t
  have hcont : ∀ t ∈ I, ContinuousAt (fun τ => φ.symm (γ τ)) t := fun t ht => by
    have h1 : ContinuousAt φ.symm (γ t) :=
      φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds (hcb (hball t ht)))
    exact ContinuousAt.comp (f := γ) h1 (hder t).continuousAt
  refine ⟨fun t ht => (hcont t ht).continuousWithinAt, fun t ht e he hs => ?_⟩
  have hyt := hcb (hball t ht)
  have hsrc : φ.symm (γ t) ∈ φ.source := φ.map_target hyt
  have hd₁ : HasDerivAt (fun τ => φ (φ.symm (γ τ))) (chartVec φ X'.toFun (φ (φ.symm (γ t)))) t := by
    rw [φ.right_inv hyt, hX'chart _ (hball t ht)]
    have hev : (fun τ => φ (φ.symm (γ τ))) =ᶠ[𝓝 t] γ := by
      filter_upwards [hI.mem_nhds ht] with τ hτ
      exact φ.right_inv (hcb (hball τ hτ))
    exact (hder t).congr_of_eventuallyEq hev
  exact X'.hasDerivAt_chart_of_chart hφ he (hcont t ht) hsrc hs hd₁

end Close6LvCurveIntegral

section Close6LvOrbit

variable {M : Type*} [MetricSpace M] [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]

/-- **The trajectory from a non-bad point of the transversal level reaches `b`.** -/
theorem close6Lv_orbit_reaches
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ f)
    {Y : SmoothVectorField 5 M} (hYnn : ∀ p, 0 ≤ Y.lieDeriv f p)
    (Φ : ℝ → M → M) (hΦ0 : ∀ p, Φ 0 p = p) (hΦadd : ∀ s t p, Φ s (Φ t p) = Φ (s + t) p)
    (hΦcont : ∀ s, Continuous (Φ s)) (hΦcurve : ∀ p, Y.IsIntegralCurve (fun t => Φ t p) Set.univ)
    (hmono : ∀ p, Monotone (fun t => f (Φ t p)))
    {K : Set M} (hK : IsCompact K) (hKfin : {p | p ∈ K ∧ IsCriticalPt 5 f p}.Finite)
    (hKpos : ∀ p ∈ K, ¬ IsCriticalPt 5 f p → 0 < Y.lieDeriv f p)
    {c b : ℝ} {τ : M → ℝ} {G : Set M}
    (hGdef : ∀ p, p ∈ G ↔ ∃ t : ℝ, f (Φ t p) = c ∧ 0 < Y.lieDeriv f (Φ t p))
    (hτuniq : ∀ p ∈ G, ∀ t : ℝ, f (Φ t p) = c → t = τ p)
    {φ : OpenPartialHomeomorph M (Euc 5)} {ι : Type*} (oY : ι → Close6LvObstacle Y)
    {h : M} (hFh : f h = c) (hcb : c < b) (hpos : 0 < Y.lieDeriv f h)
    (hsrc : h ∈ φ.source) (hA : 0 < close6LvA2 (φ h))
    (htrap : ∀ s ≥ 0, f (Φ s h) ≤ b → Φ s h ∈ K)
    (hobst : ∀ z ∈ K, IsCriticalPt 5 f z → c ≤ f z → ∃ i, (oY i).z = z)
    (hnot : close6LvPi (φ h) ∉ ⋃ i, close6LvBadMap Φ τ φ (oY i) '' close6LvBadDom Φ τ G φ (oY i)) :
    ∃ s₁ : ℝ, 0 < s₁ ∧ f (Φ s₁ h) = b ∧
      ∀ s ∈ Set.Icc (0 : ℝ) s₁, Φ s h ∈ K ∧ ¬ IsCriticalPt 5 f (Φ s h) := by
  have horb : Continuous (fun t => f (Φ t h)) :=
    hf.continuous.comp (continuousOn_univ.mp (hΦcurve h).1)
  have hge : ∀ s ≥ 0, c ≤ f (Φ s h) := fun s hs => by
    have := hmono h hs; simp only [hΦ0] at this; rw [← hFh]; exact this
  have hnotcrit_h : ¬ IsCriticalPt 5 f h := fun hc => by
    rw [close6Lv_lieDeriv_crit Y hc] at hpos; exact lt_irrefl 0 hpos
  by_cases hreach : ∃ s ≥ 0, b ≤ f (Φ s h)
  · obtain ⟨s₀, hs₀, hb₀⟩ := hreach
    have h0 : f (Φ 0 h) ≤ b := by rw [hΦ0, hFh]; exact hcb.le
    obtain ⟨s₁, hs₁, hfs₁⟩ := intermediate_value_Icc hs₀ horb.continuousOn ⟨h0, hb₀⟩
    have hs₁pos : 0 < s₁ := by
      rcases hs₁.1.lt_or_eq with hlt | heq
      · exact hlt
      · exfalso; rw [← heq] at hfs₁; simp only [hΦ0, hFh] at hfs₁; linarith
    have hfs₁' : f (Φ s₁ h) = b := hfs₁
    refine ⟨s₁, hs₁pos, hfs₁', fun s hs => ?_⟩
    have hle : f (Φ s h) ≤ b := by rw [← hfs₁']; exact hmono h hs.2
    have hsK := htrap s hs.1 hle
    refine ⟨hsK, fun hcrit => ?_⟩
    obtain ⟨i, hi⟩ := hobst _ hsK hcrit (hge s hs.1)
    have hfix := (oY i).flow_fixed Φ hΦ0 hΦcurve (-s)
    rw [hi, hΦadd, neg_add_cancel, hΦ0] at hfix
    apply hnotcrit_h
    rw [hfix]; exact hcrit
  · push Not at hreach
    have hbd : ∀ t ≥ 0, f (Φ t h) ≤ b := fun t ht => (hreach t ht).le
    obtain ⟨z, hzK, hzcrit, hlim⟩ := w2_tendsto_critical_of_finite_compact_trap_5d Y f hf hYnn Φ
      hΦ0 hΦadd hΦcont hΦcurve h b hbd hK (fun t ht => htrap t ht (hbd t ht)) hKpos hKfin
    have hfz : c ≤ f z := by
      have hlim' : Tendsto (fun t => f (Φ t h)) atTop (𝓝 (f z)) :=
        (hf.continuous.tendsto z).comp hlim
      exact ge_of_tendsto hlim' (Filter.eventually_atTop.mpr ⟨0, fun t ht => hge t ht⟩)
    obtain ⟨i, hi⟩ := hobst z hzK hzcrit hfz
    rw [← hi] at hlim
    exact absurd (Set.mem_iUnion.mpr ⟨i, close6Lv_bad_mem Φ hΦ0 hΦadd hΦcurve hf hGdef hτuniq
      (oY i) hFh hpos hsrc hA hlim⟩) hnot

end Close6LvOrbit

section Close6LvSmall

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Euc 5) M]
  [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]

omit [T2Space M] in
/-- Above the shell the nudged field agrees with the original field. -/
lemma close6Lv_above_shell {f : M → ℝ} {X X' : SmoothVectorField 5 M} {x : M}
    {φ : OpenPartialHomeomorph M (Euc 5)} {r : ℝ}
    (hF : ∀ y ∈ Metric.closedBall (0 : Euc 5) r, f (φ.symm y) = f x + morseQuad 3 5 y)
    (hcb : Metric.closedBall (0 : Euc 5) r ⊆ φ.target)
    (h12 : r ^ 2 / 64 < r ^ 2 / 32) {σ : ℝ} (hσ : 0 < σ) {w : Euc 5}
    (hX'out : ∀ p ∉ φ.symm '' Metric.closedBall (0 : Euc 5) (3 * r / 4), X'.toFun p = X.toFun p)
    (hX'zero : ∀ p ∈ φ.source, close6LvNudge h12 hσ w (φ p) = 0 → X'.toFun p = X.toFun p) :
    ∀ p, f x + r ^ 2 / 32 ≤ f p → X'.toFun p = X.toFun p := by
  intro p hp
  by_cases hpK : p ∈ φ.symm '' Metric.closedBall (0 : Euc 5) (3 * r / 4)
  · obtain ⟨y, hy, rfl⟩ := hpK
    have hr0 : 0 ≤ r := by
      have := Metric.nonempty_closedBall.mp ⟨y, hy⟩; linarith
    have hyr : y ∈ Metric.closedBall (0 : Euc 5) r :=
      Metric.closedBall_subset_closedBall (by linarith) hy
    have hyt := hcb hyr
    apply hX'zero _ (φ.map_target hyt)
    rw [φ.right_inv hyt]
    apply close6Lv_nudge_eq_zero_of_A2_ge
    rw [hF y hyr, close6Lv_morseQuad_three] at hp
    have := close6LvD2_nonneg y
    linarith
  · exact hX'out p hpK

omit [T2Space M] in
/-- Near the survivor the nudged field is the linear model. -/
lemma close6Lv_inner_unmodified {X' : SmoothVectorField 5 M} {φ : OpenPartialHomeomorph M (Euc 5)}
    {r : ℝ} (hr : 0 < r) (h12 : r ^ 2 / 64 < r ^ 2 / 32) {σ : ℝ} (hσ : 0 < σ) {w : Euc 5}
    (hX'chart : ∀ y ∈ Metric.closedBall (0 : Euc 5) r,
      chartVec φ X'.toFun y = morseGrad2 3 y + close6LvNudge h12 hσ w y) :
    ∀ y ∈ Metric.closedBall (0 : Euc 5) (r / 8), chartVec φ X'.toFun y = morseGrad2 3 y := by
  intro y hy
  have hyr : y ∈ Metric.closedBall (0 : Euc 5) r :=
    Metric.closedBall_subset_closedBall (by linarith) hy
  rw [hX'chart y hyr, close6Lv_nudge_eq_zero_of_A2_le h12 hσ w, add_zero]
  have hn : ‖y‖ ^ 2 ≤ (r / 8) ^ 2 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    exact pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hsplit : ‖y‖ ^ 2 = close6LvD2 y + close6LvA2 y := by
    rw [norm_sq_euc5]; unfold close6LvD2 close6LvA2; ring
  have := close6LvD2_nonneg y
  have h8 : (r / 8) ^ 2 = r ^ 2 / 64 := by ring
  linarith

/-- Spread of the nudged field. -/
lemma close6Lv_spread_one {X X' : SmoothVectorField 5 M} (r_sm : M → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ R)
    {x : M} {φ : OpenPartialHomeomorph M (Euc 5)} {r : ℝ}
    (hφr : ∀ y ∈ Metric.closedBall (0 : Euc 5) r, |r_sm (φ.symm y) - r_sm x| ≤ 1)
    (hX'out : ∀ p ∉ φ.symm '' Metric.closedBall (0 : Euc 5) (3 * r / 4), X'.toFun p = X.toFun p)
    (hKcpt : IsCompact (φ.symm '' Metric.closedBall (0 : Euc 5) (3 * r / 4))) :
    ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X' γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ 2 + 2 * R := by
  refine w2_spread_of_no_crossing_supports r_sm (d := 2) (by norm_num) hR hspread
    (fun _ : Unit => φ.symm '' Metric.closedBall (0 : Euc 5) (3 * r / 4)) (fun _ => hKcpt)
    (locallyFinite_of_finite _) (fun i j hij => absurd (Subsingleton.elim i j) hij) ?_ ?_ ?_
  · rintro _ p q ⟨yp, hyp, rfl⟩ ⟨yq, hyq, rfl⟩
    have hr0 : 0 ≤ r := by
      have := Metric.nonempty_closedBall.mp ⟨yp, hyp⟩; linarith
    have h1 := hφr yp (Metric.closedBall_subset_closedBall (by linarith) hyp)
    have h2 := hφr yq (Metric.closedBall_subset_closedBall (by linarith) hyq)
    rw [abs_le] at h1 h2 ⊢; constructor <;> linarith
  · intro p hp; exact hX'out p (hp ())
  · intro i j hij; exact absurd (Subsingleton.elim i j) hij

end Close6LvSmall

section Close6LvClean

variable {M : Type*} [MetricSpace M] [ChartedSpace (Euc 5) M] [IsManifold (𝓘(ℝ, Euc 5)) ∞ M]

/-- The compact trap of the survivor. -/
def close6LvTrap (f r_sm : M → ℝ) (x : M) (b R : ℝ) : Set M :=
  {p | f x ≤ f p ∧ f p ≤ b ∧ r_sm p ≤ r_sm x + 1 + R}

/-- Flow-transfer: a `Φ`-trajectory segment on which `X' = X = Y` is followed by any complete flow
of a field agreeing with `X'` on an open set containing the segment. -/
lemma close6Lv_transfer_segment {X X' Y Y' : SmoothVectorField 5 M} {W W' V : Set M}
    (hWo : IsOpen W) (hVo : IsOpen V) (hW'o : IsOpen W')
    (hYX : ∀ p ∈ W, Y.toFun p = X.toFun p) (hX'X : ∀ p ∈ V, X'.toFun p = X.toFun p)
    (hY'X' : ∀ p ∈ W', Y'.toFun p = X'.toFun p)
    (Φ Φ' : ℝ → M → M) (hΦ0 : ∀ p, Φ 0 p = p)
    (hΦcurve : ∀ p, Y.IsIntegralCurve (fun t => Φ t p) Set.univ)
    (hΦ'0 : ∀ p, Φ' 0 p = p) (hΦ'curve : ∀ p, Y'.IsIntegralCurve (fun t => Φ' t p) Set.univ)
    (h : M) {s₁ : ℝ} (hs₁ : 0 ≤ s₁)
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) s₁, Φ s h ∈ W ∧ Φ s h ∈ V ∧ Φ s h ∈ W') :
    ∀ s ∈ Set.Icc (0 : ℝ) s₁, Φ' s h = Φ s h := by
  let J : Set ℝ := (fun s => Φ s h) ⁻¹' (W ∩ V)
  have hcont : Continuous (fun s => Φ s h) := continuousOn_univ.mp (hΦcurve h).1
  have hJo : IsOpen J := (hWo.inter hVo).preimage hcont
  have hβ : X'.IsIntegralCurve (fun s => Φ s h) J :=
    close6Lv_integralCurve_of_eq (hΦcurve h) (Set.subset_univ _) (fun s hs => by
      rw [hYX _ hs.1, hX'X _ hs.2])
  have hTI : Set.uIcc 0 s₁ ⊆ J := fun s hs => by
    rw [Set.uIcc_of_le hs₁] at hs
    exact ⟨(hseg s hs).1, (hseg s hs).2.1⟩
  have hβW : ∀ s ∈ Set.uIcc 0 s₁, Φ s h ∈ W' := fun s hs => by
    rw [Set.uIcc_of_le hs₁] at hs; exact (hseg s hs).2.2
  have := w2_flow_agrees_on_segment_5d hW'o hY'X' Φ' hΦ'0 hΦ'curve hJo hβ hTI hβW
  intro s hs
  have h' := this s (by rw [Set.uIcc_of_le hs₁]; exact hs)
  simp only [hΦ0] at h'
  exact h'

/-- **Clean nudge at one survivor.** -/
theorem close6Lv_exists_clean_nudge
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc 5)) 𝓘(ℝ, ℝ) ∞ f)
    (X : SmoothVectorField 5 M)
    (hXnn : ∀ p, 0 ≤ X.lieDeriv f p)
    (hXpos : ∀ p, 0 < X.lieDeriv f p ↔ ¬ IsCriticalPt 5 f p)
    (r_sm : M → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ R)
    {x : M} {φ : OpenPartialHomeomorph M (Euc 5)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc 5)) ∞ M) (hx0 : φ x = 0) (hxs : x ∈ φ.source)
    {r : ℝ} (hr : 0 < r) (hcb : Metric.closedBall (0 : Euc 5) r ⊆ φ.target)
    (hF : ∀ y ∈ Metric.closedBall (0 : Euc 5) r, f (φ.symm y) = f x + morseQuad 3 5 y)
    (hXm : ∀ y ∈ Metric.closedBall (0 : Euc 5) r, chartVec φ X.toFun y = morseGrad2 3 y)
    (hφr : ∀ y ∈ Metric.closedBall (0 : Euc 5) r, |r_sm (φ.symm y) - r_sm x| ≤ 1)
    {b : ℝ} (hb : f x + r ^ 2 / 8 < b)
    (hKT : IsCompact (close6LvTrap f r_sm x b R))
    (hcritfin : {p | p ∈ close6LvTrap f r_sm x b R ∧ IsCriticalPt 5 f p}.Finite)
    (hobst : ∀ z, z ∈ close6LvTrap f r_sm x b R → IsCriticalPt 5 f z → f x < f z →
      ∃ o : Close6LvObstacle X, o.z = z) :
    ∃ (X' : SmoothVectorField 5 M) (η₀ : ℝ),
      0 < η₀ ∧ 4 * η₀ < (r / 8) ^ 2 / 4 ∧
      (∀ y ∈ Metric.closedBall (0 : Euc 5) (r / 8), chartVec φ X'.toFun y = morseGrad2 3 y) ∧
      (∀ p ∉ φ.symm '' Metric.closedBall (0 : Euc 5) (3 * r / 4), X'.toFun p = X.toFun p) ∧
      (∀ p, f x + r ^ 2 / 32 ≤ f p → X'.toFun p = X.toFun p) ∧
      (∀ p, 0 ≤ X'.lieDeriv f p) ∧
      (∀ p, 0 < X'.lieDeriv f p ↔ ¬ IsCriticalPt 5 f p) ∧
      (∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X' γ a b →
        |r_sm (γ b) - r_sm (γ a)| ≤ 2 + 2 * R) ∧
      (∀ (Y' : SmoothVectorField 5 M) (W' : Set M) (Φ' : ℝ → M → M), IsOpen W' →
        (∀ p ∈ W', Y'.toFun p = X'.toFun p) →
        close6LvTrap f r_sm x b R ∪ φ.symm '' Metric.closedBall (0 : Euc 5) r ⊆ W' →
        (∀ p, Φ' 0 p = p) → (∀ s t p, Φ' s (Φ' t p) = Φ' (s + t) p) →
        (∀ p, Y'.IsIntegralCurve (fun t => Φ' t p) Set.univ) →
        ∀ θ : ℝ, ∃ T : ℝ, 0 < T ∧
          f (Φ' T (φ.symm (mkEuc5 0 0 0 (Real.sqrt η₀ * Real.cos θ) (Real.sqrt η₀ * Real.sin θ)))) = b ∧
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            Φ' t (φ.symm (mkEuc5 0 0 0 (Real.sqrt η₀ * Real.cos θ) (Real.sqrt η₀ * Real.sin θ))) ∈ W' ∧
            ¬ IsCriticalPt 5 f
              (Φ' t (φ.symm (mkEuc5 0 0 0 (Real.sqrt η₀ * Real.cos θ) (Real.sqrt η₀ * Real.sin θ))))) := by
  classical
  have hr2 : 0 < r ^ 2 := by positivity
  have h12 : r ^ 2 / 64 < r ^ 2 / 32 := by linarith
  have hσ : (0 : ℝ) < r / 8 := by linarith
  have hη₀ : (0 : ℝ) < r ^ 2 / 2048 := by positivity
  have hη₀c : r ^ 2 / 2048 ≤ r ^ 2 / 64 := by linarith
  have hsupp : r ^ 2 / 32 + (r / 8) ^ 2 / 2 < (r / 2) ^ 2 := by ring_nf; linarith
  set KT := close6LvTrap f r_sm x b R with hKTdef
  -- obstacles
  let ι := {z : M // z ∈ KT ∧ IsCriticalPt 5 f z ∧ f x < f z}
  have hιfin : Finite ι :=
    (hcritfin.subset fun z (hz : z ∈ KT ∧ IsCriticalPt 5 f z ∧ f x < f z) => ⟨hz.1, hz.2.1⟩).to_subtype
  have hobst' : ∀ i : ι, ∃ o : Close6LvObstacle X, o.z = i.1 := fun i =>
    hobst i.1 i.2.1 i.2.2.1 i.2.2.2
  choose oX hoX using hobst'
  let Kobs : Set M := ⋃ i : ι, (oX i).φz.symm '' Metric.closedBall (0 : Euc 5) (oX i).rz
  have hKobs : IsCompact Kobs := isCompact_iUnion fun i =>
    (isCompact_closedBall _ _).image_of_continuousOn ((oX i).φz.continuousOn_symm.mono (oX i).hcb)
  let Kch : Set M := φ.symm '' Metric.closedBall (0 : Euc 5) r
  have hKch : IsCompact Kch :=
    (isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono hcb)
  -- the cutoff flow of `X`
  obtain ⟨Y, W, Kcut, Φ, hWo, hKW, _, _, _, hYX, _, ⟨ηc, _, hηI, hYη⟩, hΦ0, hΦadd, hΦsm, hΦcurve⟩ :=
    exists_w2_compact_cutoff_flow_5d X ((hKT.union hKch).union hKobs) isOpen_univ (Set.subset_univ _)
  have hKTW : KT ⊆ W := fun p hp => hKW (Or.inl (Or.inl hp))
  have hKchW : Kch ⊆ W := fun p hp => hKW (Or.inl (Or.inr hp))
  have hKobsW : Kobs ⊆ W := fun p hp => hKW (Or.inr hp)
  let oY : ι → Close6LvObstacle Y := fun i =>
    { k := (oX i).k, hk := (oX i).hk, φz := (oX i).φz, hφz := (oX i).hφz, rz := (oX i).rz,
      hrz := (oX i).hrz, hcb := (oX i).hcb,
      hmodel := fun y hy => by
        have hW : (oX i).φz.symm y ∈ W := hKobsW (Set.mem_iUnion.mpr ⟨i, y, hy, rfl⟩)
        rw [← (oX i).hmodel y hy]
        unfold chartVec
        rw [hYX _ hW] }
  have hoY : ∀ i, (oY i).z = i.1 := fun i => hoX i
  have hYnn : ∀ p, 0 ≤ Y.lieDeriv f p := fun p => by
    unfold SmoothVectorField.lieDeriv
    rw [hYη p, map_smul, smul_eq_mul]
    exact mul_nonneg (hηI p).1 (hXnn p)
  have hYW : ∀ p ∈ W, Y.lieDeriv f p = X.lieDeriv f p := fun p hp => by
    unfold SmoothVectorField.lieDeriv; rw [hYX p hp]
  have hmono : ∀ p, Monotone (fun t => f (Φ t p)) := fun p =>
    monotone_of_deriv_nonneg
      (fun t => ((hΦcurve p).hasDerivAt_comp isOpen_univ hf (Set.mem_univ t)).differentiableAt)
      (fun t => by
        rw [((hΦcurve p).hasDerivAt_comp isOpen_univ hf (Set.mem_univ t)).deriv]; exact hYnn _)
  have hΦcont : ∀ s, Continuous (Φ s) := fun s =>
    hΦsm.continuous.comp (continuous_const.prodMk continuous_id)
  have hΦspread : ∀ p s, 0 ≤ s → |r_sm (Φ s p) - r_sm (Φ 0 p)| ≤ R := fun p s hs =>
    w2_nonnegative_smul_flow_spread_5d ηc (fun z => (hηI z).1) hYη r_sm R hR hspread Φ hΦ0 hΦadd
      hΦcurve p 0 s hs
  -- hitting time of the transversal level
  obtain ⟨_, τ, hτsm, _, hτuniq, _⟩ :=
    w2_swarm_regular_hit_time_smooth_5d Y Φ hΦ0 hΦadd hΦsm hΦcurve f hf hmono (f x + r ^ 2 / 16)
  set G : Set M := {p : M | ∃ t : ℝ, f (Φ t p) = f x + r ^ 2 / 16 ∧ 0 < Y.lieDeriv f (Φ t p)}
    with hGdef
  -- the null bad set and the displacement
  have : Countable ι := Finite.to_countable
  set N : Set (Euc 3) := ⋃ i, close6LvBadMap Φ τ φ (oY i) '' close6LvBadDom Φ τ G φ (oY i) with hN
  have hNnull : volume N = 0 := close6Lv_bad_null Φ hΦsm hτsm hφ oY
  obtain ⟨T₂, hT₂e, hT₂z, hκpos⟩ := close6Lv_shell_const hr h12
  set κ := close6LvKappa (⇑(close6LvShellBump h12)) (r ^ 2 / 2048) with hκdef
  set Kv : ℝ := Real.sqrt (r ^ 2 / 2048) * Real.exp (2 * T₂) * κ T₂ with hKv
  have hKvpos : 0 < Kv := by
    have : 0 < Real.sqrt (r ^ 2 / 2048) := Real.sqrt_pos.mpr hη₀
    rw [hKv]; positivity
  obtain ⟨v, hvball, hvN⟩ : ∃ v : Euc 3, v ∈ Metric.ball (0 : Euc 3) (Kv * (r / 64)) ∧ v ∉ N := by
    have hball : volume (Metric.ball (0 : Euc 3) (Kv * (r / 64))) ≠ 0 :=
      Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.mpr (by positivity))
    by_contra hcon
    push Not at hcon
    exact hball (measure_mono_null (fun z hz => hcon z hz) hNnull)
  obtain ⟨w, hw3, hw4, hwr, hKw⟩ := close6Lv_nudge_vector hKvpos
    (by rw [Metric.mem_ball, dist_zero_right] at hvball; exact hvball)
  have hwσ : ‖w‖ ≤ r / 8 := by linarith [norm_nonneg w]
  have hw2 : ‖w‖ ^ 2 < 4 * (r ^ 2 / 64) := by
    have := norm_nonneg w; nlinarith
  -- the nudged field
  obtain ⟨X', hX'chart, hX'out, hKcpt, hX'zero, hX'nn, hX'pos⟩ :=
    close6Lv_exists_nudged_field hf X hXnn hXpos hφ hx0 hxs hr hcb hF hXm h12 hσ hsupp hw3 hw4 hw2
  have habove : ∀ p, f x + r ^ 2 / 32 ≤ f p → X'.toFun p = X.toFun p :=
    close6Lv_above_shell hF hcb h12 hσ hX'out hX'zero
  refine ⟨X', r ^ 2 / 2048, hη₀, by nlinarith, ?_, hX'out, habove, hX'nn, hX'pos, ?_, ?_⟩
  · exact close6Lv_inner_unmodified hr h12 hσ hX'chart
  · exact close6Lv_spread_one r_sm hR hspread hφr hX'out hKcpt
  · -- cleanliness
    intro Y' W' Φ' hW'o hY'X' hsubW' hΦ'0 hΦ'add hΦ'curve θ
    have hKTW' : KT ⊆ W' := fun p hp => hsubW' (Or.inl hp)
    have hKchW' : Kch ⊆ W' := fun p hp => hsubW' (Or.inr hp)
    obtain ⟨TL, hTL, hqTL, hball⟩ := close6Lv_curve_exit hr h12 hw3 hw4 hwr hT₂e
    have hT₂pos : 0 < T₂ := by
      by_contra hn
      push Not at hn
      have : Real.exp (4 * T₂) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      rw [hT₂e] at this; norm_num at this
    have hTLpos : 0 < TL := by linarith
    set γ := close6LvNudgeCurve κ (r ^ 2 / 2048) θ w with hγ
    have hlog2 : 0 < Real.log 2 / 4 := by
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith
    have hγcb : ∀ t, t < TL + Real.log 2 / 4 → γ t ∈ Metric.closedBall (0 : Euc 5) r := fun t ht =>
      Metric.closedBall_subset_closedBall (show r / 2 ≤ r by linarith)
        (Metric.ball_subset_closedBall (by rw [Metric.mem_ball, dist_zero_right]; exact hball θ t ht))
    have hγb : ∀ t, t < TL + Real.log 2 / 4 → γ t ∈ Metric.ball (0 : Euc 5) r := fun t ht => by
      rw [Metric.mem_ball, dist_zero_right]; have := hball θ t ht; linarith
    have hγne : ∀ t, γ t ≠ 0 := fun t h0 => by
      have hA := close6Lv_nudgeCurve_A2 κ hη₀.le θ w t
      rw [← hγ, h0] at hA
      have : (0 : ℝ) < r ^ 2 / 2048 * Real.exp (4 * t) := by positivity
      simp [close6LvA2] at hA; linarith
    have hint : X'.IsIntegralCurve (fun t => φ.symm (γ t)) (Set.Iio (TL + Real.log 2 / 4)) :=
      close6Lv_curve_integral hφ hcb h12 hσ hw3 hw4 hwσ hη₀ hη₀c hX'chart θ isOpen_Iio hγcb
    have hk0 : κ 0 = 0 := close6Lv_kappa_eq_zero_of_nonpos hη₀
      (fun s hs => close6LvShellBump_eq_zero_of_le h12 (by linarith)) le_rfl
    have hγ0 : γ 0 = mkEuc5 0 0 0 (Real.sqrt (r ^ 2 / 2048) * Real.cos θ)
        (Real.sqrt (r ^ 2 / 2048) * Real.sin θ) := by
      simp [hγ, close6LvNudgeCurve, hk0]
    have hagree1 : ∀ t ∈ Set.Icc (0 : ℝ) TL,
        Φ' t (φ.symm (mkEuc5 0 0 0 (Real.sqrt (r ^ 2 / 2048) * Real.cos θ)
          (Real.sqrt (r ^ 2 / 2048) * Real.sin θ))) = φ.symm (γ t) := by
      have key := w2_flow_agrees_on_segment_5d hW'o hY'X' Φ' hΦ'0 hΦ'curve isOpen_Iio hint (T := TL)
        (fun t ht => by
          rw [Set.uIcc_of_le hTLpos.le] at ht
          change t < TL + Real.log 2 / 4; linarith [ht.2])
        (fun t ht => by
          rw [Set.uIcc_of_le hTLpos.le] at ht
          exact hKchW' ⟨γ t, hγcb t (by linarith [ht.2]), rfl⟩)
      intro t ht
      have h1 := key t (by rw [Set.uIcc_of_le hTLpos.le]; exact ht)
      simp only [hγ0] at h1
      exact h1
    -- the point on the transversal level
    have hTLb : TL < TL + Real.log 2 / 4 := by linarith
    have hyt : γ TL ∈ φ.target := hcb (hγcb TL hTLb)
    set h := φ.symm (γ TL) with hhdef
    have hsrc : h ∈ φ.source := φ.map_target hyt
    have hφh : φ h = γ TL := φ.right_inv hyt
    have hfh : f h = f x + r ^ 2 / 16 := by rw [hhdef, hF _ (hγcb TL hTLb), hqTL θ]
    have hA : 0 < close6LvA2 (φ h) := by
      rw [hφh, close6Lv_nudgeCurve_A2 _ hη₀.le]; positivity
    have hπ : close6LvPi (φ h) = v := by
      rw [hφh, hγ, close6Lv_nudgeCurve_Pi h12 hη₀ hT₂z hTL θ]; exact hKw
    have hposX : 0 < X.lieDeriv f h := close6Lv_chart_pos hf X hφ hcb hF hXm (hγb TL hTLb) (hγne TL)
    have hhW : h ∈ W := hKchW ⟨_, hγcb TL hTLb, rfl⟩
    have hposY : 0 < Y.lieDeriv f h := by rw [hYW h hhW]; exact hposX
    have hrh : r_sm h ≤ r_sm x + 1 := by
      have := hφr _ (hγcb TL hTLb); rw [abs_le] at this; linarith [this.2]
    have hfxh : f x ≤ f h := by rw [hfh]; linarith
    have htrap : ∀ s ≥ 0, f (Φ s h) ≤ b → Φ s h ∈ KT := fun s hs hsb => by
      have hm := hmono h hs
      simp only [hΦ0] at hm
      have hsp := hΦspread h s hs
      rw [hΦ0, abs_le] at hsp
      exact ⟨le_trans hfxh hm, hsb, by linarith [hsp.2]⟩
    obtain ⟨s₁, hs₁, hfb, hseg⟩ := close6Lv_orbit_reaches hf hYnn Φ hΦ0 hΦadd hΦcont hΦcurve hmono
      hKT hcritfin (fun p hp hnc => by rw [hYW p (hKTW hp)]; exact (hXpos p).mpr hnc)
      (G := G) (τ := τ) (fun p => Iff.rfl) hτuniq (φ := φ) oY hfh (by linarith) hposY hsrc hA
      htrap (fun z hz hc hcz => ⟨⟨z, hz, hc, by linarith⟩, hoY _⟩) (by rw [hπ]; exact hvN)
    have hagree2 := close6Lv_transfer_segment hWo
      (isOpen_lt continuous_const hf.continuous : IsOpen {p : M | f x + r ^ 2 / 32 < f p})
      hW'o hYX (fun p hp => habove p hp.le) hY'X' Φ Φ' hΦ0 hΦcurve hΦ'0 hΦ'curve h hs₁.le
      (fun s hs => by
        refine ⟨hKTW (hseg s hs).1, ?_, hKTW' (hseg s hs).1⟩
        have hm := hmono h hs.1
        simp only [hΦ0] at hm
        change f x + r ^ 2 / 32 < f (Φ s h)
        linarith)
    refine ⟨TL + s₁, by linarith, ?_, ?_⟩
    · have key : Φ' (s₁ + TL) (φ.symm (mkEuc5 0 0 0 (Real.sqrt (r ^ 2 / 2048) * Real.cos θ)
          (Real.sqrt (r ^ 2 / 2048) * Real.sin θ))) = Φ s₁ h := by
        rw [← hΦ'add, hagree1 TL ⟨hTLpos.le, le_rfl⟩, hagree2 s₁ ⟨hs₁.le, le_rfl⟩]
      rw [add_comm, key]; exact hfb
    · intro t ht
      by_cases htl : t ≤ TL
      · rw [hagree1 t ⟨ht.1, htl⟩]
        refine ⟨hKchW' ⟨_, hγcb t (by linarith), rfl⟩, ?_⟩
        exact (hXpos _).mp (close6Lv_chart_pos hf X hφ hcb hF hXm (hγb t (by linarith)) (hγne t))
      · push Not at htl
        have key : Φ' ((t - TL) + TL) (φ.symm (mkEuc5 0 0 0 (Real.sqrt (r ^ 2 / 2048) * Real.cos θ)
            (Real.sqrt (r ^ 2 / 2048) * Real.sin θ))) = Φ (t - TL) h := by
          rw [← hΦ'add, hagree1 TL ⟨hTLpos.le, le_rfl⟩,
            hagree2 (t - TL) ⟨by linarith, by linarith [ht.2]⟩]
        rw [sub_add_cancel] at key
        rw [key]
        have := hseg (t - TL) ⟨by linarith, by linarith [ht.2]⟩
        exact ⟨hKTW' this.1, this.2⟩

end Close6LvClean

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.close6Lv_orbit_reaches
#print axioms Poincare4DModern.Outer.close6Lv_exists_clean_nudge
