import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalFlow5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact incoming branches at an index-one critical point. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Euc 5

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc5 M]
  [IsManifold (𝓘(ℝ, Euc5)) ∞ M]

/-- In an exact Morse chart, a vector on the stable coordinate subspace
flows by literal exponential contraction, for all positive time. -/
theorem w2_exact_morse_stable_ray_flow_5d
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {φ : OpenPartialHomeomorph M Euc5} (hφma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {R : ℝ} (_hR : 0 < R) (hcb : Metric.closedBall (0 : Euc5) R ⊆ φ.target)
    (k : ℕ)
    (hmodel : ∀ y ∈ Metric.closedBall (0 : Euc5) R, chartVec φ X.toFun y = morseGrad2 k y)
    (z : Euc5) (hz : z ∈ Metric.ball (0 : Euc5) R)
    (hstable : ∀ i : Fin 5, k ≤ i.1 → z i = 0) :
    ∀ t : ℝ, 0 ≤ t → Φ t (φ.symm z) = φ.symm (Real.exp (-2 * t) • z) := by
  let y : ℝ → Euc5 := fun t => Real.exp (-2 * t) • z
  let I : Set ℝ := y ⁻¹' Metric.ball (0 : Euc5) R
  let γ : ℝ → M := φ.symm ∘ y
  have hycont : Continuous y :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const
  have hI : IsOpen I := isOpen_ball.preimage hycont
  have hynorm (t : ℝ) (ht : 0 ≤ t) : ‖y t‖ ≤ ‖z‖ := by
    change ‖Real.exp (-2 * t) • z‖ ≤ ‖z‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
  have hmem (t : ℝ) (ht : 0 ≤ t) : t ∈ I :=
    mem_ball_zero_iff.mpr ((hynorm t ht).trans_lt (mem_ball_zero_iff.mp hz))
  have htgt : ∀ t ∈ I, y t ∈ φ.target :=
    fun t ht => hcb (Metric.ball_subset_closedBall ht)
  have hsrc : ∀ t ∈ I, γ t ∈ φ.source :=
    fun t ht => φ.map_target (htgt t ht)
  have hγcont : ContinuousOn γ I := φ.continuousOn_symm.comp hycont.continuousOn htgt
  have hφy : ∀ t ∈ I, φ (γ t) = y t := fun t ht => φ.right_inv (htgt t ht)
  have hdy (t : ℝ) : HasDerivAt y ((-2 : ℝ) • y t) t := by
    have he : HasDerivAt (fun u : ℝ => Real.exp (-2 * u)) (-2 * Real.exp (-2 * t)) t := by
      have hdlin : HasDerivAt (fun u : ℝ => (-2 : ℝ) * u) (-2) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (-2 * t)).comp t hdlin
    simpa only [y, ← mul_smul] using he.smul_const z
  have hmorse (t : ℝ) : morseGrad2 k (y t) = (-2 : ℝ) • y t := by
    ext i
    by_cases hi : i.1 < k
    · simp [morseGrad2, morseGradVec, hi, PiLp.smul_apply, smul_eq_mul] <;> ring
    · simp [morseGrad2, morseGradVec, hi, PiLp.smul_apply, smul_eq_mul,
        y, hstable i (le_of_not_gt hi)]
  have hcurve : X.IsIntegralCurve γ I := by
    refine ⟨hγcont, fun t ht e he hes => ?_⟩
    have hφder : HasDerivAt (fun u => φ (γ u)) (chartVec φ X.toFun (φ (γ t))) t := by
      rw [hφy t ht, hmodel _ (Metric.ball_subset_closedBall ht), hmorse]
      exact (hdy t).congr_of_eventuallyEq (by
        filter_upwards [hI.mem_nhds ht] with u hu
        exact hφy u hu)
    exact X.hasDerivAt_chart_of_chart hφma he
      (hγcont.continuousAt (hI.mem_nhds ht)) (hsrc t ht) hes hφder
  intro t ht
  have hti : Set.uIcc 0 t ⊆ I := by
    rw [Set.uIcc_of_le ht]
    exact fun u hu => hmem u hu.1
  have hres := w2_flow_agrees_on_segment_5d
    (X := X) (Y := X) (W := Set.univ) isOpen_univ (fun _ _ => rfl)
    Φ hΦ0 hΦcurve hI hcurve hti (fun _ _ => Set.mem_univ _) t Set.right_mem_uIcc
  simpa [γ, y] using hres

/-- A nonstationary orbit converging to an exact index-one Morse critical point
must meet one of its two fixed stable-axis representatives, irrespective of how
the rest of the manifold trajectory is constructed. -/
theorem w2_indexOne_limit_meets_incoming_branch_5d
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {p x : M} (hne : x ≠ p) (hlim : Tendsto (fun t : ℝ => Φ t x) atTop (𝓝 p))
    {φ : OpenPartialHomeomorph M Euc5} (hφma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {R : ℝ} (hR : 0 < R) (hcb : Metric.closedBall (0 : Euc5) R ⊆ φ.target)
    (hp : φ.symm 0 = p)
    (hmodel : ∀ y ∈ Metric.closedBall (0 : Euc5) R, chartVec φ X.toFun y = morseGrad2 1 y)
    (s : ℝ) (hs : 0 < s) (hsR : s < R) :
    ∃ t : ℝ, Φ t x = φ.symm (EuclideanSpace.single (0 : Fin 5) s) ∨
      Φ t x = φ.symm (EuclideanSpace.single (0 : Fin 5) (-s)) := by
  obtain ⟨T, hT0, hT⟩ :=
    w2_convergent_flow_enters_stable_axis_5d X Φ hΦcurve hlim hφma hR hcb hp 1 hmodel
  let V := φ.source ∩ φ ⁻¹' Metric.ball (0 : Euc5) s
  have hV : IsOpen V := φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball
  have hpTgt : (0 : Euc5) ∈ φ.target := hcb (Metric.mem_closedBall_self hR.le)
  have hpSrc : p ∈ φ.source := hp ▸ φ.map_target hpTgt
  have hp0 : φ p = 0 := by rw [← hp, φ.right_inv hpTgt]
  have hpV : p ∈ V := ⟨hpSrc, by change φ p ∈ Metric.ball (0 : Euc5) s; rw [hp0]; exact Metric.mem_ball_self hs⟩
  have hnear : ∀ᶠ t : ℝ in atTop, Φ t x ∈ V := hlim (hV.mem_nhds hpV)
  obtain ⟨t, htn, htt⟩ := (hnear.and (eventually_ge_atTop T)).exists
  let y : Euc5 := φ (Φ t x)
  have hy0 (i : Fin 5) (hi : 1 ≤ i.1) : y i = 0 := (hT t htt).2.2 i hi
  have hylt : ‖y‖ < s := mem_ball_zero_iff.mp htn.2
  have hφs : φ.symm y = Φ t x := φ.left_inv htn.1
  have hstationary (u : ℝ) (hu : 0 ≤ u) : Φ u p = p := by
    have he := w2_exact_morse_stable_ray_flow_5d X Φ hΦ0 hΦcurve hφma hR hcb 1 hmodel
      (0 : Euc5) (Metric.mem_ball_self hR) (fun _ _ => by simp) u hu
    simpa [hp] using he
  have hyne : y (0 : Fin 5) ≠ 0 := by
    intro he
    have hy : y = 0 := by
      ext i
      by_cases hi : i = 0
      · simpa [hi] using he
      · have hi' : 1 ≤ i.1 := by omega
        simpa using hy0 i hi'
    have hhit : Φ t x = p := by rw [← hφs, hy, hp]
    have hxt := hstationary t (hT0.trans htt)
    have hback : x = Φ (-t) (Φ t x) := by rw [hΦadd, neg_add_cancel, hΦ0]
    rw [hhit, ← hxt, hΦadd, neg_add_cancel, hΦ0] at hback
    exact hne hback
  let b : ℝ := if 0 < y (0 : Fin 5) then s else -s
  let z : Euc5 := EuclideanSpace.single (0 : Fin 5) b
  have habsb : |b| = s := by
    by_cases he : 0 < y (0 : Fin 5)
    · simp [b, he, abs_of_pos hs]
    · simp [b, he, abs_of_pos hs]
  have hzn : ‖z‖ = s := by rw [show ‖z‖ = |b| by simp [z, PiLp.norm_single, Real.norm_eq_abs], habsb]
  have hz : z ∈ Metric.ball (0 : Euc5) R := mem_ball_zero_iff.mpr (by rw [hzn]; exact hsR)
  have hzstable (i : Fin 5) (hi : 1 ≤ i.1) : z i = 0 := by
    have hne' : i ≠ 0 := by omega
    simp [z, PiLp.single_apply, hne']
  have hacoord : 0 < |y (0 : Fin 5)| := abs_pos.mpr hyne
  have halt : |y (0 : Fin 5)| < s := (PiLp.norm_apply_le y (0 : Fin 5)).trans_lt hylt
  let τ : ℝ := -(Real.log (|y (0 : Fin 5)| / s)) / 2
  have hdivp : 0 < |y (0 : Fin 5)| / s := div_pos hacoord hs
  have hdivlt : |y (0 : Fin 5)| / s < 1 := (div_lt_iff₀ hs).2 (by linarith)
  have hτ : 0 ≤ τ := by
    dsimp [τ]
    linarith [Real.log_neg hdivp hdivlt]
  have hexp : Real.exp (-2 * τ) = |y (0 : Fin 5)| / s := by
    rw [show -2 * τ = Real.log (|y (0 : Fin 5)| / s) by dsimp [τ]; ring, Real.exp_log hdivp]
  have hyz : Real.exp (-2 * τ) • z = y := by
    ext i
    by_cases hi : i = 0
    · subst i
      simp only [PiLp.smul_apply, smul_eq_mul, z, PiLp.single_apply, if_pos rfl, hexp]
      by_cases he : 0 < y (0 : Fin 5)
      · simp [b, he, abs_of_pos he, hs.ne']
      · have hneg : y (0 : Fin 5) < 0 := lt_of_le_of_ne (le_of_not_gt he) hyne
        simp only [b, if_neg he, abs_of_neg hneg, if_true]
        field_simp [hs.ne']
        <;> ring
    · have hi' : 1 ≤ i.1 := by omega
      simp [PiLp.smul_apply, hzstable i hi', hy0 i hi']
  have hray := w2_exact_morse_stable_ray_flow_5d X Φ hΦ0 hΦcurve hφma hR hcb 1 hmodel z hz hzstable τ hτ
  rw [hyz, hφs] at hray
  have hrep : Φ (t - τ) x = φ.symm z := by
    have he := congrArg (Φ (-τ)) hray
    rw [hΦadd, neg_add_cancel, hΦ0, hΦadd] at he
    rw [show t - τ = -τ + t by ring]
    exact he.symm
  refine ⟨t - τ, ?_⟩
  rcases lt_or_ge 0 (y (0 : Fin 5)) with he | he
  · left
    simpa [z, b, he] using hrep
  · right
    simpa [z, b, not_lt.mpr he] using hrep

#print axioms w2_exact_morse_stable_ray_flow_5d
#print axioms w2_indexOne_limit_meets_incoming_branch_5d

end Poincare4DModern.Outer
