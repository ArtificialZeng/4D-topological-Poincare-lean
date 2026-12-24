import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2TradeBirthPairTransits5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact incoming and outgoing Morse spheres for generic local cancellation. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Euc 5

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc5 M]
  [IsManifold (𝓘(ℝ, Euc5)) ∞ M]

/-- In an exact Morse chart, a vector on the unstable coordinate subspace
flows by literal exponential contraction, for all negative time. -/
theorem w2_exact_morse_unstable_ray_flow_5d
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {φ : OpenPartialHomeomorph M Euc5} (hφma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {R : ℝ} (_hR : 0 < R) (hcb : Metric.closedBall (0 : Euc5) R ⊆ φ.target)
    (k : ℕ)
    (hmodel : ∀ y ∈ Metric.closedBall (0 : Euc5) R, chartVec φ X.toFun y = morseGrad2 k y)
    (z : Euc5) (hz : z ∈ Metric.ball (0 : Euc5) R)
    (hunstable : ∀ i : Fin 5, i.1 < k → z i = 0) :
    ∀ t : ℝ, t ≤ 0 → Φ t (φ.symm z) = φ.symm (Real.exp (2 * t) • z) := by
  let y : ℝ → Euc5 := fun t => Real.exp (2 * t) • z
  let I : Set ℝ := y ⁻¹' Metric.ball (0 : Euc5) R
  let γ : ℝ → M := φ.symm ∘ y
  have hycont : Continuous y := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const
  have hI : IsOpen I := isOpen_ball.preimage hycont
  have hynorm (t : ℝ) (ht : t ≤ 0) : ‖y t‖ ≤ ‖z‖ := by
    change ‖Real.exp (2 * t) • z‖ ≤ ‖z‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
  have hmem (t : ℝ) (ht : t ≤ 0) : t ∈ I := mem_ball_zero_iff.mpr ((hynorm t ht).trans_lt (mem_ball_zero_iff.mp hz))
  have htgt : ∀ t ∈ I, y t ∈ φ.target := fun t ht => hcb (Metric.ball_subset_closedBall ht)
  have hsrc : ∀ t ∈ I, γ t ∈ φ.source := fun t ht => φ.map_target (htgt t ht)
  have hγcont : ContinuousOn γ I := φ.continuousOn_symm.comp hycont.continuousOn htgt
  have hφy : ∀ t ∈ I, φ (γ t) = y t := fun t ht => φ.right_inv (htgt t ht)
  have hdy (t : ℝ) : HasDerivAt y ((2 : ℝ) • y t) t := by
    have he : HasDerivAt (fun u : ℝ => Real.exp (2 * u)) (2 * Real.exp (2 * t)) t := by
      have hdlin : HasDerivAt (fun u : ℝ => (2 : ℝ) * u) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (2 * t)).comp t hdlin
    simpa only [y, ← mul_smul] using he.smul_const z
  have hmorse (t : ℝ) : morseGrad2 k (y t) = (2 : ℝ) • y t := by
    ext i
    by_cases hi : i.1 < k
    · simp [morseGrad2, morseGradVec, hi, PiLp.smul_apply, smul_eq_mul,
        y, hunstable i hi]
    · simp [morseGrad2, morseGradVec, hi, PiLp.smul_apply, smul_eq_mul] <;> ring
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
    rw [Set.uIcc_of_ge ht]
    exact fun u hu => hmem u hu.2
  have hres := w2_flow_agrees_on_segment_5d
    (X := X) (Y := X) (W := Set.univ) isOpen_univ (fun _ _ => rfl)
    Φ hΦ0 hΦcurve hI hcurve hti (fun _ _ => Set.mem_univ _) t Set.right_mem_uIcc
  simpa [γ, y] using hres

/-- Exact incoming Morse rays converge to their center. -/
theorem w2_exact_morse_stable_ray_limit_5d
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {φ : OpenPartialHomeomorph M Euc5}
    (hφma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {R : ℝ} (hR : 0 < R) (hcb : Metric.closedBall (0:Euc5) R ⊆ φ.target)
    (k : ℕ)
    (hmodel : ∀ y ∈ Metric.closedBall (0:Euc5) R, chartVec φ X.toFun y = morseGrad2 k y)
    (z : Euc5) (hz : z ∈ Metric.ball (0:Euc5) R)
    (hstable : ∀ i : Fin 5, k ≤ i.1 → z i = 0) :
    Tendsto (fun t => Φ t (φ.symm z)) atTop (𝓝 (φ.symm 0)) := by
  have hexp : Tendsto (fun t : ℝ => Real.exp (-2*t)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num : (-2:ℝ) < 0) tendsto_id)
  have hv : Tendsto (fun t : ℝ => Real.exp (-2*t) • z) atTop (𝓝 (0:Euc5)) := by
    simpa using hexp.smul (tendsto_const_nhds (x:= z))
  have hcont := φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds
    (hcb (Metric.mem_closedBall_self hR.le)))
  apply (hcont.tendsto.comp hv).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  exact (w2_exact_morse_stable_ray_flow_5d X Φ hΦ0 hΦcurve hφma hR hcb k hmodel z hz hstable t ht).symm

/-- Exact outgoing Morse rays converge backward to their center. -/
theorem w2_exact_morse_unstable_ray_limit_5d
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {φ : OpenPartialHomeomorph M Euc5}
    (hφma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {R : ℝ} (hR : 0 < R) (hcb : Metric.closedBall (0:Euc5) R ⊆ φ.target)
    (k : ℕ)
    (hmodel : ∀ y ∈ Metric.closedBall (0:Euc5) R, chartVec φ X.toFun y = morseGrad2 k y)
    (z : Euc5) (hz : z ∈ Metric.ball (0:Euc5) R)
    (hunstable : ∀ i : Fin 5, i.1 < k → z i = 0) :
    Tendsto (fun t => Φ (-t) (φ.symm z)) atTop (𝓝 (φ.symm 0)) := by
  have hexp : Tendsto (fun t : ℝ => Real.exp (-2*t)) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num : (-2:ℝ) < 0) tendsto_id)
  have hv : Tendsto (fun t : ℝ => Real.exp (-2*t) • z) atTop (𝓝 (0:Euc5)) := by
    simpa using hexp.smul (tendsto_const_nhds (x:= z))
  have hcont := φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds
    (hcb (Metric.mem_closedBall_self hR.le)))
  apply (hcont.tendsto.comp hv).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [w2_exact_morse_unstable_ray_flow_5d X Φ hΦ0 hΦcurve hφma hR hcb k hmodel z hz hunstable (-t) (by linarith)]
  simp [Function.comp_apply, mul_neg, neg_mul]

/-- The height on an outgoing Morse sphere is the exact positive norm
square. -/
theorem w2_morseQuad_eq_norm_sq_on_unstable (k : ℕ) (y : Euc5)
    (hy : ∀ i : Fin 5, i.1 < k → y i = 0) :
    morseQuad k 5 y = ‖y‖^2 := by
  rw [morseQuad_eq_sum_ite, EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.1 < k
  · simp [hi, hy i hi]
  · simp [hi, Real.norm_eq_abs, sq_abs]

/-- The height on an incoming Morse sphere is the exact negative norm
square. -/
theorem w2_morseQuad_eq_neg_norm_sq_on_stable (k : ℕ) (y : Euc5)
    (hy : ∀ i : Fin 5, k ≤ i.1 → y i = 0) :
    morseQuad k 5 y = -(‖y‖^2) := by
  rw [morseQuad_eq_sum_ite, EuclideanSpace.norm_sq_eq, ←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.1 < k
  · simp [hi, Real.norm_eq_abs, sq_abs]
  · simp [hi, hy i (le_of_not_gt hi)]

set_option maxHeartbeats 1200000 in

/-- All four sphere transit hypotheses for the general rotated Milnor
cancellation follow from uniqueness of the actual connecting orbit and
compact trapping. This applies in particular to index 1/2, not only to
the extremal cancellation. -/
theorem w2_raw_adjacent_pair_sphere_transits_5d
    (X : SmoothVectorField 5 M) (F : M → ℝ)
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hXnn : ∀ z, 0 ≤ X.lieDeriv F z)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s+t) x)
    (hΦcont : ∀ t, Continuous (Φ t))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {K W : Set M} (hK : IsCompact K) (hKW : K ⊆ W)
    (hpos : ∀ z ∈ K, ¬ IsCriticalPt 5 F z → 0 < X.lieDeriv F z)
    (k : Fin 5) (p q : M) (honly : ∀ z ∈ K, IsCriticalPt 5 F z → z = p ∨ z = q)
    {φp φq : OpenPartialHomeomorph M Euc5}
    (hφpma : φp ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hφqma : φq ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {Rp Rq sp sq A a b B Tc : ℝ}
    (hRp : 0 < Rp) (hRq : 0 < Rq)
    (hsp : 0 < sp) (hspRp : sp < Rp/4)
    (hsq : 0 < sq) (hsqRq : sq < Rq/5)
    (hA : A < a) (hB : b < B)
    (hpa : a < F p-Rp^2) (hpq : F p+Rp^2 < F q-Rq^2) (hqb : F q+Rq^2 < b)
    (hpcb : Metric.closedBall (0:Euc5) Rp ⊆ φp.target)
    (hqcb : Metric.closedBall (0:Euc5) Rq ⊆ φq.target)
    (hp : φp.symm 0 = p) (hq : φq.symm 0 = q)
    (hquadp : ∀ y ∈ Metric.closedBall (0:Euc5) Rp, F (φp.symm y) = F p+morseQuad k.1 5 y)
    (hquadq : ∀ y ∈ Metric.closedBall (0:Euc5) Rq, F (φq.symm y) = F q+morseQuad (k.1+1) 5 y)
    (hmodelp : ∀ y ∈ Metric.closedBall (0:Euc5) Rp, chartVec φp X.toFun y = morseGrad2 k.1 y)
    (hmodelq : ∀ y ∈ Metric.closedBall (0:Euc5) Rq, chartVec φq X.toFun y = morseGrad2 (k.1+1) y)
    (vp vq : Euc5) (hvp : ‖vp‖ = 1) (hvq : ‖vq‖ = 1)
    (hvpblock : ∀ i : Fin 5, i.1 < k.1 → vp i = 0)
    (hvqblock : ∀ i : Fin 5, k.1 < i.1 → vq i = 0)
    (hconn : Φ Tc (φp.symm (sp • vp)) = φq.symm (sq • vq))
    (hunique : ∀ x, Tendsto (fun t => Φ (-t) x) atTop (𝓝 p) →
      Tendsto (fun t => Φ t x) atTop (𝓝 q) → ∃ t, x = Φ t (φp.symm (sp • vp)))
    (htrap : ∀ z ∈ (φp.symm '' Metric.closedBall (0:Euc5) Rp) ∪
        (φq.symm '' Metric.closedBall (0:Euc5) Rq),
      ∀ t, A ≤ F (Φ t z) → F (Φ t z) ≤ B → Φ t z ∈ K) :
    (∀ y ∈ Metric.sphere (0:Euc5) (3*Rp/4),
      (∀ i : Fin 5, i.1 < k.1 → y i = 0) → y ≠ (3*Rp/4) • vp →
      ∃ T>0, (∀ t ∈ Set.Icc 0 T, Φ t (φp.symm y) ∈ W) ∧ b < F (Φ T (φp.symm y))) ∧
    (∀ y ∈ Metric.sphere (0:Euc5) (3*Rq/4),
      (∀ i : Fin 5, i.1 < k.1+1 → y i = 0) →
      ∃ T>0, (∀ t ∈ Set.Icc 0 T, Φ t (φq.symm y) ∈ W) ∧ b < F (Φ T (φq.symm y))) ∧
    (∀ y ∈ Metric.sphere (0:Euc5) (3*Rq/4),
      (∀ i : Fin 5, k.1 < i.1 → y i = 0) → y ≠ (3*Rq/4) • vq →
      ∃ T>0, (∀ t ∈ Set.Icc (-T) 0, Φ t (φq.symm y) ∈ W) ∧ F (Φ (-T) (φq.symm y)) < a) ∧
    (∀ y ∈ Metric.sphere (0:Euc5) (3*Rp/4),
      (∀ i : Fin 5, k.1 ≤ i.1 → y i = 0) →
      ∃ T>0, (∀ t ∈ Set.Icc (-T) 0, Φ t (φp.symm y) ∈ W) ∧ F (Φ (-T) (φp.symm y)) < a) := by
  let Pu := {y : Euc5 | y ∈ Metric.sphere (0:Euc5) (3*Rp/4) ∧ ∀ i : Fin 5, i.1 < k.1 → y i = 0}
  let Ps := {y : Euc5 | y ∈ Metric.sphere (0:Euc5) (3*Rp/4) ∧ ∀ i : Fin 5, k.1 ≤ i.1 → y i = 0}
  let Qu := {y : Euc5 | y ∈ Metric.sphere (0:Euc5) (3*Rq/4) ∧ ∀ i : Fin 5, i.1 < k.1+1 → y i = 0}
  let Qs := {y : Euc5 | y ∈ Metric.sphere (0:Euc5) (3*Rq/4) ∧ ∀ i : Fin 5, k.1+1 ≤ i.1 → y i = 0}
  let Pout := φp.symm '' Pu
  let Pin := φp.symm '' Ps
  let Qout := φq.symm '' Qu
  let Qin := φq.symm '' Qs
  let up := (3*Rp/4) • vp
  let uq := (3*Rq/4) • vq
  let u := φp.symm up
  let v := φq.symm uq
  have hPu : up ∈ Pu := by
    constructor
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 3*Rp/4), hvp, mul_one]
    · intro i hi
      simp [up, PiLp.smul_apply, hvpblock i hi]
  have hQs : uq ∈ Qs := by
    constructor
    · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 3*Rq/4), hvq, mul_one]
    · intro i hi
      simp [uq, PiLp.smul_apply, hvqblock i (by omega)]
  have hu : u ∈ Pout := ⟨up, hPu, rfl⟩
  have hv : v ∈ Qin := ⟨uq, hQs, rfl⟩
  have hball (R : ℝ) (hR : 0 < R) (y : Euc5)
      (hy : y ∈ Metric.sphere (0:Euc5) (3*R/4)) : y ∈ Metric.ball (0:Euc5) R := by
    rw [Metric.mem_sphere, dist_zero_right] at hy
    rw [Metric.mem_ball, dist_zero_right, hy]
    linarith
  have hnorm (R : ℝ) (y : Euc5) (hy : y ∈ Metric.sphere (0:Euc5) (3*R/4)) : ‖y‖ = 3*R/4 := by rwa [Metric.mem_sphere, dist_zero_right] at hy
  have hPoutheight (x : M) (hx : x ∈ Pout) : F x = F p+(3*Rp/4)^2 := by
    rcases hx with ⟨y, hy, rfl⟩
    rw [hquadp y (Metric.ball_subset_closedBall (hball Rp hRp y hy.1)), w2_morseQuad_eq_norm_sq_on_unstable k.1 y hy.2, hnorm Rp y hy.1]
  have hPinheight (x : M) (hx : x ∈ Pin) : F x = F p-(3*Rp/4)^2 := by
    rcases hx with ⟨y, hy, rfl⟩
    rw [hquadp y (Metric.ball_subset_closedBall (hball Rp hRp y hy.1)),
      w2_morseQuad_eq_neg_norm_sq_on_stable k.1 y hy.2, hnorm Rp y hy.1]
    ring
  have hQoutheight (x : M) (hx : x ∈ Qout) : F x = F q+(3*Rq/4)^2 := by
    rcases hx with ⟨y, hy, rfl⟩
    rw [hquadq y (Metric.ball_subset_closedBall (hball Rq hRq y hy.1)), w2_morseQuad_eq_norm_sq_on_unstable (k.1+1) y hy.2, hnorm Rq y hy.1]
  have hQinheight (x : M) (hx : x ∈ Qin) : F x = F q-(3*Rq/4)^2 := by
    rcases hx with ⟨y, hy, rfl⟩
    rw [hquadq y (Metric.ball_subset_closedBall (hball Rq hRq y hy.1)),
      w2_morseQuad_eq_neg_norm_sq_on_stable (k.1+1) y hy.2, hnorm Rq y hy.1]
    ring
  have htrap' (x : M) (hx : x ∈ Pout ∪ Pin ∪ Qout ∪ Qin) (t : ℝ)
      (htA : A ≤ F (Φ t x)) (htB : F (Φ t x) ≤ B) : Φ t x ∈ K := by
    apply htrap x ?_ t htA htB
    rcases hx with ((hx|hx)|hx)|hx
    · obtain ⟨y, hy, rfl⟩ := hx; exact Or.inl ⟨y, Metric.ball_subset_closedBall (hball Rp hRp y hy.1), rfl⟩
    · obtain ⟨y, hy, rfl⟩ := hx; exact Or.inl ⟨y, Metric.ball_subset_closedBall (hball Rp hRp y hy.1), rfl⟩
    · obtain ⟨y, hy, rfl⟩ := hx; exact Or.inr ⟨y, Metric.ball_subset_closedBall (hball Rq hRq y hy.1), rfl⟩
    · obtain ⟨y, hy, rfl⟩ := hx; exact Or.inr ⟨y, Metric.ball_subset_closedBall (hball Rq hRq y hy.1), rfl⟩
  have hup : F u = F p+(3*Rp/4)^2 := hPoutheight u hu
  have hvq' : F v = F q-(3*Rq/4)^2 := hQinheight v hv
  have huu : A < F u ∧ F p < F u ∧ F u < F q ∧ F u < B := by
    rw [hup]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_pos_of_pos hRp, sq_nonneg Rq]
  have hvv : A < F v ∧ F p < F v ∧ F v < F q ∧ F v < B := by
    rw [hvq']
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_pos_of_pos hRq, sq_nonneg Rp]
  have huK : u ∈ K := by
    simpa only [hΦ0] using htrap' u (Or.inl (Or.inl (Or.inl hu))) 0
      (by rw [hΦ0];exact huu.1.le) (by rw [hΦ0];exact huu.2.2.2.le)
  have hvK : v ∈ K := by
    simpa only [hΦ0] using htrap' v (Or.inr hv) 0
      (by rw [hΦ0];exact hvv.1.le) (by rw [hΦ0];exact hvv.2.2.2.le)
  have hupos : 0 < X.lieDeriv F u := hpos u huK (fun hc => by
    rcases honly u huK hc with h|h
    · exact huu.2.1.ne (congrArg F h).symm
    · exact huu.2.2.1.ne (congrArg F h))
  have hvpos : 0 < X.lieDeriv F v := hpos v hvK (fun hc => by
    rcases honly v hvK hc with h|h
    · exact hvv.2.1.ne (congrArg F h).symm
    · exact hvv.2.2.1.ne (congrArg F h))
  have hPoutlim (x : M) (hx : x ∈ Pout) : Tendsto (fun t => Φ (-t) x) atTop (𝓝 p) := by
    obtain ⟨y, hy, rfl⟩ := hx
    rw [←hp]
    exact w2_exact_morse_unstable_ray_limit_5d X Φ hΦ0 hΦcurve hφpma hRp hpcb k.1 hmodelp y
      (hball Rp hRp y hy.1) hy.2
  have hQinlim (x : M) (hx : x ∈ Qin) : Tendsto (fun t => Φ t x) atTop (𝓝 q) := by
    obtain ⟨y, hy, rfl⟩ := hx
    rw [←hq]
    exact w2_exact_morse_stable_ray_limit_5d X Φ hΦ0 hΦcurve hφqma hRq hqcb (k.1+1) hmodelq y
      (hball Rq hRq y hy.1) hy.2
  let tp := Real.log (sp/(3*Rp/4))/2
  let tq := -Real.log (sq/(3*Rq/4))/2
  have hpdiv : 0 < sp/(3*Rp/4) := div_pos hsp (by positivity)
  have hqdiv : 0 < sq/(3*Rq/4) := div_pos hsq (by positivity)
  have hpdivlt : sp/(3*Rp/4) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hqdivlt : sq/(3*Rq/4) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have htp : tp ≤ 0 := by dsimp [tp];linarith [Real.log_neg hpdiv hpdivlt]
  have htq : 0 ≤ tq := by dsimp [tq];linarith [Real.log_neg hqdiv hqdivlt]
  have hpcontract : Φ tp u = φp.symm (sp • vp) := by
    unfold u
    rw [w2_exact_morse_unstable_ray_flow_5d X Φ hΦ0 hΦcurve hφpma hRp hpcb k.1 hmodelp
      up (hball Rp hRp up hPu.1) hPu.2 tp htp]
    rw [show Real.exp (2*tp) = sp/(3*Rp/4) by dsimp [tp];rw [show 2*(Real.log (sp/(3*Rp/4))/2) = Real.log (sp/(3*Rp/4)) by ring, Real.exp_log hpdiv]]
    simp only [up, smul_smul]
    congr 2;field_simp
  have hqcontract : Φ tq v = φq.symm (sq • vq) := by
    unfold v
    rw [w2_exact_morse_stable_ray_flow_5d X Φ hΦ0 hΦcurve hφqma hRq hqcb (k.1+1) hmodelq
      uq (hball Rq hRq uq hQs.1) hQs.2 tq htq]
    rw [show Real.exp (-2*tq) = sq/(3*Rq/4) by dsimp [tq];rw [show -2*(-Real.log (sq/(3*Rq/4))/2) = Real.log (sq/(3*Rq/4)) by ring, Real.exp_log hqdiv]]
    simp only [uq, smul_smul]
    congr 2;field_simp
  have hconn' : ∃ t, v = Φ t u := by
    refine ⟨-tq+(Tc+tp), ?_⟩
    rw [←hΦadd, ←hΦadd, hpcontract, hconn, ←hqcontract, hΦadd, neg_add_cancel, hΦ0]
  have hunique' (x : M) (hp' : Tendsto (fun t => Φ (-t) x) atTop (𝓝 p))
      (hq' : Tendsto (fun t => Φ t x) atTop (𝓝 q)) : ∃ t, x = Φ t u := by
    obtain ⟨t, ht⟩ := hunique x hp' hq'
    exact ⟨t+tp, by rw [←hΦadd, hpcontract, ←ht]⟩
  obtain ⟨H1, H2, H3, H4⟩ := w2_pair_four_transits_of_unique_connection_5d X F hF hXnn
    Φ hΦ0 hΦadd hΦcont hΦcurve hK hKW hpos p q honly hA hB Pout Pin Qout Qin u v hu hv
    htrap'
    (fun x hx => by rw [hPinheight x hx];refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_pos_of_pos hRp, sq_nonneg Rq])
    (fun x hx => by rw [hPoutheight x hx, hup];refine ⟨?_, ?_, ?_, rfl⟩ <;> nlinarith [sq_pos_of_pos hRp, sq_nonneg Rq])
    (fun x hx => by rw [hQinheight x hx, hvq'];refine ⟨?_, ?_, ?_, rfl⟩ <;> nlinarith [sq_pos_of_pos hRq, sq_nonneg Rp])
    (fun x hx => by rw [hQoutheight x hx];refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_pos_of_pos hRq, sq_nonneg Rp])
    hupos hvpos hPoutlim hQinlim hconn' hunique'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy haxes hne
    exact H1 (φp.symm y) ⟨y, ⟨hy, haxes⟩, rfl⟩ (fun h =>
      hne (φp.symm.injOn (hpcb (Metric.ball_subset_closedBall (hball Rp hRp y hy)))
        (hpcb (Metric.ball_subset_closedBall (hball Rp hRp up hPu.1))) h))
  · intro y hy haxes
    exact H2 (φq.symm y) ⟨y, ⟨hy, haxes⟩, rfl⟩
  · intro y hy haxes hne
    exact H3 (φq.symm y) ⟨y, ⟨hy, fun i hi => haxes i (by omega)⟩, rfl⟩ (fun h =>
      hne (φq.symm.injOn (hqcb (Metric.ball_subset_closedBall (hball Rq hRq y hy)))
        (hqcb (Metric.ball_subset_closedBall (hball Rq hRq uq hQs.1))) h))
  · intro y hy haxes
    exact H4 (φp.symm y) ⟨y, ⟨hy, haxes⟩, rfl⟩

#print axioms w2_exact_morse_unstable_ray_flow_5d
#print axioms w2_exact_morse_stable_ray_limit_5d
#print axioms w2_exact_morse_unstable_ray_limit_5d
#print axioms w2_morseQuad_eq_norm_sq_on_unstable
#print axioms w2_morseQuad_eq_neg_norm_sq_on_stable
#print axioms w2_raw_adjacent_pair_sphere_transits_5d
end Poincare4DModern.Outer
