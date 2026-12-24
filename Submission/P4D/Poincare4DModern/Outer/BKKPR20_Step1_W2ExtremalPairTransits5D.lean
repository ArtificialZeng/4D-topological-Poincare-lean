import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalStableBranches5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ExtremalFiniteTrap5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Forward transit lemmas for an isolated 0/1 pair, reducing nonconnecting
sphere transit to the two actual incoming saddle branches. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Euc 5

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc5 M]
  [IsManifold (𝓘(ℝ, Euc5)) ∞ M]

/-- In an exact index-zero Morse chart the entire backwards ray contracts
exponentially to the minimum. -/
theorem w2_exact_indexZero_backward_ray_5d
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {φ : OpenPartialHomeomorph M Euc5} (hφma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {R : ℝ} (_hR : 0 < R) (hcb : Metric.closedBall (0 : Euc5) R ⊆ φ.target)
    (hmodel : ∀ y ∈ Metric.closedBall (0 : Euc5) R, chartVec φ X.toFun y = morseGrad2 0 y)
    (z : Euc5) (hz : z ∈ Metric.ball (0 : Euc5) R) :
    ∀ t : ℝ, t ≤ 0 → Φ t (φ.symm z) = φ.symm (Real.exp (2 * t) • z) := by
  let y : ℝ → Euc5 := fun t => Real.exp (2 * t) • z
  let I : Set ℝ := y ⁻¹' Metric.ball (0 : Euc5) R
  let γ : ℝ → M := φ.symm ∘ y
  have hycont : Continuous y :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const
  have hI : IsOpen I := isOpen_ball.preimage hycont
  have hynorm (t : ℝ) (ht : t ≤ 0) : ‖y t‖ ≤ ‖z‖ := by
    change ‖Real.exp (2 * t) • z‖ ≤ ‖z‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith))
  have hmem (t : ℝ) (ht : t ≤ 0) : t ∈ I :=
    mem_ball_zero_iff.mpr ((hynorm t ht).trans_lt (mem_ball_zero_iff.mp hz))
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
  have hmorse (t : ℝ) : morseGrad2 0 (y t) = (2 : ℝ) • y t := by
    ext i
    simp [morseGrad2, morseGradVec, PiLp.smul_apply, smul_eq_mul]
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

/-- Two points in an exact index-zero Morse ball on the same global orbit
lie on the same positive radial ray. It is not enough for connectedness to
hold topologically: this gives the exact no-secondary-trajectory criterion
at the bottom ball. -/
theorem w2_indexZero_same_orbit_same_ray_5d
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {φ : OpenPartialHomeomorph M Euc5} (hφma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {R : ℝ} (hR : 0 < R) (hcb : Metric.closedBall (0 : Euc5) R ⊆ φ.target)
    (hmodel : ∀ y ∈ Metric.closedBall (0 : Euc5) R, chartVec φ X.toFun y = morseGrad2 0 y)
    {z w : Euc5} (hz : z ∈ Metric.ball (0 : Euc5) R) (hw : w ∈ Metric.ball (0 : Euc5) R)
    {t : ℝ} (h : Φ t (φ.symm z) = φ.symm w) :
    ∃ c : ℝ, 0 < c ∧ z = c • w := by
  let u := min 0 (-t)
  have hu : u ≤ 0 := min_le_left _ _
  have hut : u + t ≤ 0 := by dsimp [u]; linarith [min_le_right (0 : ℝ) (-t)]
  have he := congrArg (Φ u) h
  rw [hΦadd, w2_exact_indexZero_backward_ray_5d X Φ hΦ0 hΦcurve hφma hR hcb hmodel z hz (u + t) hut,
    w2_exact_indexZero_backward_ray_5d X Φ hΦ0 hΦcurve hφma hR hcb hmodel w hw u hu] at he
  have hray (v : Euc5) (hv : v ∈ Metric.ball (0 : Euc5) R) (a : ℝ) (ha : a ≤ 0) :
      Real.exp (2 * a) • v ∈ φ.target := by
    apply hcb
    apply Metric.ball_subset_closedBall
    apply mem_ball_zero_iff.mpr
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by linarith : 2 * a ≤ 0))).trans_lt (mem_ball_zero_iff.mp hv)
  have heq := φ.symm.injOn (hray z hz (u + t) hut) (hray w hw u hu) he
  refine ⟨Real.exp (2 * u) / Real.exp (2 * (u + t)), div_pos (Real.exp_pos _) (Real.exp_pos _), ?_⟩
  have eq := congrArg (fun y : Euc5 => (Real.exp (2 * (u + t)))⁻¹ • y) heq
  simpa only [smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul, div_eq_mul_inv,
    mul_comm ((Real.exp (2 * (u + t)))⁻¹) (Real.exp (2 * u))] using eq

/-- A starting point whose height exceeds every critical point in its compact
trap must transit to the upper height. This directly treats the outgoing
unstable sphere of the upper critical point of an isolated 0/1 pair. -/
theorem w2_forward_transit_above_critical_trap_5d
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (X : SmoothVectorField 5 M) (hXnn : ∀ z, 0 ≤ X.lieDeriv F z)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦcont : ∀ s, Continuous (Φ s))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {K W : Set M} (hK : IsCompact K) (hKW : K ⊆ W)
    (hpos : ∀ p ∈ K, ¬ IsCriticalPt 5 F p → 0 < X.lieDeriv F p)
    (x : M) {c : ℝ} (hxc : F x < c)
    (htrap : ∀ t ≥ 0, F (Φ t x) ≤ c → Φ t x ∈ K)
    (hheight : ∀ p ∈ K, IsCriticalPt 5 F p → F p < F x) :
    ∃ T > 0, (∀ t ∈ Set.Icc 0 T, Φ t x ∈ W) ∧ F (Φ T x) = c := by
  have hd (t : ℝ) : HasDerivAt (fun u => F (Φ u x)) (X.lieDeriv F (Φ t x)) t :=
    (hΦcurve x).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)
  have hmono : Monotone (fun t => F (Φ t x)) :=
    monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
      (fun t => by rw [(hd t).deriv]; exact hXnn _)
  have hit : ∃ T ≥ 0, c ≤ F (Φ T x) := by
    by_contra hn
    have hbd : ∀ t ≥ 0, F (Φ t x) ≤ c :=
      fun t ht => (lt_of_not_ge fun hh => hn ⟨t, ht, hh⟩).le
    obtain ⟨p, hpK, hpc, hpcl⟩ :=
      w2_exists_critical_cluster_of_compact_trap_5d X F hF hXnn Φ hΦ0 hΦadd hΦcont
        hΦcurve x c hbd hK (fun t ht => htrap t ht (hbd t ht)) hpos
    have hu := w2_cluster_height_upper_5d hF.continuous hmono hpcl 0
    change F (Φ 0 x) ≤ F p at hu
    rw [hΦ0] at hu
    exact (hheight p hpK hpc).not_ge hu
  obtain ⟨T, hT, hcT⟩ := hit
  have hc0 : F (Φ 0 x) ≤ c := by rw [hΦ0]; exact hxc.le
  have htimecont : Continuous (fun u => F (Φ u x)) :=
    hF.continuous.comp (continuousOn_univ.mp (hΦcurve x).1)
  obtain ⟨t, ht, htc⟩ := intermediate_value_Icc hT htimecont.continuousOn ⟨hc0, hcT⟩
  have htp : 0 < t := by
    refine lt_of_le_of_ne ht.1 fun he => ?_
    change F (Φ t x) = c at htc
    rw [← he, hΦ0] at htc
    exact hxc.ne htc
  exact ⟨t, htp, fun u hu => hKW (htrap u hu.1 ((hmono hu.2).trans htc.le)), htc⟩

/-- In an isolated 0/1 trap, an orbit that misses the two incoming saddle
representatives and is not the stationary minimum or saddle must transit
to the upper height. No forward sphere-transit assumption appears. -/
theorem w2_forward_transit_avoiding_01_branches_5d
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (X : SmoothVectorField 5 M) (hXnn : ∀ z, 0 ≤ X.lieDeriv F z)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦcont : ∀ s, Continuous (Φ s))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {K W : Set M} (hK : IsCompact K) (hKW : K ⊆ W)
    (hpos : ∀ p ∈ K, ¬ IsCriticalPt 5 F p → 0 < X.lieDeriv F p)
    (p q x : M) (hxnp : x ≠ p) (hxnq : x ≠ q)
    (honly : ∀ a ∈ K, IsCriticalPt 5 F a → a = p ∨ a = q)
    {φp φq : OpenPartialHomeomorph M Euc5}
    (hφpma : φp ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hφqma : φq ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {Rp Rq : ℝ} (hRp : 0 < Rp) (hRq : 0 < Rq)
    (hpcb : Metric.closedBall (0 : Euc5) Rp ⊆ φp.target)
    (hqcb : Metric.closedBall (0 : Euc5) Rq ⊆ φq.target)
    (hp : φp.symm 0 = p) (hq : φq.symm 0 = q)
    (hquadp : ∀ y ∈ Metric.closedBall (0 : Euc5) Rp, F (φp.symm y) = F p + morseQuad 0 5 y)
    (hmodelp : ∀ y ∈ Metric.closedBall (0 : Euc5) Rp, chartVec φp X.toFun y = morseGrad2 0 y)
    (hmodelq : ∀ y ∈ Metric.closedBall (0 : Euc5) Rq, chartVec φq X.toFun y = morseGrad2 1 y)
    (s : ℝ) (hs : 0 < s) (hsRq : s < Rq)
    (havoid : ∀ t : ℝ,
      Φ t x ≠ φq.symm (EuclideanSpace.single (0 : Fin 5) s) ∧
      Φ t x ≠ φq.symm (EuclideanSpace.single (0 : Fin 5) (-s)))
    {c : ℝ} (hxc : F x < c)
    (htrap : ∀ t ≥ 0, F (Φ t x) ≤ c → Φ t x ∈ K) :
    ∃ T > 0, (∀ t ∈ Set.Icc 0 T, Φ t x ∈ W) ∧ F (Φ T x) = c := by
  have hd (t : ℝ) : HasDerivAt (fun u => F (Φ u x)) (X.lieDeriv F (Φ t x)) t :=
    (hΦcurve x).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)
  have hmono : Monotone (fun t => F (Φ t x)) :=
    monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
      (fun t => by rw [(hd t).deriv]; exact hXnn _)
  have hfin : {a ∈ K | IsCriticalPt 5 F a}.Finite :=
    ((Set.finite_singleton q).insert p).subset fun a ha => by simpa using honly a ha.1 ha.2
  have hit : ∃ T ≥ 0, c ≤ F (Φ T x) := by
    by_contra hn
    have hbd : ∀ t ≥ 0, F (Φ t x) ≤ c :=
      fun t ht => (lt_of_not_ge fun hh => hn ⟨t, ht, hh⟩).le
    obtain ⟨u, huK, hucrit, hulim⟩ := w2_tendsto_critical_of_finite_compact_trap_5d
      X F hF hXnn Φ hΦ0 hΦadd hΦcont hΦcurve x c hbd hK
      (fun t ht => htrap t ht (hbd t ht)) hpos hfin
    rcases honly u huK hucrit with hp' | hq'
    · subst u
      exact hxnp (w2_indexZero_cluster_eq_initial_5d hF.continuous X Φ hΦ0
        hΦadd hΦcurve hmono hulim.mapClusterPt hφpma hRp hpcb hp hquadp hmodelp)
    · subst u
      obtain ⟨t, ht | ht⟩ := w2_indexOne_limit_meets_incoming_branch_5d
        X Φ hΦ0 hΦadd hΦcurve hxnq hulim hφqma hRq hqcb hq hmodelq s hs hsRq
      · exact (havoid t).1 ht
      · exact (havoid t).2 ht
  obtain ⟨T, hT, hcT⟩ := hit
  have hc0 : F (Φ 0 x) ≤ c := by rw [hΦ0]; exact hxc.le
  have htimecont : Continuous (fun u => F (Φ u x)) :=
    hF.continuous.comp (continuousOn_univ.mp (hΦcurve x).1)
  obtain ⟨t, ht, htc⟩ := intermediate_value_Icc hT htimecont.continuousOn ⟨hc0, hcT⟩
  have htp : 0 < t := by
    refine lt_of_le_of_ne ht.1 fun he => ?_
    change F (Φ t x) = c at htc
    rw [← he, hΦ0] at htc
    exact hxc.ne htc
  exact ⟨t, htp, fun u hu => hKW (htrap u hu.1 ((hmono hu.2).trans htc.le)), htc⟩

/-- Stable-axis representative notation used by the cancellation theorem. -/
theorem w2_single_eq_insertCoord_5d (k : Fin 5) (s : ℝ) :
    EuclideanSpace.single k s = insertCoord k (0, s) := by
  ext i
  refine Fin.succAboveCases k ?_ ?_ i
  · simp [PiLp.single_apply, insertCoord_apply_same]
  · intro j
    rw [insertCoord_apply_succAbove]
    simp [PiLp.single_apply, Fin.succAbove_ne]

/-- A nonconnecting outgoing ray at the index-zero member of an isolated
pair transits to the upper height. The other saddle branch has a trajectory
below the minimum's height (the geometric nonloop condition). We derive
exclusion of both incoming saddle branches, rather than assuming it for
every outgoing direction. -/
theorem w2_forward_transit_nonconnecting_0_ray_5d
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (X : SmoothVectorField 5 M) (hXnn : ∀ z, 0 ≤ X.lieDeriv F z)
    (Φ : ℝ → M → M) (hΦ0 : ∀ x, Φ 0 x = x) (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦcont : ∀ s, Continuous (Φ s))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {K W : Set M} (hK : IsCompact K) (hKW : K ⊆ W)
    (hpos : ∀ p ∈ K, ¬ IsCriticalPt 5 F p → 0 < X.lieDeriv F p)
    (p q : M) (honly : ∀ a ∈ K, IsCriticalPt 5 F a → a = p ∨ a = q)
    {φp φq : OpenPartialHomeomorph M Euc5}
    (hφpma : φp ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hφqma : φq ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {Rp Rq : ℝ} (hRp : 0 < Rp) (hRq : 0 < Rq)
    (hpcb : Metric.closedBall (0 : Euc5) Rp ⊆ φp.target)
    (hqcb : Metric.closedBall (0 : Euc5) Rq ⊆ φq.target)
    (hp : φp.symm 0 = p) (hq : φq.symm 0 = q)
    (hquadp : ∀ y ∈ Metric.closedBall (0 : Euc5) Rp, F (φp.symm y) = F p + morseQuad 0 5 y)
    (hmodelp : ∀ y ∈ Metric.closedBall (0 : Euc5) Rp, chartVec φp X.toFun y = morseGrad2 0 y)
    (hmodelq : ∀ y ∈ Metric.closedBall (0 : Euc5) Rq, chartVec φq X.toFun y = morseGrad2 1 y)
    (sp sq : ℝ) (hsp : 0 < sp) (hspRp : sp < Rp) (hsq : 0 < sq) (hsqRq : sq < Rq)
    (Tc : ℝ)
    (hconn : Φ Tc (φp.symm (insertCoord (0 : Fin 5) (0, sp))) =
      φq.symm (insertCoord (0 : Fin 5) (0, sq)))
    (hother : ∃ t : ℝ, F (Φ t (φq.symm (insertCoord (0 : Fin 5) (0, -sq)))) < F p)
    (hFpq : F p + Rp ^ 2 < F q)
    (z : Euc5) (hz : z ∈ Metric.ball (0 : Euc5) Rp) (hz0 : z ≠ 0)
    (hnotRay : ¬ (dropCoord (0 : Fin 5) z = 0 ∧ 0 < z (0 : Fin 5)))
    {c : ℝ} (hxc : F (φp.symm z) < c)
    (htrap : ∀ t ≥ 0, F (Φ t (φp.symm z)) ≤ c → Φ t (φp.symm z) ∈ K) :
    ∃ T > 0, (∀ t ∈ Set.Icc 0 T, Φ t (φp.symm z) ∈ W) ∧ F (Φ T (φp.symm z)) = c := by
  let x := φp.symm z
  let w : Euc5 := insertCoord (0 : Fin 5) (0, sp)
  have hw : w ∈ Metric.ball (0 : Euc5) Rp := by
    apply mem_ball_zero_iff.mpr
    change ‖insertCoord (0 : Fin 5) (0, sp)‖ < Rp
    have hn := norm_insertCoord_le (0 : Fin 5) (0 : Euc 4) sp
    simp [abs_of_pos hsp] at hn
    exact hn.trans_lt hspRp
  have hxnp : x ≠ p := by
    intro hx
    exact hz0 (φp.symm.injOn (hpcb (Metric.ball_subset_closedBall hz))
      (hpcb (Metric.mem_closedBall_self hRp.le)) (hx.trans hp.symm))
  have hminquad (y : Euc5) : morseQuad 0 5 y = ‖y‖ ^ 2 := by
    unfold morseQuad
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hxheight : F x = F p + ‖z‖ ^ 2 := by
    rw [show x = φp.symm z from rfl, hquadp z (Metric.ball_subset_closedBall hz), hminquad]
  have hxnq : x ≠ q := by
    intro he
    have hnz := mem_ball_zero_iff.mp hz
    rw [he] at hxheight
    nlinarith [norm_nonneg z, mul_pos (sub_pos.mpr hnz) (by positivity : 0 < Rp + ‖z‖)]
  have hd (t : ℝ) : HasDerivAt (fun u => F (Φ u x)) (X.lieDeriv F (Φ t x)) t :=
    (hΦcurve x).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)
  have hmono : Monotone (fun t => F (Φ t x)) :=
    monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
      (fun t => by rw [(hd t).deriv]; exact hXnn _)
  have hheight (t : ℝ) : F p ≤ F (Φ t x) := by
    by_cases ht : 0 ≤ t
    · have hh := hmono ht
      change F (Φ 0 x) ≤ F (Φ t x) at hh
      rw [hΦ0, hxheight] at hh
      linarith [sq_nonneg ‖z‖]
    · have hneg : t ≤ 0 := le_of_not_ge ht
      have hray := w2_exact_indexZero_backward_ray_5d X Φ hΦ0 hΦcurve
        hφpma hRp hpcb hmodelp z hz t hneg
      have hnorm : Real.exp (2 * t) • z ∈ Metric.closedBall (0 : Euc5) Rp := by
        apply Metric.ball_subset_closedBall
        apply mem_ball_zero_iff.mpr
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (by linarith : 2 * t ≤ 0))).trans_lt (mem_ball_zero_iff.mp hz)
      change F p ≤ F (Φ t (φp.symm z))
      rw [hray, hquadp _ hnorm, hminquad]
      linarith [sq_nonneg ‖Real.exp (2 * t) • z‖]
  have havoid (t : ℝ) :
      Φ t x ≠ φq.symm (EuclideanSpace.single (0 : Fin 5) sq) ∧
      Φ t x ≠ φq.symm (EuclideanSpace.single (0 : Fin 5) (-sq)) := by
    constructor
    · rw [w2_single_eq_insertCoord_5d]
      intro he
      have h := congrArg (Φ (-Tc)) (he.trans hconn.symm)
      rw [hΦadd, hΦadd, neg_add_cancel, hΦ0] at h
      obtain ⟨u, hu, heq⟩ := w2_indexZero_same_orbit_same_ray_5d
        X Φ hΦ0 hΦadd hΦcurve hφpma hRp hpcb hmodelp hz hw (by simpa [x, w] using h)
      apply hnotRay
      rw [heq]
      constructor
      · rw [map_smul]
        change u • dropCoord (0 : Fin 5) (insertCoord (0 : Fin 5) (0, sp)) = 0
        rw [dropCoord_insertCoord, smul_zero]
      · change 0 < (u • insertCoord (0 : Fin 5) (0, sp)) (0 : Fin 5)
        rw [PiLp.smul_apply, smul_eq_mul, insertCoord_apply_same]
        exact mul_pos hu hsp
    · rw [w2_single_eq_insertCoord_5d]
      intro he
      obtain ⟨v, hv⟩ := hother
      rw [← he, hΦadd] at hv
      exact hv.not_ge (hheight (v + t))
  exact w2_forward_transit_avoiding_01_branches_5d hF X hXnn Φ hΦ0 hΦadd
    hΦcont hΦcurve hK hKW hpos p q x hxnp hxnq honly hφpma hφqma hRp hRq hpcb hqcb hp hq
    hquadp hmodelp hmodelq sq hsq hsqRq havoid hxc htrap

#print axioms w2_exact_indexZero_backward_ray_5d
#print axioms w2_indexZero_same_orbit_same_ray_5d
#print axioms w2_forward_transit_above_critical_trap_5d
#print axioms w2_forward_transit_avoiding_01_branches_5d
#print axioms w2_single_eq_insertCoord_5d
#print axioms w2_forward_transit_nonconnecting_0_ray_5d

end Poincare4DModern.Outer
