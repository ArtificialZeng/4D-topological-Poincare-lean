import NativeAvoidingTransitTarget

/-! Frozen Producer2: actual chosen transit times and calibrated equality
from finite-time avoidance, without a global antitone or Boundaryless input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeAvoidingTransit
open DifferentialGeometry.Topology NativeCancelTimeCalculus
variable {n : ℕ} {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (Fin n→ℝ) H}
  [IsManifold I ∞ M] [T2Space M] {f : M→ℝ} {a b : ℝ}
  {c : SourceData I f a b} (T : Transit c)

open DifferentialGeometry.Analysis.ODE

/-- Before and at the actual first lower hit, lower strictness and the
existing forward trapping bound give BOTH strip inequalities. -/
theorem forward_mem_strip_before_lower_hit {x : M} (hx : f x∈Icc a b)
    {s : ℝ} (hs : 0 ≤ s) (hsτ : s ≤ T.τ₀ x) :
    f (T.cancellationFlow s x)∈Icc a b := by
  obtain ⟨_,hhit,hbefore⟩ := T.τ₀_spec hx
  refine ⟨?_,T.f_cancellationFlow_le_b' hx.2 hs⟩
  rcases hsτ.eq_or_lt with heq | hlt
  · rw [heq,hhit]
  · exact (hbefore s ⟨hs,hlt⟩).le

/-- The corresponding backward statement uses the actual first upper hit
and the existing backward lower trapping bound. No antitone hypothesis. -/
theorem backward_mem_strip_before_upper_hit {x : M} (hx : f x∈Icc a b)
    {s : ℝ} (hs : 0 ≤ s) (hsτ : s ≤ T.τ₁ x) :
    f (T.cancellationFlow (-s) x)∈Icc a b := by
  obtain ⟨_,hhit,hbefore⟩ := T.τ₁_spec hx
  refine ⟨T.f_cancellationFlow_neg_ge_a' hx.1 hs,?_⟩
  rcases hsτ.eq_or_lt with heq | hlt
  · rw [heq,hhit]
  · exact (hbefore s ⟨hs,hlt⟩).le

variable (A : Set M)
  (hunit : ∀ z, f z∈Icc a b → z∉A → dfV I f T.cancellationField z = -1)

include hunit in
/-- Existing true scalar integration along the actual integral curve. -/
theorem height_sub_on_avoiding_segment {x : M} {t : ℝ} (ht : 0 ≤ t)
    (hband : ∀ s∈Icc 0 t,f (T.cancellationFlow s x)∈Icc a b)
    (havoid : ∀ s∈Icc 0 t,T.cancellationFlow s x∉A) :
    f (T.cancellationFlow t x)=f x-t := by
  have H := f_eq_sub_of_integralCurve_on_set f c.hfs T.cancellationField
    {z | f z∈Icc a b ∧ z∉A} (fun z hz=>hunit z hz.1 hz.2)
    (T.isMIntegralCurve_cancellationFlow x) ht (fun s hs=>⟨hband s hs,havoid s hs⟩)
  simpa only [T.cancellationFlow_zero] using H

include hunit in
/-- Backward height integration is a rebase of the SAME given flow, using
its actual group law and integral curve; no negative-field shortcut. -/
theorem height_add_on_avoiding_backward_segment {x : M} {t : ℝ} (ht : 0 ≤ t)
    (hband : ∀ s∈Icc 0 t,f (T.cancellationFlow (-s) x)∈Icc a b)
    (havoid : ∀ s∈Icc 0 t,T.cancellationFlow (-s) x∉A) :
    f (T.cancellationFlow (-t) x)=f x+t := by
  have hshift (u : ℝ) : T.cancellationFlow u (T.cancellationFlow (-t) x)=
      T.cancellationFlow (-(t-u)) x := by
    rw [←T.cancellationFlow.map_add]
    congr 1
    ring
  have hb : ∀ u∈Icc 0 t,
      f (T.cancellationFlow u (T.cancellationFlow (-t) x))∈Icc a b := by
    intro u hu
    rw [hshift]
    exact hband (t-u) ⟨by linarith [hu.2],by linarith [hu.1]⟩
  have ha : ∀ u∈Icc 0 t,T.cancellationFlow u (T.cancellationFlow (-t) x)∉A := by
    intro u hu
    rw [hshift]
    exact havoid (t-u) ⟨by linarith [hu.2],by linarith [hu.1]⟩
  have H := height_sub_on_avoiding_segment T A hunit ht hb ha
  rw [T.cancellationFlow_cancellationFlow_neg] at H
  linarith

include hunit in
/-- A late first lower hit contradicts unit-speed integration over the
fixed interval [0,b-a]. Thus its actual chosen hit lies inside that interval. -/
theorem lower_hit_le_strip_width {x : M} (hx : f x∈Icc a b)
    (havoid : ∀ s∈Icc (-(b-a)) (b-a),T.cancellationFlow s x∉A) :
    T.τ₀ x ≤ b-a := by
  have hL : 0 ≤ b-a := sub_nonneg.mpr c.lt.le
  by_contra hlate
  have hlate' : b-a<T.τ₀ x := lt_of_not_ge hlate
  have hb : ∀ s∈Icc 0 (b-a),f (T.cancellationFlow s x)∈Icc a b :=
    fun s hs=>forward_mem_strip_before_lower_hit T hx hs.1 (hs.2.trans hlate'.le)
  have ha : ∀ s∈Icc 0 (b-a),T.cancellationFlow s x∉A := by
    intro s hs
    exact havoid s ⟨by linarith [hs.1],hs.2⟩
  have H := height_sub_on_avoiding_segment T A hunit hL hb ha
  have hstrict := (T.τ₀_spec hx).2.2 (b-a) ⟨hL,hlate'⟩
  linarith [hx.2]

include hunit in
/-- The late upper-hit contradiction uses the same actual backward trapping
and rebased unit integration, not any global monotonicity of the new field. -/
theorem upper_hit_le_strip_width {x : M} (hx : f x∈Icc a b)
    (havoid : ∀ s∈Icc (-(b-a)) (b-a),T.cancellationFlow s x∉A) :
    T.τ₁ x ≤ b-a := by
  have hL : 0 ≤ b-a := sub_nonneg.mpr c.lt.le
  by_contra hlate
  have hlate' : b-a<T.τ₁ x := lt_of_not_ge hlate
  have hb : ∀ s∈Icc 0 (b-a),f (T.cancellationFlow (-s) x)∈Icc a b :=
    fun s hs=>backward_mem_strip_before_upper_hit T hx hs.1 (hs.2.trans hlate'.le)
  have ha : ∀ s∈Icc 0 (b-a),T.cancellationFlow (-s) x∉A := by
    intro s hs
    exact havoid (-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have H := height_add_on_avoiding_backward_segment T A hunit hL hb ha
  have hstrict := (T.τ₁_spec hx).2.2 (b-a) ⟨hL,hlate'⟩
  linarith [hx.1]

include hunit in
/-- Exact ACTUAL chosen lower and upper hitting times from finite avoidance. -/
theorem chosen_times_of_finite_avoidance {x : M} (hx : f x∈Icc a b)
    (havoid : ∀ s∈Icc (-(b-a)) (b-a),T.cancellationFlow s x∉A) :
    T.τ₀ x=f x-a ∧ T.τ₁ x=b-f x := by
  have hL : 0 ≤ b-a := sub_nonneg.mpr c.lt.le
  obtain ⟨h₀,hhit₀,_⟩ := T.τ₀_spec hx
  obtain ⟨h₁,hhit₁,_⟩ := T.τ₁_spec hx
  have h₀L := lower_hit_le_strip_width T A hunit hx havoid
  have h₁L := upper_hit_le_strip_width T A hunit hx havoid
  have hb₀ : ∀ s∈Icc 0 (T.τ₀ x),f (T.cancellationFlow s x)∈Icc a b :=
    fun s hs=>forward_mem_strip_before_lower_hit T hx hs.1 hs.2
  have ha₀ : ∀ s∈Icc 0 (T.τ₀ x),T.cancellationFlow s x∉A := by
    intro s hs
    exact havoid s ⟨by linarith [hs.1],hs.2.trans h₀L⟩
  have hb₁ : ∀ s∈Icc 0 (T.τ₁ x),f (T.cancellationFlow (-s) x)∈Icc a b :=
    fun s hs=>backward_mem_strip_before_upper_hit T hx hs.1 hs.2
  have ha₁ : ∀ s∈Icc 0 (T.τ₁ x),T.cancellationFlow (-s) x∉A := by
    intro s hs
    exact havoid (-s) ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have H₀ := height_sub_on_avoiding_segment T A hunit h₀ hb₀ ha₀
  have H₁ := height_add_on_avoiding_backward_segment T A hunit h₁ hb₁ ha₁
  rw [hhit₀] at H₀
  rw [hhit₁] at H₁
  constructor <;> linarith

include hunit in
/-- The true existing calibrated function equals the original function at
this point. The outside-open-strip branch does not need any orbit condition. -/
theorem calibrated_eq_of_finite_avoidance {x : M}
    (havoid : ∀ s∈Icc (-(b-a)) (b-a),T.cancellationFlow s x∉A) :
    NativeRelativeCancelTransit.calibrated T x=f x := by
  by_cases hx : f x∈Ioo a b
  · obtain ⟨h₀,h₁⟩ := chosen_times_of_finite_avoidance T A hunit (Ioo_subset_Icc_self hx) havoid
    exact NativeRelativeCancelTransit.calibrated_eq_of_times T hx h₀ h₁
  · exact NativeRelativeCancelTransit.calibrated_of_notMem T hx

/-- Exact frozen generic times target. -/
theorem avoidingTransitTimesTarget_holds : avoidingTransitTimesTarget T := by
  intro A hunit x hx havoid
  exact chosen_times_of_finite_avoidance T A hunit hx havoid

/-- Exact frozen generic calibrated-equality target. -/
theorem avoidingTransitCalibrationTarget_holds : avoidingTransitCalibrationTarget T := by
  intro A hunit x havoid
  exact calibrated_eq_of_finite_avoidance T A hunit havoid

#print axioms chosen_times_of_finite_avoidance
#print axioms calibrated_eq_of_finite_avoidance
end Poincare4D.NativeAvoidingTransit
