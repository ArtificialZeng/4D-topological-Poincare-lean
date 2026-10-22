import FrequencyIncidence
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ActualIntegerFrequencyTwistPatch
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch

theorem sine_integer_level (m : ℤ) {u : ℝ} (hs : Real.sin (angle_m m u)=1) :
    ∃ k : ℤ, k∈Icc (-|m|-1) (|m|+1) ∧ (m:ℝ)*flatTime u=(k:ℝ)+1/4 := by
  have hc : Real.cos (angle_m m u-Real.pi/2)=1 := by rw [Real.cos_sub_pi_div_two,hs]
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp hc
  have he : (m:ℝ)*flatTime u=(k:ℝ)+1/4 := by
    have hh : 2*Real.pi*((m:ℝ)*flatTime u-(k:ℝ)-1/4)=0 := by
      dsimp [angle_m] at hk
      nlinarith [hk]
    have hz := (mul_eq_zero.mp hh).resolve_left (mul_ne_zero (by norm_num) Real.pi_ne_zero)
    linarith
  have hb := flatTime_bounds u
  have hab : |(m:ℝ)*flatTime u|≤|(m:ℝ)| := by
    rw [abs_mul,abs_of_nonneg hb.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hb.2
  have ha := abs_le.mp hab
  have hl : ((-|m|-1 : ℤ):ℝ) ≤ (k:ℝ) := by
    simp only [Int.cast_sub,Int.cast_neg,Int.cast_one,Int.cast_abs]
    linarith [ha.1]
  have hr : (k:ℝ) ≤ ((|m|+1 : ℤ):ℝ) := by
    simp only [Int.cast_add,Int.cast_one,Int.cast_abs]
    linarith [ha.2]
  refine ⟨k,⟨?_,?_⟩,he⟩
  · exact_mod_cast hl
  · exact_mod_cast hr

theorem added_source_zero : addedSource 0=∅ := by
  rw [added_source_eq]
  ext q
  simp [angle_m]

theorem added_source_finite (m : ℤ) : (addedSource m).Finite := by
  by_cases hm0 : m=0
  · subst m; rw [added_source_zero]; exact finite_empty
  have hm : (m:ℝ)≠0 := by exact_mod_cast hm0
  let K : Set ℤ := Icc (-|m|-1) (|m|+1)
  let fiber : ℤ→Set ℝ := fun k =>
    {u | u∈Icc (1/4:ℝ) (3/4) ∧ (m:ℝ)*flatTime u=(k:ℝ)+1/4}
  have hfinite : ∀ k : ℤ, (fiber k).Finite := by
    intro k
    apply Set.Subsingleton.finite
    intro u hu v hv
    apply flatTime_strict.injOn hu.1 hv.1
    apply mul_left_cancel₀ hm
    exact hu.2.trans hv.2.symm
  have hU : (⋃ k∈K, fiber k).Finite := (finite_Icc _ _).biUnion (fun k _ => hfinite k)
  apply (hU.image (fun u : ℝ => (u,(1/2:ℝ)))).subset
  intro q hq
  have h := hq
  rw [added_source_eq] at h
  obtain ⟨hrect,hv,hs⟩ := h
  have hclock := sine_one_frequency_and_clock m hs
  obtain ⟨k,hk,he⟩ := sine_integer_level m hs
  refine ⟨q.1,?_,?_⟩
  · apply mem_iUnion.mpr
    refine ⟨k,mem_iUnion.mpr ⟨hk,?_⟩⟩
    exact ⟨⟨hclock.2.1.le,hclock.2.2.1.le⟩,he⟩
  · exact Prod.ext rfl hv.symm
#print axioms sine_integer_level
#print axioms added_source_zero
#print axioms added_source_finite
end Poincare4D.ActualIntegerFrequencyTwistPatch
