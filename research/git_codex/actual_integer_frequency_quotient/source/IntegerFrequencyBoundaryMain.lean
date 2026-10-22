import FrequencyBottomReading
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped Classical ContDiff
namespace Poincare4D.ActualIntegerFrequencyQuotient
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualIntegerFrequencyTwistPatch

theorem reading_e1_eq_neg_I (m : ℤ) (q : Plane) (ha : aCoeff m q=0) :
    multiReading m q ClosedBoundaryTwistPatch.e1= -Complex.I := by
  rw [reading_e1_formula,ha]
  norm_num [Complex.equivRealProdCLM_symm_apply]

theorem left_edge_reading (m : ℤ) (v : ℝ) :
    multiReading m (0,v) ClosedBoundaryTwistPatch.e1= -Complex.I := by
  apply reading_e1_eq_neg_I
  rw [a_formula]
  simp [angle_m,flatTime_left (by norm_num : (0:ℝ)≤1/4)]

theorem right_edge_reading (m : ℤ) (v : ℝ) :
    multiReading m (1,v) ClosedBoundaryTwistPatch.e1= -Complex.I := by
  apply reading_e1_eq_neg_I
  rw [a_formula]
  simp [angle_m,flatTime_right (by norm_num : (3/4:ℝ)≤1),(integer_phase m).1]

theorem amplitude_deriv_two : deriv amplitude (2:ℝ)=0 := by
  have he : amplitude =ᶠ[𝓝 (2:ℝ)] (fun _ : ℝ=>(0:ℝ)) := by
    filter_upwards [eventually_gt_nhds (by norm_num : (1:ℝ)<2)] with v hv
    exact amplitude_high hv.le
  simpa using he.deriv_eq

theorem top_edge_reading (m : ℤ) (u : ℝ) :
    multiReading m (u,2) ClosedBoundaryTwistPatch.e1= -Complex.I := by
  apply reading_e1_eq_neg_I
  rw [a_formula]
  simp [amplitude_deriv_two]

theorem all_frontier_nonzero (m : ℤ) : ∀ q∈frontier rectangle,
    multiReading m q ClosedBoundaryTwistPatch.e1≠0 := by
  rintro ⟨u,v⟩ hq
  have hc : IsClosed rectangle := isClosed_Icc.prod isClosed_Icc
  have hm := hc.frontier_subset hq
  by_cases hu0 : u=0
  · subst u;rw [left_edge_reading];exact neg_ne_zero.mpr Complex.I_ne_zero
  by_cases hu1 : u=1
  · subst u;rw [right_edge_reading];exact neg_ne_zero.mpr Complex.I_ne_zero
  by_cases hv0 : v=0
  · subst v;rw [bottom_reading_formula];exact bottom_reading_nonzero m u
  by_cases hv2 : v=2
  · subst v;rw [top_edge_reading];exact neg_ne_zero.mpr Complex.I_ne_zero
  have ho : IsOpen (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 2) := isOpen_Ioo.prod isOpen_Ioo
  have hi : (u,v)∈Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 2 :=
    ⟨⟨lt_of_le_of_ne hm.1.1 (Ne.symm hu0),lt_of_le_of_ne hm.1.2 hu1⟩,
      ⟨lt_of_le_of_ne hm.2.1 (Ne.symm hv0),lt_of_le_of_ne hm.2.2 hv2⟩⟩
  have hsub : Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 2⊆rectangle :=
    fun _ h=>⟨⟨h.1.1.le,h.1.2.le⟩,⟨h.2.1.le,h.2.2.le⟩⟩
  exact (hq.2 (mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (ho.mem_nhds hi) hsub))).elim

theorem integerFrequencyBoundaryTarget_holds : integerFrequencyBoundaryTarget := by
  intro m
  exact ⟨fun u=>⟨bottom_denominator_pos m u,bottom_reading_formula m u,bottom_reading_nonzero m u⟩,
    fun v _=>⟨left_edge_reading m v,right_edge_reading m v⟩,
    fun u _=>top_edge_reading m u,all_frontier_nonzero m⟩

theorem integerFrequencyFullQuotientTarget_holds : integerFrequencyFullQuotientTarget :=
  ⟨integerFrequencyQuotientTarget_holds,integerFrequencyBoundaryTarget_holds⟩
end Poincare4D.ActualIntegerFrequencyQuotient
