import FrequencyEmbedding
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ActualIntegerFrequencyTwistPatch
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch

theorem integer_phase (m : ℤ) : Real.sin (2*Real.pi*(m:ℝ))=0 ∧ Real.cos (2*Real.pi*(m:ℝ))=1 := by
  have he : 2*Real.pi*(m:ℝ)=(m:ℝ)*(2*Real.pi) := by ring
  rw [he]
  exact ⟨by simpa using Real.sin_add_int_mul_two_pi (0:ℝ) m,Real.cos_int_mul_two_pi m⟩

theorem multi_fixed_germs (m : ℤ) :
    EqOn (multiPatch m) straightBaseline {q | q.1<1/4 ∨ 3/4<q.1 ∨ 1<q.2} := by
  intro q h
  rcases h with h|h|h
  · have ht := flatTime_left h.le
    ext i
    fin_cases i <;> simp [multiPatch,straightBaseline,angle_m,ht]
  · have ht := flatTime_right h.le
    have hs := integer_phase m
    ext i
    fin_cases i <;> simp [multiPatch,straightBaseline,angle_m,ht,hs.1,hs.2]
  · have hp := amplitude_high h.le
    ext i
    fin_cases i <;> simp [multiPatch,straightBaseline,hp]

theorem multi_relative_support (m : ℤ) (q : Plane) (hv : 0≤q.2)
    (hne : multiPatch m q≠straightBaseline q) : q∈supportContainer := by
  have hu : ¬q.1<1/4 := fun h=>hne (multi_fixed_germs m (Or.inl h))
  have hu1 : ¬3/4<q.1 := fun h=>hne (multi_fixed_germs m (Or.inr (Or.inl h)))
  have hv1 : ¬1<q.2 := fun h=>hne (multi_fixed_germs m (Or.inr (Or.inr h)))
  exact ⟨⟨le_of_not_gt hu,le_of_not_gt hu1⟩,⟨hv,le_of_not_gt hv1⟩⟩

theorem multi_bottom (m : ℤ) (u : ℝ) : multiPatch m (u,0)=![u,0,0,0] := by
  simp [multiPatch,amplitude_low (by norm_num : (0:ℝ)≤1/2)]

theorem multi_bottom_tangent (m : ℤ) (u a : ℝ) :
    fderiv ℝ (multiPatch m) (u,0) (a,0)=![a,0,0,0] := by
  rw [multi_fderiv]
  ext i
  fin_cases i <;> simp [amplitude_low (by norm_num : (0:ℝ)≤1/2)]

theorem multi_bottom_inward (m : ℤ) (u : ℝ) : fderiv ℝ (multiPatch m) (u,0) (0,1)=
    ![0,Real.sin (angle_m m u),Real.cos (angle_m m u),-Real.sin (angle_m m u)/2] := by
  rw [multi_fderiv]
  ext i
  fin_cases i <;> simp [amplitude_low (by norm_num : (0:ℝ)≤1/2),amplitude_deriv_low (by norm_num : (0:ℝ)<1/2)]

theorem multi_rectangle_embedding (m : ℤ) : IsEmbedding (fun q : rectangle => multiPatch m q) := by
  have hc : IsCompact rectangle := isCompact_Icc.prod isCompact_Icc
  have : CompactSpace rectangle := isCompact_iff_compactSpace.mp hc
  exact (((multi_smooth m).continuous.comp continuous_subtype_val).isClosedEmbedding (by
    intro q r h
    apply Subtype.ext
    exact multi_injOn m q.property.2.1 r.property.2.1 h)).isEmbedding

theorem integerFrequencyGeometryTarget_holds : integerFrequencyGeometryTarget := by
  refine ⟨?_,?_,?_⟩
  · funext q i
    fin_cases i <;> simp [multiPatch,angle_m,straightBaseline]
  · funext q i
    fin_cases i <;> simp [multiPatch,angle_m,completePatch,angle]
  · intro m
    exact ⟨multi_smooth m,multi_derivative_injective m,multi_injOn m,multi_fixed_germs m,
      multi_relative_support m,multi_bottom m,multi_bottom_tangent m,multi_bottom_inward m,
      multi_rectangle_embedding m⟩
#print axioms integerFrequencyGeometryTarget_holds
end Poincare4D.ActualIntegerFrequencyTwistPatch
