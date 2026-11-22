import R11FTwistedPerimeter

noncomputable section

namespace Poincare4D.R11F

open Set Metric Topology TopologicalSpace ReferenceWhitneyIsotopy
open scoped ContinuousMap unitInterval

abbrev NativeReferenceLevel := ℂ × ℂ

def fixedReferenceReturn : C(disk (1/2 : ℝ) × disk (1/2 : ℝ),NativeReferenceLevel) :=
  ⟨fun x => (x.1.val,x.2.val),continuous_subtype_val.prodMap continuous_subtype_val⟩

def fixedReferenceDisk : C(disk (2*(1/2 : ℝ)),NativeReferenceLevel) :=
  ⟨fun z => (z.val,0),continuous_subtype_val.prodMk continuous_const⟩

def referenceNativeFrame : OpenPartialHomeomorph NativeReferenceLevel NativeReferenceLevel :=
  OpenPartialHomeomorph.refl _

/-- Product flow box between two copies of the same transverse level. -/
def referenceNativeBox : OpenPartialHomeomorph (ℝ × NativeReferenceLevel) (ℝ × NativeReferenceLevel) :=
  OpenPartialHomeomorph.refl _

def referenceNativeFlow (t : ℝ) (x : ℝ × NativeReferenceLevel) : ℝ × NativeReferenceLevel :=
  (x.1+t,x.2)

def referenceTerminal : NativeReferenceLevel ≃ₜ NativeReferenceLevel := Homeomorph.refl _

/-- Full source coverage, same-track translation, and return of all
marked normal coordinates. These are the fixed local observations of the
H4 chart and tube, common to both boundary prescriptions below. -/
theorem native_reference_transport_reads :
    (∀ (t : ℝ) (x : NativeReferenceLevel),
      (t,x) ∈ referenceNativeBox.source ∧
        referenceNativeBox (t,x) = referenceNativeFlow t (0,x)) ∧
    (∀ x : NativeReferenceLevel,
      (referenceNativeBox (1,x)).2 = referenceTerminal x) ∧
    (∀ x : NativeReferenceLevel, x ∈ referenceNativeFrame.source ∧
      referenceTerminal (referenceNativeFrame x) = referenceNativeFrame x) ∧
    ∀ z : disk (1/2 : ℝ) × disk (1/2 : ℝ),
      fixedReferenceReturn z = referenceNativeFrame (z.1.val,z.2.val) := by
  refine ⟨?_,fun _ => rfl,fun _ => ⟨mem_univ _,rfl⟩,fun _ => rfl⟩
  intro t x
  exact ⟨mem_univ _,Prod.ext (zero_add t).symm rfl⟩

private abbrev R : ℝ := 1/2

private theorem radius_positive : 0 < R := by norm_num [R]

private theorem probe_at_radius_nonzero : normalProbe R ≠ 0 := by
  norm_num [normalProbe,R]

private def refSheets (M : FittedAmbientModel) (A : Set Standard) : Set NativeReferenceLevel :=
  M.localModel.marked.param ⁻¹' A

private def untwistedOuter (M : FittedAmbientModel) :
    OuterWhitneyRay R R fixedReferenceDisk (refSheets M modelD) (refSheets M modelA) where
  reference := M.localModel.marked.param.toOpenPartialHomeomorph
  collar := M.localModel.marked.param.symm.toOpenPartialHomeomorph
  center_domain _ := ⟨mem_univ _,mem_univ _⟩
  center_read z := M.localModel.marked.param.symm_apply_apply (2*z.val,0)
  sample_domain _ := ⟨mem_univ _,mem_univ _⟩
  sample_normal z := M.localModel.marked.normal_read (2*z.val) (normalProbe R)
  d_read x _ := by
    change (M.localModel.marked.param (M.localModel.marked.param.symm x) ∈ modelD ↔ x ∈ modelD)
    rw [M.localModel.marked.param.apply_symm_apply]
  a_read x _ := by
    change (M.localModel.marked.param (M.localModel.marked.param.symm x) ∈ modelA ↔ x ∈ modelA)
    rw [M.localModel.marked.param.apply_symm_apply]

private theorem untwistedOuter_sample (M : FittedAmbientModel) (z : GaugeCircle R) :
    (untwistedOuter M).sample z = (2*z.val,normalProbe R) :=
  M.localModel.marked.param.symm_apply_apply _

private def untwistedMeasure (M : FittedAmbientModel) :
    RelativePhaseRead R R fixedReferenceReturn fixedReferenceDisk
      (refSheets M modelD) (refSheets M modelA) where
  radius_pos := radius_positive
  outer := untwistedOuter M
  tube := referenceNativeFrame
  center_read _ := ⟨mem_univ _,rfl⟩
  seam_in _ := mem_univ _
  outer_in _ := mem_univ _
  seam_base _ := rfl
  seam_nonzero _ := probe_at_radius_nonzero
  outer_base z := congrArg Prod.fst (untwistedOuter_sample M z)
  outer_nonzero z := by
    change ((untwistedOuter M).sample z).2 ≠ 0
    rw [untwistedOuter_sample]
    exact probe_at_radius_nonzero

private theorem untwistedDefect (M : FittedAmbientModel) :
    (untwistedMeasure M).defect radius_positive = 0 := by
  have he : (untwistedMeasure M).outerGauge = (untwistedMeasure M).seamGauge := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    change ((untwistedOuter M).sample z).2 / ((‖((untwistedOuter M).sample z).2‖ : ℝ) : ℂ) =
      normalProbe R / ((‖normalProbe R‖ : ℝ) : ℂ)
    rw [untwistedOuter_sample]
  unfold RelativePhaseRead.defect
  rw [he,sub_self]

/-- The literal compact return, glued disk, full native chart, and fixed
product flow-box transcript support both possible framing outcomes. The
sheet prescription at the rim is additional information. -/
theorem same_native_return_two_defects :
    ∃ D₀ A₀ D₁ A₁ : Set NativeReferenceLevel,
      ∃ K₀ : RelativePhaseRead R R fixedReferenceReturn fixedReferenceDisk D₀ A₀,
      ∃ K₁ : RelativePhaseRead R R fixedReferenceReturn fixedReferenceDisk D₁ A₁,
        K₀.defect radius_positive = 0 ∧ K₁.defect radius_positive ≠ 0 ∧
        ∀ z : disk (2*R), fixedReferenceDisk z ∈ D₁ ∪ A₁ ↔ z.val ∈ sphere (0:ℂ) (2*R) := by
  obtain ⟨M⟩ := fittedAmbientModel_nonempty
  obtain ⟨D,A,K,hK,hcontact⟩ := measured_twist_nonzero
  exact ⟨_,_,D,A,untwistedMeasure M,K,untwistedDefect M,hK,hcontact⟩

theorem no_defect_from_fixed_native_return :
    ¬ ∃ n : ℤ, ∀ D A : Set NativeReferenceLevel,
      ∀ K : RelativePhaseRead R R fixedReferenceReturn fixedReferenceDisk D A,
        K.defect radius_positive = n := by
  rintro ⟨n,hn⟩
  obtain ⟨D₀,A₀,D₁,A₁,K₀,K₁,h₀,h₁,_⟩ := same_native_return_two_defects
  have hzero : n = 0 := (hn D₀ A₀ K₀).symm.trans h₀
  exact h₁ ((hn D₁ A₁ K₁).trans hzero)

end Poincare4D.R11F
