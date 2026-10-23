import ClosedSheetTarget

noncomputable section
set_option autoImplicit false
open Set Function
namespace Poincare4D.ActualNativeClosedSheetLocalization
variable {N X E : Type*} [TopologicalSpace N] [TopologicalSpace X] [TopologicalSpace E]

@[simp] theorem localSheet_coe (f : C(N, X)) (e : OpenPartialHomeomorph E X)
    (x : f ⁻¹' e.target) : (localSheet f e x).val = e.symm (f x.val) := rfl

theorem continuous_localSheet (f : C(N, X)) (e : OpenPartialHomeomorph E X) :
    Continuous (localSheet f e) :=
  e.toHomeomorphSourceTarget.symm.continuous.comp f.continuous.restrictPreimage

/-- Closedness is obtained by restriction at the target and a homeomorphism.
The domain subtype need not be compact or closed in N. -/
theorem isClosedMap_localSheet_of_isClosedMap (f : C(N, X))
    (e : OpenPartialHomeomorph E X) (hf : IsClosedMap f) :
    IsClosedMap (localSheet f e) :=
  e.toHomeomorphSourceTarget.symm.isClosedMap.comp (hf.restrictPreimage e.target)

theorem isClosedMap_localSheet [CompactSpace N] [T2Space X]
    (f : C(N, X)) (e : OpenPartialHomeomorph E X) :
    IsClosedMap (localSheet f e) :=
  isClosedMap_localSheet_of_isClosedMap f e f.continuous.isClosedMap

theorem localSheet_eq_iff (f : C(N, X)) (e : OpenPartialHomeomorph E X)
    (x : f ⁻¹' e.target) (z : e.source) :
    localSheet f e x = z ↔ f x.val = e z.val := by
  constructor
  · intro h
    have h' := congrArg (fun y : e.source => e y.val) h
    change e (e.symm (f x.val)) = e z.val at h'
    exact (e.right_inv x.property).symm.trans h'
  · intro h
    apply Subtype.ext
    change e.symm (f x.val) = z.val
    rw [h, e.left_inv z.property]

/-- Every original point over the chart target is accounted for, including points
outside any previously selected local source chart. -/
theorem mem_range_localSheet_iff (f : C(N, X)) (e : OpenPartialHomeomorph E X)
    (z : e.source) : z ∈ range (localSheet f e) ↔ e z.val ∈ range f := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x.val, (localSheet_eq_iff f e x z).mp hx⟩
  · rintro ⟨x, hx⟩
    have hxt : f x ∈ e.target := hx.symm ▸ e.map_source z.property
    exact ⟨⟨x, hxt⟩, (localSheet_eq_iff f e ⟨x, hxt⟩ z).mpr hx⟩

theorem image_original_fiber (f : C(N, X)) (e : OpenPartialHomeomorph E X)
    (z : e.source) :
    (fun x : f ⁻¹' e.target => x.val) '' (localSheet f e ⁻¹' {z}) =
      f ⁻¹' {e z.val} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (localSheet_eq_iff f e y z).mp hy
  · intro hx
    have hxt : f x ∈ e.target := hx.symm ▸ e.map_source z.property
    exact ⟨⟨x, hxt⟩, (localSheet_eq_iff f e ⟨x, hxt⟩ z).mpr hx, rfl⟩

/-- The exact raw specification is discharged without adding a premise. -/
theorem nativeClosedSheetLocalizationTarget_holds : nativeClosedSheetLocalizationTarget := by
  intro N X E _ _ _ _ _ f e
  exact ⟨continuous_localSheet f e, isClosedMap_localSheet f e,
    localSheet_eq_iff f e, mem_range_localSheet_iff f e, image_original_fiber f e⟩

end Poincare4D.ActualNativeClosedSheetLocalization
