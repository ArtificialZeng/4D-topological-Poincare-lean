import FixedPhysicalEndExtension

noncomputable section
set_option autoImplicit false
open Set Function Topology
namespace Poincare4D.ActualLevelIsotopySlabExtension
open RegularCollarAttachment DifferentialGeometry.Topology.Morse
open ProperCobordism

namespace SublevelIsotopyExtension
variable {X : Type} [TopologicalSpace X] {g : X→ℝ} {a b : ℝ}
  {I : CompactLevelIsotopy (level g b)} (E : SublevelIsotopyExtension g a b I)

/-- The literal upper-level inverse is exactly the inverse of the SAME
original endpoint isotopy, with no new endpoint choice. -/
theorem inverse_upper (x : level g b) :
    E.homeo.symm ⟨x.val,x.property.le⟩=
      ⟨((I.maps 1).symm x).val,((I.maps 1).symm x).property.le⟩ := by
  apply E.homeo.injective
  rw [Homeomorph.apply_symm_apply,E.upper,Homeomorph.apply_symm_apply]

end SublevelIsotopyExtension

namespace NativeSublevelIsotopyExtension
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : TopologicalSpace.Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
  {I : CompactLevelIsotopy (level g b)} (E : NativeSublevelIsotopyExtension U g a b I)

omit [ChartedSpace Euclidean4 P] in
/-- BOTH inverse physical traces follow from actual forward trace preservation
and the genuine inverse law; no second extension is selected. -/
theorem inverse_bottom_iff (z : SublevelSpace g b) :
    (E.homeo.symm z).val∈range (bottom (U:Set P))↔z.val∈range (bottom (U:Set P)) := by
  have h := E.bottom_iff (E.homeo.symm z)
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

omit [ChartedSpace Euclidean4 P] in
theorem inverse_top_iff (z : SublevelSpace g b) :
    (E.homeo.symm z).val∈range (top (U:Set P))↔z.val∈range (top (U:Set P)) := by
  have h := E.top_iff (E.homeo.symm z)
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

end NativeSublevelIsotopyExtension
end Poincare4D.ActualLevelIsotopySlabExtension
