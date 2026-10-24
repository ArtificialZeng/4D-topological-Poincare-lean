import RadiusCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualC3CornerRadiusHomeomorph

theorem radiusHomeomorphTarget_holds : radiusHomeomorphTarget := by
  exact ⟨radiusSource_isOpen, radiusTarget_isOpen,
    ⟨_, radiusSource_witness⟩, ⟨_, radiusTarget_witness⟩,
    radiusHomeomorph, radiusHomeomorph_apply, radiusHomeomorph_symm_apply⟩

theorem radiusHomeomorph_exact : radiusHomeomorphTarget :=
  radiusHomeomorphRawConsumer radiusHomeomorphTarget_holds

end Poincare4D.ActualC3CornerRadiusHomeomorph

#print axioms Poincare4D.ActualC3CornerRadiusHomeomorph.radiusHomeomorph
#print axioms Poincare4D.ActualC3CornerRadiusHomeomorph.radiusHomeomorphTarget_holds
#print axioms Poincare4D.ActualC3CornerRadiusHomeomorph.radiusHomeomorph_exact
