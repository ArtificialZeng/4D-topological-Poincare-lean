import ParentPortCollarCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualParentPortCollar

/-- The whole original parent attaching solid torus has this actual inward collar. -/
theorem actualParentPortCollarTarget_holds : actualParentPortCollarTarget := by
  intro n m sign k
  exact ⟨parentCollar sign m k,isClosedEmbedding_parentCollar sign m k,
    parentCollar_zero sign m k,isOpen_parentCollar_strip sign m k,fun _ _=>rfl⟩

#print axioms actualParentPortCollarTarget_holds
end Poincare4D.ActualParentPortCollar
