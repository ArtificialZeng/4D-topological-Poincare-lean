import LocalCollarTarget

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.LocalCollar
open PlacementContractR3 FiniteBranchingPlumbingTower GlobalSelfPlumbing

/-- Honest model instance: identity coordinates, with the actual normal face. -/
def standardRootChart (Q : LevelTree) :
    RoundedRootChart Q (FullHandle Q) {z | ‖(z.2 : ℂ)‖ = normalRadius}
      (standardMark (CoreCassonTarget.rootKinks Q)) where
  chart := OpenPartialHomeomorph.refl _
  root_source := fun _ => mem_univ _
  root_value := fun _ => rfl
  positive_coordinates := fun _ _ => Iff.rfl

theorem standardRootChart_inhabited (Q : LevelTree) :
    Nonempty (RoundedRootChart Q (FullHandle Q) {z | ‖(z.2 : ℂ)‖ = normalRadius}
      (standardMark (CoreCassonTarget.rootKinks Q))) :=
  ⟨standardRootChart Q⟩

end Poincare4D.LocalCollar
