import RGCConsumerTheorems

set_option autoImplicit false
open Set Topology

namespace Poincare4D.R10F.R42

theorem componentLabel_eq_iff {X : Type} [TopologicalSpace X] {x y : X} :
    ConnectedComponents.mk x = ConnectedComponents.mk y ↔ y ∈ connectedComponent x := by
  constructor
  · intro h
    have hh := Quotient.exact h
    first
    | exact hh
    | have e : connectedComponent x = connectedComponent y := hh
      rw [e]
      exact mem_connectedComponent
    | have e := connectedComponent_eq hh
      rw [← e]
      exact mem_connectedComponent
  · intro h
    apply Quotient.sound
    first
    | exact connectedComponent_eq h
    | exact h
    | have e := connectedComponent_eq h
      rw [← e]
      exact mem_connectedComponent

end Poincare4D.R10F.R42
