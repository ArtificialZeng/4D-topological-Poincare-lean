import PlacementSanityR3
import CollarEndpoint

noncomputable section
set_option autoImplicit false
open Set Metric Topology TopologicalSpace
open scoped ContinuousMap
namespace Poincare4D.LocalCollar
open PlacementContractR3 FiniteBranchingPlumbingTower GlobalSelfPlumbing ThreadingContract

/-- Supplied local coordinates after rounding, including the two physical faces.
No collar or uniform radial room is supplied. -/
structure RoundedRootChart (Q : LevelTree) (X : Type) [TopologicalSpace X]
    (positive : Set X) (mark : RootTorus Q → X) where
  chart : OpenPartialHomeomorph (FullHandle Q) X
  root_source : ∀ a, standardMark _ a ∈ chart.source
  root_value : ∀ a, chart (standardMark _ a) = mark a
  positive_coordinates : ∀ z ∈ chart.source,
    chart z ∈ positive ↔ ‖(z.2 : ℂ)‖ = normalRadius

/-- Local chart in exactly the source selected by the caller. -/
structure SourceRootChart {Q : LevelTree} {G : GeometricTower Q 5}
    (S : SourcePlacement G) where
  mark : C(RootTorus Q, S.defining.K)
  mark_eq : ∀ a, S.intoTower (mark a) = rootMark Q 5 a
  coordinates : RoundedRootChart Q S.defining.K S.defining.positiveFrontier mark

/-- Conditional local row-8 target; source/chart existence is not asserted. -/
def localCollarTarget : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 5) (S : SourcePlacement G)
    (_R : SourceRootChart S),
    ∃ cut : ℝ, ∃ C : AdmissibleCollar Q cut, Nonempty (CollarLift C S)

end Poincare4D.LocalCollar
