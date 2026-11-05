import ColevelLowerCollarCore

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualColevelLowerCollar
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ActualAllStrataCellFaceCollar
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

/-- The exact previously frozen global lower collar target. -/
theorem actual_colevel_lower_collar : colevelLowerCollarTarget := colevelLowerCollarTarget_holds

/-- Complete literal expansion of the same frozen original target. -/
theorem actual_colevel_lower_collar_literal :
∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v c ε : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (T : CutFamily F c ε),
    Continuous (adjunctionRadius T) ∧ IsOpen (lowerNeighborhood T) ∧
    range T.lowerCopy ⊆ lowerNeighborhood T ∧
    (∀j : Index F c,∀q : cellSpace F c j,
      T.cellCopy ⟨j,q⟩∈lowerNeighborhood T ↔ (1:ℝ)/2<cellRadius F c j q) ∧
    ∃H : C(unitInterval × lowerNeighborhood T,lowerNeighborhood T),
      (∀z,H (0,z)=z) ∧
      (∀(t : unitInterval) x,H (t,lowerNeighborhoodPoint T x)=lowerNeighborhoodPoint T x) ∧
      (∀z,(H (1,z)).val∈range T.lowerCopy) ∧
      (∀(t : unitInterval) (j : Index F c) (q : cellCollar F c j),
        (H (t,cellNeighborhoodPoint T j q)).val=
          T.cellCopy ⟨j,(actualCellCollarHomotopy F c j (t,q)).val⟩) := actual_colevel_lower_collar

#print axioms actual_colevel_lower_collar
#print axioms actual_colevel_lower_collar_literal
end Poincare4D.ActualColevelLowerCollar
