import AllStrataCellFaceCollarCore

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualAllStrataCellFaceCollar
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open HCCommonEndCutContract
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

/-- Actual SAME-cell open attaching-face collar, every original parameter retained. -/
theorem actual_all_strata_cell_face_collar : actualCellFaceCollarTarget :=
  actualCellFaceCollarTarget_holds

theorem actual_all_strata_cell_face_collar_literal :
∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v c : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (j : Index F c),
    IsOpen {q : cellSpace F c j | (1:ℝ)/2 < cellRadius F c j q} ∧
    (∀q : cellSpace F c j,onFace F c j q→(1:ℝ)/2 < cellRadius F c j q) ∧
    ∃H : C(unitInterval × cellCollar F c j,cellCollar F c j),
      (∀q,H (0,q)=q) ∧
      (∀q,onFace F c j (H (1,q)).val) ∧
      (∀(t : unitInterval) q,onFace F c j q.val→H (t,q)=q) ∧
      (∀(t : unitInterval) q,cellCollarFormula F c j (t:ℝ) q.val (H (t,q)).val) ∧
      (∀(t : unitInterval) q,cellRadius F c j (H (t,q)).val=
        (1-(t:ℝ))*cellRadius F c j q.val+(t:ℝ)) :=
  actual_all_strata_cell_face_collar

#print axioms actual_all_strata_cell_face_collar
#print axioms actual_all_strata_cell_face_collar_literal
end Poincare4D.ActualAllStrataCellFaceCollar
