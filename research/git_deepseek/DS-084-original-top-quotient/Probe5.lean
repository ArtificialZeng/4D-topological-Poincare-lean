import TopBoundaryData

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualAllStrataPairPasting
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open Poincare4D.ProperCobordism Poincare4D.ProperJointHandles
open Poincare4D.AllStrataCommonCut Poincare4D.ActualJointRoundingContract
open Poincare4D.HCCommonEndCutContract

variable {P : Type} [TopologicalSpace P] [ChartedSpace Poincare4D.Euclidean4 P]
  [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] [T2Space P]
attribute [local instance] Poincare4D.CappedBoundary.cappedChartedSpace
  Poincare4D.CappedBoundary.isManifold_capped TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η ρ : ℝ}
  {N : Set (CappedCylinder (U : Set P))}
  {F : JointFamily U g f₀ f₁ u v N}
variable (T : CutFamily F c η)

#check (originalTopEndHomeomorph (U:=U)).subtype
  (p := fun y : U => y ∈ topBoundaryLower (T:=T) ∪ range (topBoundaryCellMap (T:=T)))
  (q := fun w : Set.range (ProperCobordism.top (U:Set P)) =>
    g w.val ≤ c-T.δ ∨ w.val ∈ range (fun q : TopBoundaryCells (F:=F) (c:=c) =>
      T.allCellMap (topBoundaryCellInclusion (T:=T) q)))

#check subtypeInterHomeomorph
  (fun w : CappedCylinder (U:Set P) => w ∈ Set.range (ProperCobordism.top (U:Set P)))
  (fun w => g w ≤ c-T.δ ∨ w ∈ range (fun q : TopBoundaryCells (F:=F) (c:=c) =>
    T.allCellMap (topBoundaryCellInclusion (T:=T) q)))

end Poincare4D.ActualAllStrataPairPasting
