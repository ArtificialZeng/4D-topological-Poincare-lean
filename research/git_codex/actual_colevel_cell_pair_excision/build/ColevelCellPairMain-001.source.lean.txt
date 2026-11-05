import ColevelCellPairCore

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualColevelCellPairExcision
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

/-- Frozen R1, with the literal ALL-strata inclusion sum and no successful
collar, open-lower, excision, basis or nonempty-index premise. -/
theorem actual_colevel_cell_sum : colevelCellSumTarget := colevelCellSumTarget_holds

theorem actual_colevel_cell_pair_excision : colevelCellSumTarget := actual_colevel_cell_sum

/-- Entire frozen raw interface, with every original parameter retained. -/
theorem actual_colevel_cell_sum_literal :
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P) → ℝ)
    (f₀ : P → ℝ) (f₁ : U → ℝ) (u v c ε : ℝ)
    (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N)
    (T : CutFamily F c ε) (_hg : Continuous g),
      Function.Bijective (colevelCellSum T) := actual_colevel_cell_sum

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ε : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}

/-- The produced map's value is exactly the genuine original inclusion sum. -/
theorem actual_colevel_cell_sum_value (T : CutFamily F c ε)
    (x : ∀j : Index F c,integralRelativeHomology 2 (cellFace F c j)) :
    letI := indexFintype F c
    colevelCellSum T x=∑j,integralRelativeHomologyMap 2
      (cellIntoAdjunction T j) (cellIntoAdjunction_maps T j) (x j) := rfl

#print axioms actual_colevel_cell_sum
#print axioms actual_colevel_cell_pair_excision
#print axioms actual_colevel_cell_sum_literal
#print axioms actual_colevel_cell_sum_value
end Poincare4D.ActualColevelCellPairExcision
