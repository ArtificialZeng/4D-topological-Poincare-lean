import ColevelAssemblyDiagram
import ColevelReadCoordinates
import ColevelCellPairMain

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualColevelTwoBasis
open DifferentialGeometry.Topology
open ProperCobordism ProperJointHandles AllStrataCommonCut
open ActualJointRoundingContract ActualOriginalCommonDeepPair
open ActualOriginalCellularReadNormalization ActualOriginalTwoCoreRelativeRead
open ActualColevelCellPairExcision
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

/-- Genuine actual finite cell excision removes the last algebraic assembly
input; the SAME actual upper cores and fixed normalized source remain. -/
theorem colevelTwoBasisTarget_holds : colevelTwoBasisTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v c ρ N F A a C
  refine ⟨colevelBasisMap_bijective_of_actual_cell_sum F A a ?_,?_⟩
  · exact actual_colevel_cell_pair_excision P U g f₀ f₁ u v c ρ N F A.cut C.smooth.continuous
  · intro p h₂ x
    exact actual_read_basis_coordinates F A a C p h₂ x

#print axioms colevelTwoBasisTarget_holds
end Poincare4D.ActualColevelTwoBasis
