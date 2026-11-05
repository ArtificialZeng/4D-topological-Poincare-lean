import AllStrataLocalTwoPairCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualAllStrataLocalTwoPair
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut HCCommonEndCutContract
open ActualOriginalTwoCoreRelativeRead
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

/-- ALL original interior, bottom, and top local pairs, retaining empty and
mixed index families and the exact frozen canonical source-core pair maps. -/
theorem actual_all_strata_local_two_pair : allStrataLocalTwoPairTarget :=
  allStrataLocalTwoPairTarget_holds

/-- Entire unchanged frozen raw with every original geometry input retained. -/
theorem actual_all_strata_local_two_pair_literal :
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    (U : Opens P) (g : CappedCylinder (U:Set P) → ℝ)
    (f₀ : P → ℝ) (f₁ : U → ℝ) (u v : ℝ)
    (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) (j : Index F c),
    (cellDegree F c j≠2 → Subsingleton (integralRelativeHomology 2 (cellFace F c j))) ∧
    ∀ hj : cellDegree F c j=2,
      Function.Bijective (integralRelativeHomologyMap 2
        (allCellCore2 F c j hj) (allCellCore2_maps F c j hj)) := actual_all_strata_local_two_pair

#print axioms actual_all_strata_local_two_pair
#print axioms actual_all_strata_local_two_pair_literal
end Poincare4D.ActualAllStrataLocalTwoPair
