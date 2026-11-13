import H3SanityR3
import OneChunkTarget
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H3.RevH3R3
open Poincare4D.H2R5 (BlueprintCore BlueprintR21)
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
#check @H2R5PortH6.ExchangedChunk.kept
#check @H2R5PortH6.ExchangedChunk.twoIndex
#check @H2R5PortH6.ExchangedChunk.presentation
#check @H2R5PortH6.movedAscending
#check @Section10H6.ExchangedChunk.kept
#check Finsupp.sum_single_index
#check Finsupp.sum_eq_zero
#check Finsupp.sum_apply
end Poincare4D.H3.RevH3R3
