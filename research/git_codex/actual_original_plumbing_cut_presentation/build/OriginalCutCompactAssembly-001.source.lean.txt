import OriginalCutConsumers
import GlobalPlumbingConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPlumbingCutPresentation
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

open ActualGlobalPlumbingCompatibility
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

open ActualPlumbingCollisionClassification DifferentialGeometry.Topology
variable {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}

theorem compact_local_pieces (G : CompatiblePlumbingData d S P) (hS : IsCompact S) (a r : ℝ) :
    CompactSpace (LocalPieces G a r) := by
  letI := P.representatives_finite.fintype
  letI : ∀ i : P.representatives,CompactSpace (LocalDomain G i a r) := fun i=>compact_local_domain G hS i a r
  letI : ∀ i : P.representatives,CompactSpace (LocalPiece G i a r) := fun i=>inferInstance
  infer_instance

theorem compact_actual_adjunction (G : CompatiblePlumbingData d S P) (hS : IsCompact S)
    {a : ℝ} (r : ℝ) (ha : CutRadius G a) : CompactSpace (ActualCutAdjunction G r ha) := by
  letI := compact_local_pieces G hS a r
  letI := compact_outside G hS a r
  exact (isQuotientMap_adjunctionMk (localPort G ha) (outsidePort G (r:=r) ha)).surjective.compactSpace
    (continuous_adjunctionMk _ _)

end Poincare4D.ActualPlumbingCutPresentation
