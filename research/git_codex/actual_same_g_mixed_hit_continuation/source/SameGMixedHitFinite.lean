import SameGMixedHitLocal
import SameGMixedHitFamily
import SameGMixedHitMask
import SameGMixedHitCompact

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualSameGMixedHitContinuation
open ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualOriginalFiniteMixedPlumbing
open ActualDoublePointNormalForm ActualOriginalMixedTransversality

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Internal finite assembly only. The final original producer must discharge
this local premise using the actual SAME-G local branch theorem. -/
def finiteMixedContinuationAssemblyTarget : Prop :=
  sameGMixedLocalBranchTarget (X := X) →
    sameGMixedHitContinuationTarget (X := X)

#print axioms finiteMixedContinuationAssemblyTarget
end Poincare4D.ActualSameGMixedHitContinuation
