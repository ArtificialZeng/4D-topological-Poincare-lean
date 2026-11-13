import H1ASuppliers
import HMNeatR21
import HMRetract2
import HGMain
import H1HandleReduceR21

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The frozen normal-form target is the remaining input to HA0 r2.1. -/
theorem handleModelExistsTargetR21_of_normalForm (hnormal : handleNormalFormTarget U) :
    handleModelExistsTargetR21 U :=
  handleModelExistsTargetR21_of_split handleCollarTarget_holds
    handleTubularTarget_holds_unconditional hnormal

/-- The accepted HA1, HA2a and HA2b discharge the attaching-handle reduction. -/
theorem handleNeatTargetR2_attach_of_normalForm (hnormal : handleNormalFormTarget U) :
    handleNeatTargetR2 U .attach :=
  handleNeatTargetR2_attach_of_splitR21 (handleModelExistsTargetR21_of_normalForm hnormal)
    (handleNeatModelTargetR21_holds U) HM.modelRetractTarget_holds handleGlueTarget_holds

/-- Both modes follow from the existing attachment-to-subtraction reduction. -/
theorem handleNeatTargetR2_of_normalForm (hnormal : handleNormalFormTarget U) :
    ∀ mode, handleNeatTargetR2 U mode :=
  handleNeatTargetR2_of_attach (handleNeatTargetR2_attach_of_normalForm hnormal)

#print axioms handleModelExistsTargetR21_of_normalForm
#print axioms handleNeatTargetR2_attach_of_normalForm
#print axioms handleNeatTargetR2_of_normalForm

end Poincare4D.H1.Handle
