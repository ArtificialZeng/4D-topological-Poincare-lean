import HNFCFinal
import H1HandleReduceR21
import H1I1Target
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
/-- All five improvements, conditional only on the four geometry leaves and Q4. -/
theorem improveTargets_of_geometry (R : OriginalRealization U) :
    i2GeometryW R → i3GeometryW R → i4GeometryWR21 R → i5GeometryW R →
      stagesMeetFrontier R → ∀ k, k < 5 → improveTarget R k := by
  intro g2 g3 g4 g5 hC
  exact improveTargets_of_splitR21 R (improveTarget_zero_holds R)
    handleCollarTarget_holds handleTubularTarget_holds_unconditional
    handleNormalFormTarget_holds (handleNeatModelTargetR21_holds U)
    HM.modelRetractTarget_holds handleGlueTarget_holds g2 g3 g4 g5 hC
end Poincare4D.H1.Handle.H1I2
