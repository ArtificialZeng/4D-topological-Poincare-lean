import S10R4ExportTarget

/-! Reviewer probe (RevS10). The dropped ambient smoothness of `final` is statable on R4:
X carries `TriadContractR3.Model`, `W U` the native capped model. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.RevS10
open Section10Skeleton Poincare4D.S10R4
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

/-- The R3-era ambient fields `inclusion_smooth`/`inclusion_tangent`, restated for R4. -/
structure SmoothRealizationR4 (C : CanonicalPresentationR4 U) : Prop where
  final_smooth : ContMDiff TriadContractR3.Model NativeComparisonTransport.nativeModel ∞ C.final
  final_tangent : ∀ x, Injective
    (mfderiv TriadContractR3.Model NativeComparisonTransport.nativeModel C.final x)

end Poincare4D.RevS10
