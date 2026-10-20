import OriginalFinitePi0Augmentation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualPhysicalStageRefinement
open ProperCobordism OriginalCountableMorseDecomposition OriginalFinitePi0Augmentation
  ActualRetainedTubePieces
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U} {low mid deep : ℕ} {hmd : mid≤deep}

/-- Original piece derivative signs are internally supplied by the SAME D,
using original R smoothness. No signed-derivative certificate is a final input. -/
theorem bottomStageDerivativeSigns (D : FiniteStageGeometry R low mid deep hmd)
    (x : Σi : Fin D.bottom_endpoints.count,Fin (D.bottom_geometry.C.pieces i).count) :
    deriv (fun t=>R.bottom_function (((D.bottom_geometry.C.pieces x.1).piece x.2).center t)) 0<0 ∧
    0<deriv (fun t=>R.bottom_function (((D.bottom_geometry.C.pieces x.1).piece x.2).center t)) 1 :=
  (D.bottom_geometry.C.pieces x.1).piece_derivative_signs R.data.bottom_smooth x.2

/-- Original piece derivative signs are internally supplied by the SAME D,
using original R smoothness. No signed-derivative certificate is a final input. -/
theorem topStageDerivativeSigns (D : FiniteStageGeometry R low mid deep hmd)
    (x : Σi : Fin D.top_endpoints.count,Fin (D.top_geometry.C.pieces i).count) :
    deriv (fun t=>R.top_function (((D.top_geometry.C.pieces x.1).piece x.2).center t)) 0<0 ∧
    0<deriv (fun t=>R.top_function (((D.top_geometry.C.pieces x.1).piece x.2).center t)) 1 :=
  (D.top_geometry.C.pieces x.1).piece_derivative_signs R.data.top_smooth x.2

end Poincare4D.ActualPhysicalStageRefinement
