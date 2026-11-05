import OriginalOrientationReuseConsumers

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.ActualRegularLevelOrientation
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open ActualRegularMiddleLevelSmooth DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Manifold

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]

open CountableMorseSupplier OriginalCountableMorseDecomposition

/-- Original bottom deformation and retraction are already supplied on SAME W.
This is only a homotopy equivalence to P, never a cylinder product. -/
def originalBottomHomotopyEquiv (U : Opens P) (R : OriginalRealization U) :
    P ≃ₕ CappedCylinder (U : Set P) where
  toFun := bottom (U : Set P)
  invFun := R.bottom_retraction
  left_inv := by rw [R.bottom_retracts]
  right_inv := ⟨R.bottom_deformation.toHomotopy.symm⟩

/-- The actual realization's known simple connectivity supplies that of P.
No level fundamental-group assumption or new geometric success is required. -/
theorem original_puncture_simply_connected (U : Opens P) (R : OriginalRealization U) :
    SimplyConnectedSpace P := by
  let _ := R.simply_connected
  exact (originalBottomHomotopyEquiv U R).simplyConnectedSpace

/-- SAME OriginalRealization, function and native regular level; no hsub input. -/
theorem actual_original_orientation_from_realization
    (U : Opens P) (R : OriginalRealization U) (c : ℝ)
    (hr : RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function) c) :
    let hrI := fun (w : FullLevel U R.function c) (_ : nativeModel.IsInteriorPoint w.val) =>
      hr.1 w.val w.property
    let hrB := original_bottom_regular U R.function R.bottom_function R.top_function
      R.bottom_baseline c hr
    let hrT := original_top_regular U R.function R.bottom_function R.top_function
      R.top_baseline c hr
    let _ := actualFullLevelSmoothChartedSpace U R.function R.data.smooth c hrI hrB hrT
    let _ := actualFullLevel_isManifold U R.function R.data.smooth c hrI hrB hrT
    Nonempty (DifferentialGeometry.ManifoldOrientation (𝓡∂ 4) (FullLevel U R.function c) 4) := by
  let _ : SimplyConnectedSpace P := original_puncture_simply_connected U R
  exact original_morse_orientation_consumer U R.function R.bottom_function R.top_function
    R.data R.bottom_baseline R.top_baseline c hr

end Poincare4D.ActualRegularLevelOrientation
