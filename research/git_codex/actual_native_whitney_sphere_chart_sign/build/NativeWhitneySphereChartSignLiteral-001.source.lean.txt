import NativeWhitneySphereChartSignTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneySphereChartSign
open ManifoldRelativeImmersion (IPlane)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualSmoothMorseNormalProducts (E2)
open ActualCompressionCapSign (positiveFrame inclusionD outwardDet)
open ActualNativeChartMixedCoefficient (complexCoordinateFrame)

theorem nativeSphereChartOutwardSign_literal : nativeSphereChartOutwardSignTarget ↔ (
  ∀ e : NativeSphereChart,
    (∀ p ∈ e.source, sphereChartOutwardDet e p ≠ 0 ∧
      (sphereChartOutwardSign e p = 1 ∨ sphereChartOutwardSign e p = -1)) ∧
    IsLocallyConstant (fun p : e.source => sphereChartOutwardSign e p.val) ∧
    ∀ p ∈ e.source, ∀ u w : E2, positiveFrame p u w →
      let δ := (complexCoordinateFrame (mfderiv SphereModel IPlane e p) u w).det
      δ * sphereChartOutwardDet e p = outwardDet p (inclusionD p u) (inclusionD p w) ∧
      ((SignType.sign δ : SignType) : ℤ) = sphereChartOutwardSign e p) := Iff.rfl

theorem nativeSphereChartTransitionSign_literal : nativeSphereChartTransitionSignTarget ↔ (
  ∀ (a b : NativeSphereChart) (p : CellBoundary 3), p ∈ a.source → p ∈ b.source →
    let D := (mfderiv SphereModel IPlane a p).comp (mfderiv IPlane SphereModel b.symm (b p))
    ((SignType.sign (LinearMap.det D.toLinearMap) : SignType) : ℤ) =
      sphereChartOutwardSign a p * sphereChartOutwardSign b p) := Iff.rfl

end Poincare4D.ActualNativeWhitneySphereChartSign
#print axioms Poincare4D.ActualNativeWhitneySphereChartSign.nativeSphereChartOutwardSign_literal
#print axioms Poincare4D.ActualNativeWhitneySphereChartSign.nativeSphereChartTransitionSign_literal
