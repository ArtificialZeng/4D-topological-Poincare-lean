import NativeSpherePositiveFrameGeometry
import RealLinearNormalForm
import Mathlib.Topology.LocallyConstant.Basic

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

abbrev NativeSphereChart := PartialDiffeomorph SphereModel IPlane (CellBoundary 3) ℂ ∞

def sphereChartOutwardDet (e : NativeSphereChart) (p : CellBoundary 3) : ℝ :=
  let B := mfderiv IPlane SphereModel e.symm (e p)
  outwardDet p (inclusionD p (B (1 : ℂ))) (inclusionD p (B Complex.I))

def sphereChartOutwardSign (e : NativeSphereChart) (p : CellBoundary 3) : ℤ :=
  ((SignType.sign (sphereChartOutwardDet e p) : SignType) : ℤ)

def nativeSphereChartOutwardSignTarget : Prop :=
  ∀ e : NativeSphereChart,
    (∀ p ∈ e.source, sphereChartOutwardDet e p ≠ 0 ∧
      (sphereChartOutwardSign e p = 1 ∨ sphereChartOutwardSign e p = -1)) ∧
    IsLocallyConstant (fun p : e.source => sphereChartOutwardSign e p.val) ∧
    ∀ p ∈ e.source, ∀ u w : E2, positiveFrame p u w →
      let δ := (complexCoordinateFrame (mfderiv SphereModel IPlane e p) u w).det
      δ * sphereChartOutwardDet e p = outwardDet p (inclusionD p u) (inclusionD p w) ∧
      ((SignType.sign δ : SignType) : ℤ) = sphereChartOutwardSign e p

def nativeSphereChartTransitionSignTarget : Prop :=
  ∀ (a b : NativeSphereChart) (p : CellBoundary 3), p ∈ a.source → p ∈ b.source →
    let D := (mfderiv SphereModel IPlane a p).comp (mfderiv IPlane SphereModel b.symm (b p))
    ((SignType.sign (LinearMap.det D.toLinearMap) : SignType) : ℤ) =
      sphereChartOutwardSign a p * sphereChartOutwardSign b p

end Poincare4D.ActualNativeWhitneySphereChartSign
#print axioms Poincare4D.ActualNativeWhitneySphereChartSign.nativeSphereChartOutwardSignTarget
#print axioms Poincare4D.ActualNativeWhitneySphereChartSign.nativeSphereChartTransitionSignTarget
