import OriginalGroupLabelMain
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Sphere

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeSpherePunctureChart
open Set Function
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane)
open ActualFixedSheetTransverseStep (SphereModel)

/-- Genuine native smooth coordinates on the SAME sphere minus the chosen pole.
The inverse is globally smooth on the actual complex plane and has native rank. -/
def nativeSpherePunctureTarget : Prop :=
  ∀ p : CellBoundary 3,
    ∃ e : PartialDiffeomorph SphereModel IPlane (CellBoundary 3) ℂ ∞,
      e.source = {p}ᶜ ∧ e.target = univ ∧
      ContMDiff IPlane SphereModel ∞ e.symm ∧
      ∀ z : ℂ, Injective (mfderiv IPlane SphereModel e.symm z)

end Poincare4D.ActualNativeSpherePunctureChart
#print axioms Poincare4D.ActualNativeSpherePunctureChart.nativeSpherePunctureTarget
