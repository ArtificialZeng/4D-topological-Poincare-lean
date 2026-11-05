import NativeSpherePunctureTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeSpherePunctureChart
open Set Function
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane)
open ActualFixedSheetTransverseStep (SphereModel)

def nativeSpherePunctureLiteralTarget : Prop :=
  ∀ p : CellBoundary 3,
    ∃ e : PartialDiffeomorph SphereModel IPlane (CellBoundary 3) ℂ ∞,
      e.source = {p}ᶜ ∧ e.target = univ ∧
      ContMDiff IPlane SphereModel ∞ e.symm ∧
      ∀ z : ℂ, Injective (mfderiv IPlane SphereModel e.symm z)

theorem nativeSpherePuncture_exact : nativeSpherePunctureTarget ↔ nativeSpherePunctureLiteralTarget := Iff.rfl

end Poincare4D.ActualNativeSpherePunctureChart
#print axioms Poincare4D.ActualNativeSpherePunctureChart.nativeSpherePuncture_exact
