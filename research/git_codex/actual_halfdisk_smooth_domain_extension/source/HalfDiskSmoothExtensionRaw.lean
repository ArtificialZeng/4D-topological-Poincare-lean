import HalfDiskSmoothExtensionConsumer

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualHalfDiskSmoothDomainExtension
open ActualHalfDiskLensCoordinates ActualLensEdgeExchange

/-- Literal raw consumer: no additional smoothness or successful-extension input. -/
theorem exists_actual_global_smooth_halfDisk_source :
  ∃ R : ℂ → ℂ,
    ContDiff ℝ ∞ R ∧
    (∀ z, (R z).re = z.re) ∧
    (∀ z, -1 < (R z).im) ∧
    EqOn R id preservedStrip ∧
    IsOpen preservedStrip ∧ upperHalfDisk ⊆ preservedStrip ∧
    ContDiff ℝ ∞ (toLens ∘ R) ∧
    EqOn (toLens ∘ R) toLens preservedStrip ∧
    ContDiff ℝ ∞ (sigma ∘ toLens ∘ R) ∧
    EqOn (sigma ∘ toLens ∘ R) originalCoordinates preservedStrip :=
  halfDiskSmoothDomainExtensionTarget_holds

#print axioms Poincare4D.ActualHalfDiskSmoothDomainExtension.exists_actual_global_smooth_halfDisk_source
#print axioms Poincare4D.ActualHalfDiskSmoothDomainExtension.globalHalfDiskMap_smooth
#print axioms Poincare4D.ActualHalfDiskSmoothDomainExtension.globalHalfDiskMap_mfderiv

end Poincare4D.ActualHalfDiskSmoothDomainExtension
