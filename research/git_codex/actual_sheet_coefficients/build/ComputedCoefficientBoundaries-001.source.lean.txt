import ActualSheetCoefficients
import ComputedCoefficientBoundaryTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped Manifold ContDiff unitInterval BigOperators
namespace Poincare4D.ActualSheetCoefficients
open CleanSphereArcs WhiskeredWhitney ActualWhitneyCircle SignedWhitneyFillings
open SmoothSignedWhitneyBoundaries
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

/-- The old arbitrary sign argument is replaced by the actual original-sheet
coefficient. Its ±1 property is produced internally by genuine transversality.
Labelled group-ring vanishing remains the explicit geometric input. -/
theorem computedCoefficientBoundaryTarget_holds : computedCoefficientBoundaryTarget := by
  intro X _ _ _ _ f g hf hg hfs hgs hfr hgr htrans hfinite W hzero
  have hpm := (actualOriginalSheetCoefficientTarget_holds X f g hf hg hfs hgs
    hfr hgr htrans hfinite).1
  exact transverseSmoothSignedBoundaryTarget_holds X f g hf hg hfs hgs hfr hgr
    htrans hfinite W (actualSheetCoefficient f g) hpm hzero

end Poincare4D.ActualSheetCoefficients

#print axioms Poincare4D.ActualSheetCoefficients.computedCoefficientBoundaryTarget_holds
