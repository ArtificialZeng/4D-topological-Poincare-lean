import ActualBoundaryPsi
import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorRadiusChange
import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorFilledRadiusChange

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology

namespace Poincare4D.ActualCofaceSmallRadiusTransport
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CoreFramedTubeBridge GeneratorRadiusChange
open ActualSignedRamifiedDesignBridge ActualFilledCutBallBoundary

/-- Same original normalized child coface, with every closed disk parameter. -/
def normalizedCoface (s : Bool) {δ : ℝ} (hδ : 0<δ)
    (hδR : δ<ExplicitProtectedTube.radius s) (a : Parameters) : Filled s hδR :=
  adjunctionCell (handleAttach δ) (GeneratorRadiusChange.restrictedTube s hδR)
    (⟨(1/2 : ℝ) • (a.2 : ℂ),ActualBoundaryPsi.coface_cell_mem_disk a⟩,
      ⟨δ • (a.1.toCircle : ℂ),by
        rw [mem_closedBall_zero_iff,norm_smul,Circle.norm_coe,mul_one,Real.norm_of_nonneg hδ.le]⟩)

/-- The original complete corrected parent outer marking at radius δ. -/
def normalizedOuter (s : Bool) {δ : ℝ}
    (hδR : δ<ExplicitProtectedTube.radius s) (a : FiniteKinkPorts.OuterTorus 1) : Filled s hδR :=
  adjunctionLower (i:=handleAttach δ) (GeneratorRadiusChange.restrictedTube s hδR)
    (outerMark s (FiniteSingleCancellation.outerCoordinates
      (FiniteCorrectedOuterMark.markingTwist (sgn s) a)))

/-- Positive real radial scaling preserves the ENTIRE original normalized
coface parameter: ζ/2 is unchanged and δe^{iθ} becomes ρe^{iθ}. -/
theorem smallFilledHomeomorph_normalizedCoface (s : Bool) {δ : ℝ} (hδ : 0<δ)
    (hδR : δ<ExplicitProtectedTube.radius s) (a : Parameters) :
    smallFilledHomeomorph s hδ hδR (normalizedCoface s hδ hδR a) =
      normalizedCoface s (smallRadius_pos hδ) ((smallRadius_lt hδ).trans hδR) a := by
  change adjunctionCell _ _ (_,BoundaryTubeMarking.diskScale δ (smallRadius δ) hδ (smallRadius_pos hδ)
      ⟨δ • (a.1.toCircle : ℂ),_⟩) = adjunctionCell _ _ (_,_)
  congr 1
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change (smallRadius δ/δ) • (δ • (a.1.toCircle : ℂ)) = smallRadius δ • (a.1.toCircle : ℂ)
    rw [smul_smul,div_mul_cancel₀ _ hδ.ne']

/-- Every parameter of the full corrected parent marking is preserved. -/
theorem smallFilledHomeomorph_normalizedOuter (s : Bool) {δ : ℝ} (hδ : 0<δ)
    (hδR : δ<ExplicitProtectedTube.radius s) (a : FiniteKinkPorts.OuterTorus 1) :
    smallFilledHomeomorph s hδ hδR (normalizedOuter s hδR a) =
      normalizedOuter s ((smallRadius_lt hδ).trans hδR) a :=
  smallFilledHomeomorph_outerMark s hδ hδR
    (FiniteSingleCancellation.outerCoordinates (FiniteCorrectedOuterMark.markingTwist (sgn s) a))

end Poincare4D.ActualCofaceSmallRadiusTransport
