import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorRadiusChange
import Poincare4D.Freedman.Casson.FiniteCancellation.FiniteSingleCancellation

/-! The relative shrink is consumed by the SAME actual finite one-kink
filling already used in cancellation. Full retained outer markings survive,
including every normal-disk parameter. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorFilledRadiusChange
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open GeneratorRadiusChange

/-- Definitional identification with the actual single-kink filling, rather
than a second independently named abstract attachment. -/
def actualSmallFilledHomeomorph (negative : Bool) {δ : ℝ} (hδ : 0<δ)
    (hδR : δ<ExplicitProtectedTube.radius negative) :
    SingleKinkCancellation.RestrictedFilled negative
        (hδR.trans (ExplicitProtectedTube.radius_lt negative)).le ≃ₜ
      SingleKinkCancellation.RestrictedFilled negative
        (((smallRadius_lt hδ).trans hδR).trans (ExplicitProtectedTube.radius_lt negative)).le :=
  smallFilledHomeomorph negative hδ hδR

def finiteToSmallFilled (sign : Fin 1 → Bool) :
    FiniteSingleCancellation.Filled sign ≃ₜ
      SingleKinkCancellation.RestrictedFilled (sign 0)
        (((smallRadius_lt (FiniteSingleCancellation.tubeRadius_pos sign)).trans
          (ExplicitFiniteGeneratorTubes.radius_lt sign 0)).trans
          (ExplicitProtectedTube.radius_lt (sign 0))).le :=
  (FiniteSingleCancellation.filledToSingle sign).trans
    (actualSmallFilledHomeomorph (sign 0) (FiniteSingleCancellation.tubeRadius_pos sign)
      (ExplicitFiniteGeneratorTubes.radius_lt sign 0))

/-- Entire original uncorrected outer solid torus, with the same complex
normal parameter and the known 8-to-3 base rescaling. -/
theorem finiteToSmallFilled_outerMark (sign : Fin 1 → Bool) (a : FiniteKinkPorts.OuterTorus 1) :
    finiteToSmallFilled sign (CoreFramedTubeBridge.parentInclusion sign
      FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns
      (FiniteKinkPlumbing.outerMark sign a)) =
      adjunctionLower (i := ReferenceCancellation.attachingInclusion
        (smallRadius (FiniteSingleCancellation.tubeRadius sign)))
        (SingleKinkCancellation.restrictedTube (sign 0)
          (((smallRadius_lt (FiniteSingleCancellation.tubeRadius_pos sign)).trans
            (ExplicitFiniteGeneratorTubes.radius_lt sign 0)).trans
            (ExplicitProtectedTube.radius_lt (sign 0))).le)
        (GlobalSelfPlumbing.outerMark (sign 0) (FiniteSingleCancellation.outerCoordinates a)) := by
  change smallFilledHomeomorph (sign 0) (FiniteSingleCancellation.tubeRadius_pos sign)
    (ExplicitFiniteGeneratorTubes.radius_lt sign 0)
    (adjunctionLower (i := handleAttach (FiniteSingleCancellation.tubeRadius sign))
      (GeneratorRadiusChange.restrictedTube (sign 0) (ExplicitFiniteGeneratorTubes.radius_lt sign 0))
      (CoreFramedTubeBridge.SingleKink.homeomorph sign (FiniteKinkPlumbing.outerMark sign a))) = _
  rw [FiniteSingleCancellation.homeomorph_outerMark]
  exact smallFilledHomeomorph_outerMark (sign 0) (FiniteSingleCancellation.tubeRadius_pos sign)
    (ExplicitFiniteGeneratorTubes.radius_lt sign 0) (FiniteSingleCancellation.outerCoordinates a)

/-- The ENTIRE corrected marking also survives, retaining its actual
integer normal twist; this does not call that twist Kirby zero. -/
theorem finiteToSmallFilled_correctedMark (sign : Fin 1 → Bool) (a : FiniteKinkPorts.OuterTorus 1) :
    finiteToSmallFilled sign (CoreFramedTubeBridge.parentInclusion sign
      FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns
      (FiniteCorrectedOuterMark.correctedMark sign a)) =
      adjunctionLower (i := ReferenceCancellation.attachingInclusion
        (smallRadius (FiniteSingleCancellation.tubeRadius sign)))
        (SingleKinkCancellation.restrictedTube (sign 0)
          (((smallRadius_lt (FiniteSingleCancellation.tubeRadius_pos sign)).trans
            (ExplicitFiniteGeneratorTubes.radius_lt sign 0)).trans
            (ExplicitProtectedTube.radius_lt (sign 0))).le)
        (GlobalSelfPlumbing.outerMark (sign 0)
          (FiniteSingleCancellation.outerCoordinates (FiniteCorrectedOuterMark.markingTwist sign a))) :=
  finiteToSmallFilled_outerMark sign (FiniteCorrectedOuterMark.markingTwist sign a)

end Poincare4D.CoreFramedTubeBridge.GeneratorFilledRadiusChange
