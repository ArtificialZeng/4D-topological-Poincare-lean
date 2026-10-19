import NormalizedCofaceRadiusChange

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology

namespace Poincare4D.ActualCofaceSmallRadiusTransport
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CoreFramedTubeBridge GeneratorRadiusChange
open ActualSignedRamifiedDesignBridge ActualFilledCutBallBoundary

/-- The genuine protected strict bound at the ORIGINAL actual radius. -/
theorem actualRadius_protected (s : Bool) :
    ActualBoundaryPsi.rad s<ExplicitProtectedTube.radius s :=
  ExplicitFiniteGeneratorTubes.radius_lt (sgn s) 0

/-- Literal original RFs filling to the rigorously small filling, with
no change to the original source type or to any quotient relation. -/
def actualSmallFilledHomeomorph (s : Bool) : ActualBoundaryPsi.RFs s ≃ₜ
    Filled s ((smallRadius_lt (FiniteSingleCancellation.tubeRadius_pos (sgn s))).trans
      (actualRadius_protected s)) :=
  GeneratorFilledRadiusChange.actualSmallFilledHomeomorph s
    (FiniteSingleCancellation.tubeRadius_pos (sgn s)) (actualRadius_protected s)

/-- The whole fixed original coface is the same normalized cell family. -/
theorem original_sourceCoface_eq (s : Bool) (a : Parameters) :
    (ActualBoundaryPsi.sourceCoface s a : ActualBoundaryPsi.RFs s) =
      normalizedCoface s (FiniteSingleCancellation.tubeRadius_pos (sgn s))
        (actualRadius_protected s) a :=
  ActualBoundaryPsi.sourceCoface_val s a

/-- The original complete corrected outer marking uses the identical a. -/
theorem original_sourceOuter_eq (s : Bool) (a : FiniteKinkPorts.OuterTorus 1) :
    (ActualBoundaryPsi.sourceOuter s a : ActualBoundaryPsi.RFs s) =
      normalizedOuter s (actualRadius_protected s) a := by
  change adjunctionLower _ (CoreFramedTubeBridge.SingleKink.homeomorph (sgn s)
    (FiniteCorrectedOuterMark.correctedMark (sgn s) a)) = _
  rw [FiniteSingleCancellation.homeomorph_correctedMark]
  rfl

/-- Entire original a=(θ,ζ), not just the core: ζ/2 is unchanged while
original δ·e^{iθ} shrinks positively to smallRadius δ·e^{iθ}. -/
theorem actualSmallFilledHomeomorph_sourceCoface (s : Bool) (a : Parameters) :
    actualSmallFilledHomeomorph s (ActualBoundaryPsi.sourceCoface s a).val =
      normalizedCoface s (smallRadius_pos (FiniteSingleCancellation.tubeRadius_pos (sgn s)))
        ((smallRadius_lt (FiniteSingleCancellation.tubeRadius_pos (sgn s))).trans
          (actualRadius_protected s)) a := by
  rw [original_sourceCoface_eq]
  exact smallFilledHomeomorph_normalizedCoface s
    (FiniteSingleCancellation.tubeRadius_pos (sgn s)) (actualRadius_protected s) a

/-- Full parameterwise fixed parent marking, including the normal rim. -/
theorem actualSmallFilledHomeomorph_sourceOuter (s : Bool) (a : FiniteKinkPorts.OuterTorus 1) :
    actualSmallFilledHomeomorph s (ActualBoundaryPsi.sourceOuter s a).val =
      normalizedOuter s ((smallRadius_lt (FiniteSingleCancellation.tubeRadius_pos (sgn s))).trans
        (actualRadius_protected s)) a := by
  rw [original_sourceOuter_eq]
  exact smallFilledHomeomorph_normalizedOuter s
    (FiniteSingleCancellation.tubeRadius_pos (sgn s)) (actualRadius_protected s) a

end Poincare4D.ActualCofaceSmallRadiusTransport
