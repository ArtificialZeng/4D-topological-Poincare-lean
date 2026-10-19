import SmallFilledBoundaryTransport

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology

namespace Poincare4D.ActualCofaceSmallRadiusTransport
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CoreFramedTubeBridge GeneratorRadiusChange
open ActualSignedRamifiedDesignBridge ActualFilledCutBallBoundary

/-- Explicit normalized small coface on the REAL small filled boundary. -/
def smallSourceCoface (s : Bool) (a : Parameters) :
    radiusBoundary s (smallRadius_pos (FiniteSingleCancellation.tubeRadius_pos (sgn s)))
      ((smallRadius_lt (FiniteSingleCancellation.tubeRadius_pos (sgn s))).trans
        (actualRadius_protected s)) :=
  ⟨normalizedCoface s (smallRadius_pos (FiniteSingleCancellation.tubeRadius_pos (sgn s)))
    ((smallRadius_lt (FiniteSingleCancellation.tubeRadius_pos (sgn s))).trans
      (actualRadius_protected s)) a,by
    rw [← actualSmallBoundaryHomeomorph_sourceCoface_val s a]
    exact (actualSmallBoundaryHomeomorph s (ActualBoundaryPsi.sourceCoface s a)).property⟩

/-- Explicit small-radius copy of the SAME corrected parent parameter. -/
def smallSourceOuter (s : Bool) (a : FiniteKinkPorts.OuterTorus 1) :
    radiusBoundary s (smallRadius_pos (FiniteSingleCancellation.tubeRadius_pos (sgn s)))
      ((smallRadius_lt (FiniteSingleCancellation.tubeRadius_pos (sgn s))).trans
        (actualRadius_protected s)) :=
  ⟨normalizedOuter s ((smallRadius_lt (FiniteSingleCancellation.tubeRadius_pos (sgn s))).trans
    (actualRadius_protected s)) a,by
    rw [← actualSmallBoundaryHomeomorph_sourceOuter_val s a]
    exact (actualSmallBoundaryHomeomorph s (ActualBoundaryPsi.sourceOuter s a)).property⟩

theorem actualSmallBoundaryHomeomorph_sourceCoface (s : Bool) (a : Parameters) :
    actualSmallBoundaryHomeomorph s (ActualBoundaryPsi.sourceCoface s a)=smallSourceCoface s a :=
  Subtype.ext (actualSmallBoundaryHomeomorph_sourceCoface_val s a)

theorem actualSmallBoundaryHomeomorph_sourceOuter (s : Bool) (a : FiniteKinkPorts.OuterTorus 1) :
    actualSmallBoundaryHomeomorph s (ActualBoundaryPsi.sourceOuter s a)=smallSourceOuter s a :=
  Subtype.ext (actualSmallBoundaryHomeomorph_sourceOuter_val s a)

/-- The real transverse coordinate of EVERY transported coface normal
point lies strictly inside the existing proved ribbon width. No relation
between the OLD independent radius choices is asserted. -/
theorem smallCoface_normal_re_abs_lt_ribbon (s : Bool) (a : Parameters) :
    |(smallRadius (ActualBoundaryPsi.rad s) • (a.1.toCircle : ℂ)).re| <
      GeneratorOutsideRibbon.radius := by
  have hpos := smallRadius_pos (FiniteSingleCancellation.tubeRadius_pos (sgn s))
  have hnorm : ‖smallRadius (ActualBoundaryPsi.rad s) • (a.1.toCircle : ℂ)‖ =
      smallRadius (ActualBoundaryPsi.rad s) := by
    rw [norm_smul,Circle.norm_coe,mul_one,Real.norm_of_nonneg hpos.le]
  exact (Complex.abs_re_le_norm _).trans_lt (hnorm.trans_lt
    (smallRadius_lt_ribbon (FiniteSingleCancellation.tubeRadius_pos (sgn s))))

end Poincare4D.ActualCofaceSmallRadiusTransport
