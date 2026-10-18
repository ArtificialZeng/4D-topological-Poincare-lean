import Poincare4D.Freedman.Casson.FiniteCancellation.ActualUncutBoundary

/-! Immediate consumer: every original outer-boundary half-plane chart.
Read the ENTIRE old disk on the WHOLE actual outer solid torus before
introducing any coordinate restriction. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.Round7FiniteOuterDiskRead
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CoreFramedTubeBridge GeneratorRadiusChange GeneratorCompressionSphere GeneratorFiniteSpanningDisk
open Round7ActualUncutBoundary

abbrev radius (sign : Fin 1→Bool) : ℝ := smallRadius (FiniteSingleCancellation.tubeRadius sign)
theorem radius_pos (sign : Fin 1→Bool) : 0<radius sign := smallRadius_pos (FiniteSingleCancellation.tubeRadius_pos sign)
theorem radius_protected (sign : Fin 1→Bool) : radius sign<ExplicitProtectedTube.radius (sign 0) :=
  (smallRadius_lt (FiniteSingleCancellation.tubeRadius_pos sign)).trans (ExplicitFiniteGeneratorTubes.radius_lt sign 0)
theorem radius_strip (sign : Fin 1→Bool) : radius sign≤GeneratorOutsideRibbon.radius :=
  (smallRadius_lt_ribbon (FiniteSingleCancellation.tubeRadius_pos sign)).le

theorem range_disk (sign : Fin 1→Bool) : range (finiteSpanningDisk sign)=range (finiteSphereCompression sign) := by
  change range ((finiteSphereCompression sign) ∘ (finiteCompressionHomeomorph sign).symm)=_
  rw [range_comp,(finiteCompressionHomeomorph sign).symm.surjective.range_eq,image_univ]

def finiteOuter (sign : Fin 1→Bool) : C(OuterTorus,sphere (0:StandardKirbyReference.E4) 1) :=
  sphereOuter (sign 0) (radius_protected sign) (radius_pos sign)

theorem isEmbedding_finiteOuter (sign : Fin 1→Bool) : IsEmbedding (finiteOuter sign) :=
  (isEmbedding_sphereParent (sign 0) (radius_protected sign) (radius_pos sign)).comp
    (isEmbedding_outerUncut (sign 0) (radius_protected sign))

/-- Exact entire-old-disk intersection with the FULL retained closed torus,
with its normal edge still present. This is not a pair standardness claim. -/
theorem finiteOuter_mem_disk_iff (sign : Fin 1→Bool) (p : OuterTorus) :
    finiteOuter sign p∈range (finiteSpanningDisk sign) ↔
      ∃t : unitInterval,(p.2:Plane)=(t:ℝ) •
        (normalRadius • (GeneratorOutsideSurface.surfacePhase (sign 0) (GeneratorOutsideSurface.outerBase p.1):Plane)) := by
  rw [range_disk]
  exact (sphereParent_mem_compression_iff (sign 0) (radius_protected sign) (radius_pos sign) (radius_strip sign)
    (outerUncut (sign 0) (radius_protected sign) p)).trans (outerMark_mem_marked_iff (sign 0) p)

/-- The whole original finite outer marking, every closed normal-disk
parameter included, is the same torus in these S3 coordinates. -/
theorem finiteOuter_original_mark (sign : Fin 1→Bool) (a : FiniteKinkPorts.OuterTorus 1) :
    (finiteOuter sign (FiniteSingleCancellation.outerCoordinates a):StandardKirbyReference.E4)=
      (finiteBallCoordinates sign (CoreFramedTubeBridge.parentInclusion sign
        FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns
        (FiniteKinkPlumbing.outerMark sign a)):StandardKirbyReference.E4) := by
  change _=(GeneratorCompressionSphere.cancellationBall (sign 0) _ _
    (GeneratorFilledRadiusChange.finiteToSmallFilled sign _):StandardKirbyReference.E4)
  rw [GeneratorFilledRadiusChange.finiteToSmallFilled_outerMark]
  rfl

/-- The same full parameter statement for the actual corrected marking;
its twist is retained without asserting Kirby zero framing. -/
theorem finiteOuter_original_corrected_mark (sign : Fin 1→Bool) (a : FiniteKinkPorts.OuterTorus 1) :
    (finiteOuter sign (FiniteSingleCancellation.outerCoordinates (FiniteCorrectedOuterMark.markingTwist sign a)):StandardKirbyReference.E4)=
      (finiteBallCoordinates sign (CoreFramedTubeBridge.parentInclusion sign
        FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns
        (FiniteCorrectedOuterMark.correctedMark sign a)):StandardKirbyReference.E4) :=
  finiteOuter_original_mark sign (FiniteCorrectedOuterMark.markingTwist sign a)

end Poincare4D.Round7FiniteOuterDiskRead
