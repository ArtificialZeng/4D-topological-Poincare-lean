import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorWholeCompressionDisk

/-! The disk-recognition theorem consumed by the ACTUAL finite one-kink
filling. The small radius and every strip/domain inequality are derived
from the original model. This proves a marked center-circle spanning disk,
not a full-solid-torus or preferred-integer framing statement. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorFiniteSpanningDisk
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open GeneratorRadiusChange GeneratorCompressionSphere GeneratorWholeCompressionDisk
abbrev E4 := StandardKirbyReference.E4

theorem smallRadius_lt_pi (sign : Fin 1→Bool) :
    smallRadius (FiniteSingleCancellation.tubeRadius sign)<Real.pi := by
  have hgap : BoundaryPeriodicLocal.gap<Real.pi := by
    norm_num [BoundaryPeriodicLocal.gap,portRadius,normalRadius]
    linarith [Real.two_le_pi]
  exact (smallRadius_lt (FiniteSingleCancellation.tubeRadius_pos sign)).trans
    ((ExplicitFiniteGeneratorTubes.radius_lt sign 0).trans
      ((ExplicitProtectedTube.radius_lt_width (sign 0)).trans
        (BoundaryPeriodicFamily.width_lt_local.trans hgap)))

def finiteCompressionHomeomorph (sign : Fin 1→Bool) : FiniteCompression sign≃ₜHandleDisk :=
  compressionHomeomorph (sign 0)
    (smallRadius_pos (FiniteSingleCancellation.tubeRadius_pos sign)) (smallRadius_lt_pi sign)
    ((smallRadius_lt (FiniteSingleCancellation.tubeRadius_pos sign)).trans
      (ExplicitFiniteGeneratorTubes.radius_lt sign 0))
    (smallRadius_lt_ribbon (FiniteSingleCancellation.tubeRadius_pos sign)).le

def finiteCircleParameter (z : sphere (0:Plane) (FiniteKinkPorts.outerRadius 1)) : HandleDisk :=
  originalCircleParameter (FiniteSingleCancellation.outerCoordinates (z,GlobalPlumbingCore.normalZero)).1

theorem finiteCircleParameter_value (z : sphere (0:Plane) (FiniteKinkPorts.outerRadius 1)) :
    (finiteCircleParameter z:Plane)=(1/8:ℝ) • (z:Plane) := by
  change (1/3:ℝ) • ((FiniteSingleCancellation.outerCoordinates (z,GlobalPlumbingCore.normalZero)).1:Plane)=_
  rw [FiniteSingleCancellation.outerCoordinates_base,smul_smul]
  congr 1
  norm_num

theorem finiteCompressionHomeomorph_originalOuterBoundary (sign : Fin 1→Bool)
    (z : sphere (0:Plane) (FiniteKinkPorts.outerRadius 1)) :
    finiteCompressionHomeomorph sign (finiteOriginalOuterBoundary sign z)=finiteCircleParameter z :=
  compressionHomeomorph_originalOuterBoundary (sign 0)
    (smallRadius_pos (FiniteSingleCancellation.tubeRadius_pos sign)) (smallRadius_lt_pi sign)
    ((smallRadius_lt (FiniteSingleCancellation.tubeRadius_pos sign)).trans
      (ExplicitFiniteGeneratorTubes.radius_lt sign 0))
    (smallRadius_lt_ribbon (FiniteSingleCancellation.tubeRadius_pos sign)).le
    (FiniteSingleCancellation.outerCoordinates (z,GlobalPlumbingCore.normalZero)).1

def finiteSpanningDisk (sign : Fin 1→Bool) : C(HandleDisk,sphere (0:E4) 1) :=
  (finiteSphereCompression sign).comp
    ⟨(finiteCompressionHomeomorph sign).symm,(finiteCompressionHomeomorph sign).symm.continuous⟩

theorem isClosedEmbedding_finiteSpanningDisk (sign : Fin 1→Bool) :
    IsClosedEmbedding (finiteSpanningDisk sign) :=
  (isClosedEmbedding_finiteSphereCompression sign).comp (finiteCompressionHomeomorph sign).symm.isClosedEmbedding

/-- SAME actual filled space, SAME actual B4 coordinates, and EVERY
original finite outer-center parameter. No unknot comparison is assumed. -/
theorem finiteSpanningDisk_originalOuterCircle (sign : Fin 1→Bool)
    (z : sphere (0:Plane) (FiniteKinkPorts.outerRadius 1)) :
    (finiteSpanningDisk sign (finiteCircleParameter z):E4)=
      (finiteBallCoordinates sign (CoreFramedTubeBridge.parentInclusion sign
        FiniteSingleCancellation.zeroCount FiniteSingleCancellation.childSigns
        (FiniteKinkPlumbing.outerMark sign (z,GlobalPlumbingCore.normalZero))):E4) := by
  change (finiteSphereCompression sign ((finiteCompressionHomeomorph sign).symm (finiteCircleParameter z)):E4)=_
  rw [←finiteCompressionHomeomorph_originalOuterBoundary sign z,Homeomorph.symm_apply_apply]
  exact finiteSphereCompression_originalOuterBoundary sign z

end Poincare4D.CoreFramedTubeBridge.GeneratorFiniteSpanningDisk
