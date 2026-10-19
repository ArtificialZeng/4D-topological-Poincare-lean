import Poincare4D.CorrectedOutsideGerms
import Poincare4D.GlobalPushOffCoordinates

/-! On every actual hole piece the cutoff section is literally constant.
The corrected global map therefore has the existing genuine affine chart
germs at the two crossing intersections. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CorrectedPushOffGerms
open Set Metric Topology
open GlobalSelfPlumbing GlobalPlumbingCore GlobalPlumbingPushOff
open GlobalPlumbingInteriorCharts

theorem correctedPush_eq_constant_on_hole (negative b : Bool) (w : NormalDisk)
    (x : SourceDisk) (hx : x∈holePiece b) :
    CorrectedPlumbingPushOff.correctedPush negative w x=pushOff negative w x := by
  rw [CorrectedPlumbingPushOff.correctedPush,VariablePlumbingPushOff.sectionPush_apply,
    CorrectedPlumbingPushOff.section_constant_on_hole negative w b x hx]

theorem holeSourceChart_mem_hole (r : ℝ) (hr : r≤portRadius) (b : Bool)
    (z : ball (0:Plane) r) : GlobalPushOffCoordinates.sourceChart r hr b z∈holePiece b :=
  sourceHolePoint_mem_hole b _

/-- Equality of maps on the entire actual open source chart, not just the
value or a formal derivative at its center. -/
theorem correctedPush_localChart (negative b : Bool) (w : NormalDisk)
    (z : ball (0:Plane) normalRadius) :
    CorrectedPlumbingPushOff.correctedPush negative w
      (GlobalPushOffCoordinates.sourceChart normalRadius (by norm_num) b z)=
      localChart negative ⟨GlobalPushOffCoordinates.affineSheet negative b w z,
        GlobalPushOffCoordinates.affineSheet_mem_localSource negative b w (mem_ball_zero_iff.mp z.property)⟩ := by
  rw [correctedPush_eq_constant_on_hole negative b w _ (holeSourceChart_mem_hole _ _ _ z)]
  exact GlobalPushOffCoordinates.pushOff_sourceChart negative b w z

theorem corrected_crosspoint_eq (negative b : Bool) (w : NormalDisk) :
    CorrectedPlumbingPushOff.correctedPush negative w (sourceCenter b)=
      pushOff negative w (sourceCenter b) :=
  correctedPush_eq_constant_on_hole negative b w _ (sourceCenter_mem_hole b)

theorem corrected_crosspoint_mem_localChart (negative b : Bool) (w : NormalDisk) :
    CorrectedPlumbingPushOff.correctedPush negative w (sourceCenter b)∈range (localChart negative) := by
  rw [corrected_crosspoint_eq]
  exact GlobalPushOffCoordinates.intersection_in_open_chart negative b w

/-- This is the ordered derivative of the proved actual local expressions:
corrected push-off first, original core on the opposite sheet second. -/
def crossingFrame (negative b : Bool) (w : NormalDisk) : Ambient →L[ℝ] Ambient :=
  GlobalPushOffCoordinates.intersectionFrame negative b w

theorem det_crossingFrame (negative b : Bool) (w : NormalDisk) :
    (crossingFrame negative b w).toLinearMap.det=if negative then (-1:ℝ) else 1 :=
  GlobalPushOffCoordinates.det_intersectionFrame negative b w

theorem bijective_crossingFrame (negative b : Bool) (w : NormalDisk) :
    Function.Bijective (crossingFrame negative b w) :=
  GlobalPushOffCoordinates.bijective_intersectionFrame negative b w

theorem displaced_core_sourceChart (negative b : Bool) (w : NormalDisk) :
    displacedCorePoint negative (!b) w=
      GlobalPushOffCoordinates.sourceChart portRadius le_rfl (!b)
        (GlobalPushOffCoordinates.displacedCoordinate negative w) :=
  GlobalPushOffCoordinates.displacedCorePoint_sourceChart negative (!b) w

end Poincare4D.CorrectedPushOffGerms
