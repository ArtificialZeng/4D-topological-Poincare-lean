import Poincare4D.NormalLoopClassification
import Poincare4D.SolidTorusCoordinates
import DifferentialGeometry.Topology.LoopSpace.Rotation

/-! Actual nonvanishing homotopies of the normal coordinate on the outer
source circle, produced from equality of winding, not supplied as an input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ChildNormalLoop
open Set Metric Topology
open FramingInvariant
open DifferentialGeometry.Topology
open GlobalSelfPlumbing

def loopOfMap {r : ℝ} {w : PuncturedDisk r} (α : C(loopCircle, PuncturedDisk r))
    (hα : α 0 = w) : Path w w :=
  (basedPathCircleHomeomorph w).symm ⟨α, hα⟩

theorem pathToCircle_loopOfMap {r : ℝ} {w : PuncturedDisk r}
    (α : C(loopCircle, PuncturedDisk r)) (hα : α 0 = w) :
    pathToCircle (loopOfMap α hα) = α :=
  congrArg Subtype.val ((basedPathCircleHomeomorph w).apply_symm_apply ⟨α, hα⟩)

theorem circleMaps_homotopic_of_winding_eq {r : ℝ} {w : PuncturedDisk r}
    (α β : C(loopCircle, PuncturedDisk r)) (hα : α 0 = w) (hβ : β 0 = w)
    (h : normalWinding (loopOfMap α hα) = normalWinding (loopOfMap β hβ)) :
    α.Homotopic β := by
  have hp := pathToCircle_homotopic ((normalWinding_eq_iff_homotopic _ _).mp h)
  rwa [pathToCircle_loopOfMap, pathToCircle_loopOfMap] at hp

theorem exists_outer_boundary_homotopy_of_winding_eq {r : ℝ} {w : PuncturedDisk r}
    (α β : C(loopCircle, PuncturedDisk r)) (hα : α 0 = w) (hβ : β 0 = w)
    (h : normalWinding (loopOfMap α hα) = normalWinding (loopOfMap β hβ)) :
    ∃ H : C(unitInterval × sphere (0 : Plane) 3, Plane),
      (∀ q, H q ≠ 0) ∧
      (∀ z : sphere (0 : Plane) 3,
        H (0, z) = ((α (BoundaryTubeMarking.circleCoordinate z)).val : Plane)) ∧
      (∀ z : sphere (0 : Plane) 3,
        H (1, z) = ((β (BoundaryTubeMarking.circleCoordinate z)).val : Plane)) := by
  obtain ⟨H⟩ := circleMaps_homotopic_of_winding_eq α β hα hβ h
  let T : C(unitInterval × sphere (0 : Plane) 3, PuncturedDisk r) :=
    ⟨fun q => H (q.1, BoundaryTubeMarking.circleCoordinate q.2),
      H.continuous.comp (continuous_fst.prodMk
        (BoundaryTubeMarking.circleCoordinate.continuous.comp continuous_snd))⟩
  let v : C(PuncturedDisk r, Plane) :=
    ⟨fun p => (p.val : Plane), continuous_subtype_val.comp continuous_subtype_val⟩
  refine ⟨v.comp T, ?_, ?_, ?_⟩
  · intro q
    exact (T q).property
  · intro z
    change ((H (0, BoundaryTubeMarking.circleCoordinate z)).val : Plane) = _
    rw [H.apply_zero]
  · intro z
    change ((H (1, BoundaryTubeMarking.circleCoordinate z)).val : Plane) = _
    rw [H.apply_one]

end Poincare4D.ChildNormalLoop
