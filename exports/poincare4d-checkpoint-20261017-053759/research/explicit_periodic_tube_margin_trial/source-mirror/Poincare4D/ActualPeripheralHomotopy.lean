import Poincare4D.BoundaryNormalHomotopy
import Poincare4D.CorrectedBoundaryTwist

/-! Actual peripheral parallels, and their homotopies in the complement of
the actual immersed core. No preferred longitude is defined here. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ChildNormalLoop
open Set Metric Topology
open FramingInvariant GlobalSelfPlumbing GlobalPlumbingCore GlobalPlumbingPushOff
open DifferentialGeometry.Topology

theorem outerMark_not_mem_core (negative : Bool) (z : sphere (0 : Plane) 3)
    (w : PuncturedDisk normalRadius) : outerMark negative (z, w.val) ∉ range (core negative) := by
  rintro ⟨x, hx⟩
  have he : pushOff negative w.val (CorrectedBoundaryTwist.outerSource z) = core negative x :=
    (pushOff_outerCircle negative w.val z).trans hx.symm
  obtain ⟨b, hb, _⟩ := (pushOff_eq_core_iff negative w.val w.property _ _).mp he
  have hv : (z : Plane) = GlobalSelfPlumbing.center b :=
    congrArg (fun v : SourceDisk => (v : Plane)) hb
  have hn := congrArg norm hv
  rw [mem_sphere_zero_iff_norm.mp z.property, norm_center] at hn
  norm_num at hn

abbrev CoreComplement (negative : Bool) := {p : Space negative // p ∉ range (core negative)}

def peripheralParallel (negative : Bool) (α : C(loopCircle, PuncturedDisk normalRadius)) :
    C(loopCircle, CoreComplement negative) where
  toFun θ := ⟨outerMark negative (BoundaryTubeMarking.circleCoordinate.symm θ, (α θ).val),
    outerMark_not_mem_core negative _ _⟩
  continuous_toFun :=
    ((isClosedEmbedding_outerMark negative).continuous.comp
      (BoundaryTubeMarking.circleCoordinate.symm.continuous.prodMk
        (continuous_subtype_val.comp α.continuous))).subtype_mk _

theorem peripheralParallel_apply (negative : Bool)
    (α : C(loopCircle, PuncturedDisk normalRadius)) (θ : loopCircle) :
    (peripheralParallel negative α θ : Space negative) =
      outerMark negative (BoundaryTubeMarking.circleCoordinate.symm θ, (α θ).val) := rfl

theorem isClosedEmbedding_peripheralParallel (negative : Bool)
    (α : C(loopCircle, PuncturedDisk normalRadius)) : IsClosedEmbedding (peripheralParallel negative α) := by
  apply (peripheralParallel negative α).continuous.isClosedEmbedding
  intro θ η h
  have he := (isClosedEmbedding_outerMark negative).injective (congrArg Subtype.val h)
  exact BoundaryTubeMarking.circleCoordinate.symm.injective (congrArg Prod.fst he)

theorem peripheralParallels_homotopic (negative : Bool)
    (α β : C(loopCircle, PuncturedDisk normalRadius)) (h : α.Homotopic β) :
    (peripheralParallel negative α).Homotopic (peripheralParallel negative β) := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨fun q =>
    ⟨outerMark negative (BoundaryTubeMarking.circleCoordinate.symm q.2, (H q).val),
      outerMark_not_mem_core negative _ _⟩,
    ((isClosedEmbedding_outerMark negative).continuous.comp
      ((BoundaryTubeMarking.circleCoordinate.symm.continuous.comp continuous_snd).prodMk
        (continuous_subtype_val.comp H.continuous))).subtype_mk _⟩, ?_, ?_⟩⟩
  · intro θ
    apply Subtype.ext
    change outerMark negative (BoundaryTubeMarking.circleCoordinate.symm θ, (H (0, θ)).val) = _
    rw [H.apply_zero]
    rfl
  · intro θ
    apply Subtype.ext
    change outerMark negative (BoundaryTubeMarking.circleCoordinate.symm θ, (H (1, θ)).val) = _
    rw [H.apply_one]
    rfl

theorem peripheralParallels_homotopic_of_winding_eq (negative : Bool)
    {w : PuncturedDisk normalRadius} (α β : C(loopCircle, PuncturedDisk normalRadius))
    (hα : α 0 = w) (hβ : β 0 = w)
    (h : normalWinding (loopOfMap α hα) = normalWinding (loopOfMap β hβ)) :
    (peripheralParallel negative α).Homotopic (peripheralParallel negative β) :=
  peripheralParallels_homotopic negative α β (circleMaps_homotopic_of_winding_eq α β hα hβ h)

end Poincare4D.ChildNormalLoop
