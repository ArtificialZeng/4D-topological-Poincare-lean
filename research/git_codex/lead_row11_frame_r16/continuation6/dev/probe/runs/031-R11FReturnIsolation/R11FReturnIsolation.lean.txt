import R11FPerimeter
import R11FMarkedFit

noncomputable section

namespace Poincare4D.R11F

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open OriginalCountableMorseDecomposition Section10Skeleton H2R5Port H2R5PortBridge H3
open FiniteBranchingPlumbingTower Consumers

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  (C : CanonicalReturns seed) (i : ℕ) (j : C.BIndex i)

/-- The entire compact normal product stays in the original tower. All B
sheets miss it, including the two selected sheets. -/
theorem canonicalB_return_off_sheets :
    Disjoint (range (C.bReturn i j).returned.chart) (C.bSheets i) := by
  apply Set.disjoint_left.mpr
  intro p hp hs
  have h := (C.bReturn i j).returned.in_original_tower hp
  change p ∈ range (C.h3.toR3.d.base.minusRequest i j).targetFrame.framed.tower.e at h
  rw [C.h3.toR3.d.base.minus_target i j] at h
  obtain ⟨v,rfl⟩ := h
  exact (C.bSystem i).towers_off_sheets j v hs

theorem canonicalB_return_sheet_free_room :
    ∃ V : Set (BLevel C i), IsOpen V ∧ range (C.bReturn i j).returned.chart ⊆ V ∧
      Disjoint V (C.bSheets i) := by
  have hclosed : IsClosed (C.bSheets i) := by
    rw [show C.bSheets i = (⋃ k, range ((C.bSystem i).d k)) ∪
        (⋃ k, range ((C.bSystem i).a k)) by
      ext x
      simp only [sheetUnion,mem_setOf_eq,mem_union,mem_iUnion]]
    exact (isClosed_iUnion_of_finite fun k =>
      (isCompact_range ((C.bSystem i).d k).continuous).isClosed).union
        (isClosed_iUnion_of_finite fun k =>
          (isCompact_range ((C.bSystem i).a k).continuous).isClosed)
  exact ⟨(C.bSheets i)ᶜ,hclosed.isOpen_compl,
    fun _ hz => Set.disjoint_left.mp (canonicalB_return_off_sheets C i j) hz,
    disjoint_compl_left⟩

/-- The actual end supports can be chosen disjoint. This leaves the
synchronization problem on the open overlaps with the middle patch. -/
theorem canonicalB_separated_end_rooms :
    ∃ (V V' : Set (BLevel C i)), IsOpen V ∧ IsOpen V' ∧
      range (C.bReturn i j).returned.chart ⊆ V ∧ range (C.bRead i j).loop ⊆ V' ∧
      Disjoint V V' := by
  have hR := isCompact_range (C.bReturn i j).returned.chart.continuous
  have hP := isCompact_range (C.bRead i j).loop.continuous
  have hrim : range (C.bRead i j).loop ⊆ C.bSheets i := by
    rw [← (canonicalB_glued_read C i j).2]
    exact inter_subset_right
  have hd := (canonicalB_return_off_sheets C i j).mono_right hrim
  exact SeparatedNhds.of_isCompact_isCompact hR hP hd

end Poincare4D.R11F
