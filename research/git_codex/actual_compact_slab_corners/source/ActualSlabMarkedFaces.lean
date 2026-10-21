import ActualFiniteSlabSmoothStructure

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCompactSlabCorners
open ProperCobordism OriginalCountableMorseDecomposition NativeComparisonTransport
open ActualRegularFootOpenCornerChart

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U) (n m : ℕ)

/-- The two cut faces and two unchanged physical faces are closed in the
WHOLE original slab. In particular a boundary critical point in the height
window does not remove any part of the corresponding physical face. -/
theorem actual_slab_faces_closed :
    IsClosed (lowerFace R n m) ∧ IsClosed (upperFace R n m) ∧
      IsClosed (bottomFace R n m) ∧ IsClosed (topFace R n m) := by
  have hg : Continuous (fun w : Slab R n m => R.function w.val) :=
    R.data.smooth.continuous.comp continuous_subtype_val
  have ht : Continuous (fun w : Slab R n m => (w.val.val.2:ℝ)) := by fun_prop
  have hbot : bottomFace R n m={w : Slab R n m | (w.val.val.2:ℝ)=0} :=
    Set.ext (fun w => native_mem_bottom_iff U w.val)
  have htop : topFace R n m={w : Slab R n m | (w.val.val.2:ℝ)=1} :=
    Set.ext (fun w => actual_mem_top_iff w.val)
  refine ⟨isClosed_eq hg continuous_const,isClosed_eq hg continuous_const,?_,?_⟩
  · rw [hbot]; exact isClosed_eq ht continuous_const
  · rw [htop]; exact isClosed_eq ht continuous_const

theorem actual_slab_faces_compact :
    IsCompact (lowerFace R n m) ∧ IsCompact (upperFace R n m) ∧
      IsCompact (bottomFace R n m) ∧ IsCompact (topFace R n m) := by
  let _ : CompactSpace (Slab R n m) := (isCompact_iff_compactSpace.mp (isCompact_slabSet R n m))
  obtain ⟨hl,hu,hb,ht⟩ := actual_slab_faces_closed R n m
  exact ⟨hl.isCompact,hu.isCompact,hb.isCompact,ht.isCompact⟩

variable {R n m} {x₀ : Slab R n m}

/-- These are the four actual codimension-two edges: each is the
intersection of an original cut and an original physical face, and in a
marked chart is EXACTLY the corresponding simultaneous two-normal zero
set, with both face labels retained. -/
theorem MarkedSlabCornerChart.lower_bottom_edge_iff
    (C : MarkedSlabCornerChart R n m x₀) (w : Slab R n m) (hw : w∈C.chart.source) :
    w∈lowerFace R n m∩bottomFace R n m ↔
      C.cutSide=CutSide.lower ∧ C.physicalSide=PhysicalSide.bottom ∧
        (C.chart w).1.val 0=0 ∧ (C.chart w).2.2.val 0=0 := by
  rw [mem_inter_iff,C.lower_iff w hw,C.bottom_iff w hw]
  tauto

theorem MarkedSlabCornerChart.lower_top_edge_iff
    (C : MarkedSlabCornerChart R n m x₀) (w : Slab R n m) (hw : w∈C.chart.source) :
    w∈lowerFace R n m∩topFace R n m ↔
      C.cutSide=CutSide.lower ∧ C.physicalSide=PhysicalSide.top ∧
        (C.chart w).1.val 0=0 ∧ (C.chart w).2.2.val 0=0 := by
  rw [mem_inter_iff,C.lower_iff w hw,C.top_iff w hw]
  tauto

theorem MarkedSlabCornerChart.upper_bottom_edge_iff
    (C : MarkedSlabCornerChart R n m x₀) (w : Slab R n m) (hw : w∈C.chart.source) :
    w∈upperFace R n m∩bottomFace R n m ↔
      C.cutSide=CutSide.upper ∧ C.physicalSide=PhysicalSide.bottom ∧
        (C.chart w).1.val 0=0 ∧ (C.chart w).2.2.val 0=0 := by
  rw [mem_inter_iff,C.upper_iff w hw,C.bottom_iff w hw]
  tauto

theorem MarkedSlabCornerChart.upper_top_edge_iff
    (C : MarkedSlabCornerChart R n m x₀) (w : Slab R n m) (hw : w∈C.chart.source) :
    w∈upperFace R n m∩topFace R n m ↔
      C.cutSide=CutSide.upper ∧ C.physicalSide=PhysicalSide.top ∧
        (C.chart w).1.val 0=0 ∧ (C.chart w).2.2.val 0=0 := by
  rw [mem_inter_iff,C.upper_iff w hw,C.top_iff w hw]
  tauto

end Poincare4D.ActualCompactSlabCorners
