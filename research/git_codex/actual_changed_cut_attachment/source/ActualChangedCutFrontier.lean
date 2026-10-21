import ActualChangedCutPieces

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualChangedCutAttachment
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  OriginalFinitePi0Augmentation OriginalFiniteProperCollapse ActualPhysicalStageRefinement
  ActualCofinalFiniteAugmentation ActualCofinalPhysicalHalfhandles ActualStrictPhysicalTails
  ActualWholeHalfhandleTailAdjunction ActualNativeHalfhandlePhysicalFaces
  ActualWholeCalibratedHalfhandle ActualStrictHalfhandleInterior
  ActualUnchangedPhysicalFrontier ActualClosedCompactComponentDeletion
  ActualWholeHandleFreeFrontier

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

/-- Outside all actual finite closed whole images, the two frontiers agree
in the actual ambient W. The local complement equality is genuinely open. -/
theorem frontier_iff_off_whole (F : CofinalFamily R) (n : ℕ)
    (x : CappedCylinder (U:Set P)) (hnot : x∉wholeObstacle F n) :
    x∈frontier (physicalTail F (n+1)) ↔ x∈frontier (oldTail F n) := by
  have hsub : oldTail F n⊆physicalTail F (n+1) :=
    (physicalFamily (F.stage (n+1))).old_subset
  constructor
  · intro hf
    have hm : x∈oldTail F n :=
      (Aplus_iff_retained_of_not_whole (physicalFamily (F.stage (n+1))) x hnot).mp
        ((physicalTail_closed F (n+1)).frontier_subset hf)
    exact ⟨subset_closure hm,fun hi=>hf.2 (interior_mono hsub hi)⟩
  · intro hf
    refine ⟨closure_mono hsub hf.1,?_⟩
    intro hi
    have hO : IsOpen (interior (physicalTail F (n+1))∩(wholeObstacle F n)ᶜ) :=
      isOpen_interior.inter (finiteWholeObstacle_closed (physicalFamily (F.stage (n+1)))).isOpen_compl
    have hOsub : interior (physicalTail F (n+1))∩(wholeObstacle F n)ᶜ⊆oldTail F n := by
      intro y hy
      exact (Aplus_iff_retained_of_not_whole (physicalFamily (F.stage (n+1))) y hy.2).mp
        (interior_subset hy.1)
    exact hf.2 (interior_maximal hOsub hO ⟨hi,hnot⟩)

/-- On the SAME original bottom whole image, an old point which was not in
the explicitly removed foot interior is on the complete remaining free face. -/
theorem bottom_old_not_removed_is_free (F : CofinalFamily R) (n : ℕ)
    (i : BottomIndex (F.stage (n+1)))
    (q : WholeHalfHandleDomain ((physicalFamily (F.stage (n+1))).Sb i).calibrated.base.radius)
    (hold : ((physicalFamily (F.stage (n+1))).Sb i).calibrated.map q∈oldTail F n)
    (hnot : ((physicalFamily (F.stage (n+1))).Sb i).calibrated.map q∉removedFootInteriors F n) :
    ‖(q.1.2:Fin 3→ℝ)‖=((physicalFamily (F.stage (n+1))).Sb i).calibrated.base.radius ∨
      (q.2:ℝ)=1 := by
  by_contra h
  push Not at h
  have hn : ‖(q.1.2:Fin 3→ℝ)‖≤((physicalFamily (F.stage (n+1))).Sb i).calibrated.base.radius := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using q.1.2.property
  apply hnot
  left
  exact mem_iUnion.mpr ⟨i,q,⟨(((physicalFamily (F.stage (n+1))).Sb i).retained q).mp hold,
    lt_of_le_of_ne hn h.1,lt_of_le_of_ne q.2.property.2 h.2⟩,rfl⟩

/-- The identical actual top point reading, using its original saved map. -/
theorem top_old_not_removed_is_free (F : CofinalFamily R) (n : ℕ)
    (i : TopIndex (F.stage (n+1)))
    (q : WholeHalfHandleDomain ((physicalFamily (F.stage (n+1))).St i).calibrated.base.radius)
    (hold : ((physicalFamily (F.stage (n+1))).St i).calibrated.map q∈oldTail F n)
    (hnot : ((physicalFamily (F.stage (n+1))).St i).calibrated.map q∉removedFootInteriors F n) :
    ‖(q.1.2:Fin 3→ℝ)‖=((physicalFamily (F.stage (n+1))).St i).calibrated.base.radius ∨
      (q.2:ℝ)=1 := by
  by_contra h
  push Not at h
  have hn : ‖(q.1.2:Fin 3→ℝ)‖≤((physicalFamily (F.stage (n+1))).St i).calibrated.base.radius := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using q.1.2.property
  apply hnot
  right
  exact mem_iUnion.mpr ⟨i,q,⟨(((physicalFamily (F.stage (n+1))).St i).retained q).mp hold,
    lt_of_le_of_ne hn h.1,lt_of_le_of_ne q.2.property.2 h.2⟩,rfl⟩

/-- The explicit surviving old cut genuinely lies on the new frontier. -/
theorem retainedOldCut_subset_frontier (F : CofinalFamily R) (n : ℕ) :
    retainedOldCut F n⊆frontier (physicalTail F (n+1)) := by
  intro x hx
  by_cases hw : x∈wholeObstacle F n
  · have hold : x∈oldTail F n := (original_retention_topology R (F.k (n+1))).1.frontier_subset hx.1
    obtain ⟨s,hs⟩ := mem_iUnion.mp hw
    cases s with
    | inl i =>
      obtain ⟨q,rfl⟩ := hs
      exact (original_bottom_whole_frontier_iff F n i q).mpr
        (bottom_old_not_removed_is_free F n i q hold hx.2)
    | inr i =>
      obtain ⟨q,rfl⟩ := hs
      exact (original_top_whole_frontier_iff F n i q).mpr
        (top_old_not_removed_is_free F n i q hold hx.2)
  · exact (frontier_iff_off_whole F n x hw).mpr hx.1

/-- True global changed-cut decomposition. Normal rims and roof seams are
retained in BOTH closed pieces where they should be, rather than discarded. -/
theorem frontier_eq_retained_union_free (F : CofinalFamily R) (n : ℕ) :
    frontier (physicalTail F (n+1))=retainedOldCut F n∪remainingFreeFaces F n := by
  apply Set.Subset.antisymm
  · intro x hx
    by_cases hw : x∈wholeObstacle F n
    · right
      obtain ⟨s,hs⟩ := mem_iUnion.mp hw
      cases s with
      | inl i =>
        obtain ⟨q,rfl⟩ := hs
        left
        exact mem_iUnion.mpr ⟨i,q,(original_bottom_whole_frontier_iff F n i q).mp hx,rfl⟩
      | inr i =>
        obtain ⟨q,rfl⟩ := hs
        right
        exact mem_iUnion.mpr ⟨i,q,(original_top_whole_frontier_iff F n i q).mp hx,rfl⟩
    · left
      exact ⟨(frontier_iff_off_whole F n x hw).mp hx,
        fun hr=>hw (removedFootInteriors_subset_whole F n hr)⟩
  · exact union_subset (retainedOldCut_subset_frontier F n) (remainingFreeFaces_subset_frontier F n)

/-- The closed-overlap description is a THEOREM; it is not the definition
of the retained old cut and does not hide the missing attachment geometry. -/
theorem retainedOldCut_eq_frontier_inter (F : CofinalFamily R) (n : ℕ) :
    retainedOldCut F n=frontier (oldTail F n)∩frontier (physicalTail F (n+1)) := by
  apply Set.Subset.antisymm
  · exact fun x hx=>⟨hx.1,retainedOldCut_subset_frontier F n hx⟩
  · intro x hx
    exact ⟨hx.1,fun hr=>hx.2.2 (removedFootInteriors_subset_new_interior F n hr)⟩

/-- Genuine closedness of the literal explicitly cut old boundary. -/
theorem retainedOldCut_isClosed (F : CofinalFamily R) (n : ℕ) : IsClosed (retainedOldCut F n) := by
  rw [retainedOldCut_eq_frontier_inter]
  exact isClosed_frontier.inter isClosed_frontier

/-- Genuine compactness, using the actual new frontier compactness, not a
compactness assumption on the noncompact old tail. -/
theorem retainedOldCut_isCompact (F : CofinalFamily R) (n : ℕ) : IsCompact (retainedOldCut F n) :=
  (physicalFrontier_isCompact F (n+1)).of_isClosed_subset
    (retainedOldCut_isClosed F n) (retainedOldCut_subset_frontier F n)

end Poincare4D.ActualChangedCutAttachment
