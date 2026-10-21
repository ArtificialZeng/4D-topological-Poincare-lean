import ActualOriginalWholeFreeFrontier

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

/-- The exact original old tail at the stage whose physical handles are
used to construct the SAME next new tail. -/
abbrev oldTail (F : CofinalFamily R) (n : ℕ) : Set (CappedCylinder (U:Set P)) :=
  retainedSet R (F.k (n+1))

/-- Complete closed whole images, from the SAME selected coherent physical family. -/
abbrev wholeObstacle (F : CofinalFamily R) (n : ℕ) :=
  finiteWholeObstacle (physicalFamily (F.stage (n+1)))

/-- Open relative interior of either full bottom foot, including original
clock zero. Sup norm, original radius and original clock remain unchanged. -/
def bottomFootInterior (F : CofinalFamily R) (n : ℕ)
    (i : BottomIndex (F.stage (n+1))) : Set (CappedCylinder (U:Set P)) :=
  ((physicalFamily (F.stage (n+1))).Sb i).calibrated.map ''
    {q | ((q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1) ∧
      ‖(q.1.2:Fin 3→ℝ)‖<((physicalFamily (F.stage (n+1))).Sb i).calibrated.base.radius ∧
      (q.2:ℝ)<1}

/-- The identical original top foot interior, still including clock zero. -/
def topFootInterior (F : CofinalFamily R) (n : ℕ)
    (i : TopIndex (F.stage (n+1))) : Set (CappedCylinder (U:Set P)) :=
  ((physicalFamily (F.stage (n+1))).St i).calibrated.map ''
    {q | ((q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1) ∧
      ‖(q.1.2:Fin 3→ℝ)‖<((physicalFamily (F.stage (n+1))).St i).calibrated.base.radius ∧
      (q.2:ℝ)<1}

/-- Precisely the actual old foot interiors removed when changing the cut.
Normal rims and the roof are deliberately not removed. -/
def removedFootInteriors (F : CofinalFamily R) (n : ℕ) : Set (CappedCylinder (U:Set P)) :=
  (⋃i,bottomFootInterior F n i)∪(⋃j,topFootInterior F n j)

/-- Actual surviving old cut, defined from the OLD frontier and explicit
original foot coordinates; no reference to the new frontier occurs here. -/
def retainedOldCut (F : CofinalFamily R) (n : ℕ) : Set (CappedCylinder (U:Set P)) :=
  frontier (oldTail F n)\removedFootInteriors F n

/-- Complete remaining free face of each original bottom whole map. -/
def bottomFreeFace (F : CofinalFamily R) (n : ℕ)
    (i : BottomIndex (F.stage (n+1))) : Set (CappedCylinder (U:Set P)) :=
  ((physicalFamily (F.stage (n+1))).Sb i).calibrated.map ''
    {q | ‖(q.1.2:Fin 3→ℝ)‖=((physicalFamily (F.stage (n+1))).Sb i).calibrated.base.radius ∨
      (q.2:ℝ)=1}

/-- Complete remaining free face of each original top whole map. -/
def topFreeFace (F : CofinalFamily R) (n : ℕ)
    (i : TopIndex (F.stage (n+1))) : Set (CappedCylinder (U:Set P)) :=
  ((physicalFamily (F.stage (n+1))).St i).calibrated.map ''
    {q | ‖(q.1.2:Fin 3→ℝ)‖=((physicalFamily (F.stage (n+1))).St i).calibrated.base.radius ∨
      (q.2:ℝ)=1}

/-- All actual original remaining attaching faces, with no seam discarded. -/
def remainingFreeFaces (F : CofinalFamily R) (n : ℕ) : Set (CappedCylinder (U:Set P)) :=
  (⋃i,bottomFreeFace F n i)∪(⋃j,topFreeFace F n j)

theorem removedFootInteriors_subset_whole (F : CofinalFamily R) (n : ℕ) :
    removedFootInteriors F n⊆wholeObstacle F n := by
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨Sum.inl i,mem_range_self q⟩
  · obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨Sum.inr i,mem_range_self q⟩

/-- A removed original foot-interior point is genuinely in the ambient
interior of the NEW cut, even when its original clock is zero. -/
theorem removedFootInteriors_subset_new_interior (F : CofinalFamily R) (n : ℕ) :
    removedFootInteriors F n⊆interior (physicalTail F (n+1)) := by
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp hx
    exact bottom_mem_interior_Aplus R (physicalFamily (F.stage (n+1))) i
      (bottomStageDerivativeSigns (F.stage (n+1)) i).1
      (bottomStageDerivativeSigns (F.stage (n+1)) i).2 q hq.2.1 hq.2.2
  · obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp hx
    exact top_mem_interior_Aplus R (physicalFamily (F.stage (n+1))) i
      (topStageDerivativeSigns (F.stage (n+1)) i).1
      (topStageDerivativeSigns (F.stage (n+1)) i).2 q hq.2.1 hq.2.2

/-- Every complete remaining free face really belongs to the SAME new frontier. -/
theorem remainingFreeFaces_subset_frontier (F : CofinalFamily R) (n : ℕ) :
    remainingFreeFaces F n⊆frontier (physicalTail F (n+1)) := by
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp hx
    exact (original_bottom_whole_frontier_iff F n i q).mpr hq
  · obtain ⟨i,q,hq,rfl⟩ := mem_iUnion.mp hx
    exact (original_top_whole_frontier_iff F n i q).mpr hq

end Poincare4D.ActualChangedCutAttachment
