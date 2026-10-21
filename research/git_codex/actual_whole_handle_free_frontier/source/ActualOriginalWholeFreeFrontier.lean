import ActualWholeFreeFrontierNecessary
import ActualBottomWholeFreeFrontier
import ActualTopWholeFreeFrontier

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualWholeHandleFreeFrontier
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  OriginalFinitePi0Augmentation OriginalFiniteProperCollapse ActualPhysicalStageRefinement
  ActualCofinalFiniteAugmentation ActualCofinalPhysicalHalfhandles ActualStrictPhysicalTails
  ActualWholeHalfhandleTailAdjunction ActualNativeHalfhandlePhysicalFaces
  ActualWholeCalibratedHalfhandle ActualStrictHalfhandleInterior

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

/-- Exact free-frontier identification on the SAME original bottom whole
map. The actual physical zero face and axial feet are not extra free faces. -/
theorem original_bottom_whole_frontier_iff (F : CofinalFamily R) (n : ℕ)
    (i : BottomIndex (F.stage (n+1)))
    (q : WholeHalfHandleDomain ((physicalFamily (F.stage (n+1))).Sb i).calibrated.base.radius) :
    ((physicalFamily (F.stage (n+1))).Sb i).calibrated.map q∈frontier (physicalTail F (n+1)) ↔
      ‖(q.1.2:Fin 3→ℝ)‖=((physicalFamily (F.stage (n+1))).Sb i).calibrated.base.radius ∨ (q.2:ℝ)=1 := by
  constructor
  · exact original_bottom_frontier_normal_or_roof F n i q
  · exact bottom_normal_or_roof_mem_frontier (physicalRefinement (F.stage (n+1))) i
      (fun k=>(bottomStageDerivativeSigns (F.stage (n+1)) k).1)
      (fun k=>(bottomStageDerivativeSigns (F.stage (n+1)) k).2) q

/-- Literal actual-W intersection with the complete original bottom whole
image equals the image of its remaining normal/roof frontier. -/
theorem original_bottom_frontier_inter_whole (F : CofinalFamily R) (n : ℕ)
    (i : BottomIndex (F.stage (n+1))) :
    frontier (physicalTail F (n+1))∩range ((physicalFamily (F.stage (n+1))).Sb i).calibrated.map =
      ((physicalFamily (F.stage (n+1))).Sb i).calibrated.map ''
        {q | ‖(q.1.2:Fin 3→ℝ)‖=((physicalFamily (F.stage (n+1))).Sb i).calibrated.base.radius ∨ (q.2:ℝ)=1} := by
  ext x
  constructor
  · rintro ⟨hf,⟨q,rfl⟩⟩
    exact ⟨q,(original_bottom_whole_frontier_iff F n i q).mp hf,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨(original_bottom_whole_frontier_iff F n i q).mpr hq,mem_range_self q⟩

/-- The distinguished physical bottom face intersects the remaining frontier
in exactly the original normal-cube boundary at original clock zero. This
uses the SAME map and SAME zero labels as the full attachment face. -/
theorem original_bottom_physical_frontier_inter_whole (F : CofinalFamily R) (n : ℕ)
    (i : BottomIndex (F.stage (n+1))) :
    (frontier (physicalTail F (n+1))∩range ((physicalFamily (F.stage (n+1))).Sb i).calibrated.map)∩range (bottom (U:Set P)) =
      ((physicalFamily (F.stage (n+1))).Sb i).calibrated.map ''
        {q | ‖(q.1.2:Fin 3→ℝ)‖=((physicalFamily (F.stage (n+1))).Sb i).calibrated.base.radius ∧ (q.2:ℝ)=0} := by
  ext x
  constructor
  · rintro ⟨⟨hf,⟨q,rfl⟩⟩,he⟩
    have hzero := (((physicalFamily (F.stage (n+1))).Sb i).calibrated.mem_bottom_iff q).mp he
    refine ⟨q,⟨?_,hzero⟩,rfl⟩
    rcases (original_bottom_whole_frontier_iff F n i q).mp hf with hn | hs
    · exact hn
    · exfalso; linarith
  · rintro ⟨q,⟨hn,hs⟩,rfl⟩
    exact ⟨⟨(original_bottom_whole_frontier_iff F n i q).mpr (Or.inl hn),mem_range_self q⟩,
      (((physicalFamily (F.stage (n+1))).Sb i).calibrated.mem_bottom_iff q).mpr hs⟩

/-- The same complete bottom whole image, and hence all of its remaining
free frontier, misses the opposite literal physical top end. -/
theorem original_bottom_whole_misses_opposite (F : CofinalFamily R) (n : ℕ)
    (i : BottomIndex (F.stage (n+1))) :
    Disjoint (range ((physicalFamily (F.stage (n+1))).Sb i).calibrated.map) (range (top (U:Set P))) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨q,rfl⟩ hx
  exact ((physicalFamily (F.stage (n+1))).Sb i).calibrated.not_top q hx

/-- Exact free-frontier identification on the SAME original top whole
map. The actual physical zero face and axial feet are not extra free faces. -/
theorem original_top_whole_frontier_iff (F : CofinalFamily R) (n : ℕ)
    (i : TopIndex (F.stage (n+1)))
    (q : WholeHalfHandleDomain ((physicalFamily (F.stage (n+1))).St i).calibrated.base.radius) :
    ((physicalFamily (F.stage (n+1))).St i).calibrated.map q∈frontier (physicalTail F (n+1)) ↔
      ‖(q.1.2:Fin 3→ℝ)‖=((physicalFamily (F.stage (n+1))).St i).calibrated.base.radius ∨ (q.2:ℝ)=1 := by
  constructor
  · exact original_top_frontier_normal_or_roof F n i q
  · exact top_normal_or_roof_mem_frontier (physicalRefinement (F.stage (n+1))) i
      (fun k=>(topStageDerivativeSigns (F.stage (n+1)) k).1)
      (fun k=>(topStageDerivativeSigns (F.stage (n+1)) k).2) q

/-- Literal actual-W intersection with the complete original top whole
image equals the image of its remaining normal/roof frontier. -/
theorem original_top_frontier_inter_whole (F : CofinalFamily R) (n : ℕ)
    (i : TopIndex (F.stage (n+1))) :
    frontier (physicalTail F (n+1))∩range ((physicalFamily (F.stage (n+1))).St i).calibrated.map =
      ((physicalFamily (F.stage (n+1))).St i).calibrated.map ''
        {q | ‖(q.1.2:Fin 3→ℝ)‖=((physicalFamily (F.stage (n+1))).St i).calibrated.base.radius ∨ (q.2:ℝ)=1} := by
  ext x
  constructor
  · rintro ⟨hf,⟨q,rfl⟩⟩
    exact ⟨q,(original_top_whole_frontier_iff F n i q).mp hf,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨(original_top_whole_frontier_iff F n i q).mpr hq,mem_range_self q⟩

/-- The distinguished physical top face intersects the remaining frontier
in exactly the original normal-cube boundary at original clock zero. This
uses the SAME map and SAME zero labels as the full attachment face. -/
theorem original_top_physical_frontier_inter_whole (F : CofinalFamily R) (n : ℕ)
    (i : TopIndex (F.stage (n+1))) :
    (frontier (physicalTail F (n+1))∩range ((physicalFamily (F.stage (n+1))).St i).calibrated.map)∩range (top (U:Set P)) =
      ((physicalFamily (F.stage (n+1))).St i).calibrated.map ''
        {q | ‖(q.1.2:Fin 3→ℝ)‖=((physicalFamily (F.stage (n+1))).St i).calibrated.base.radius ∧ (q.2:ℝ)=0} := by
  ext x
  constructor
  · rintro ⟨⟨hf,⟨q,rfl⟩⟩,he⟩
    have hzero := (((physicalFamily (F.stage (n+1))).St i).calibrated.mem_top_iff q).mp he
    refine ⟨q,⟨?_,hzero⟩,rfl⟩
    rcases (original_top_whole_frontier_iff F n i q).mp hf with hn | hs
    · exact hn
    · exfalso; linarith
  · rintro ⟨q,⟨hn,hs⟩,rfl⟩
    exact ⟨⟨(original_top_whole_frontier_iff F n i q).mpr (Or.inl hn),mem_range_self q⟩,
      (((physicalFamily (F.stage (n+1))).St i).calibrated.mem_top_iff q).mpr hs⟩

/-- The same complete top whole image, and hence all of its remaining
free frontier, misses the opposite literal physical bottom end. -/
theorem original_top_whole_misses_opposite (F : CofinalFamily R) (n : ℕ)
    (i : TopIndex (F.stage (n+1))) :
    Disjoint (range ((physicalFamily (F.stage (n+1))).St i).calibrated.map) (range (bottom (U:Set P))) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨q,rfl⟩ hx
  exact ((physicalFamily (F.stage (n+1))).St i).calibrated.not_bottom q hx

end Poincare4D.ActualWholeHandleFreeFrontier
