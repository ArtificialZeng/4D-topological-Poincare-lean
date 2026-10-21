import ActualChangedCutFrontier
import ClosedFeetAdjunction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualChangedCutAdjunction
open NativeArcNormalLift NativeSmoothEndCollar ActualWholeHalfhandleAmbientFeet
  ActualOpenHalfhandleFootPairChart ActualWholeHandleFreeFrontier

/-- The ENTIRE chosen actual foot, including its normal/roof edges and
physical clock zero, lies on the OLD frontier. This is derived from the
original pair chart; it is not an assumed seam or a new chart choice. -/
theorem full_foot_mem_old_frontier
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    (old : PartialDiffeomorph arcEndModel J ArcEndParameters X ∞)
    (A : Set X) (r c : ℝ) (B : OpenFootPairChart old A r c)
    (hc : c=0 ∨ c=1) (y : FootParameters r) :
    B.chart (footAmbient c y)∈frontier A := by
  let z := footAmbient c y
  have hz : z∈B.chart.source := (B.whole_foot y).1
  have hm : B.chart z∈A := (B.retained_iff z hz).mpr (by
    change (if c=0 then c≤0 else 1≤c)
    rcases hc with rfl | rfl <;> norm_num)
  have haxis : z.1.1∈Icc (0:ℝ) 1 := by
    change c∈Icc (0:ℝ) 1
    rcases hc with rfl | rfl <;> constructor <;> norm_num
  apply frontier_of_chart_escape B.chart.toOpenPartialHomeomorph A z hz hm
    (escapePath z) (escapePath_zero z)
  intro t ht hsource hmem
  have ha := escapePath_axis z haxis t ht
  have hr := (B.retained_iff (escapePath z t) hsource).mp hmem
  by_cases hzero : c=0
  · simp only [hzero,ite_true] at hr
    exact (not_le_of_gt ha.1) hr
  · simp only [hzero,ite_false] at hr
    exact (not_le_of_gt ha.2) hr

open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  OriginalFinitePi0Augmentation OriginalFiniteProperCollapse ActualPhysicalStageRefinement
  ActualCofinalFiniteAugmentation ActualCofinalPhysicalHalfhandles ActualStrictPhysicalTails
  ActualWholeHalfhandleTailAdjunction ActualNativeHalfhandlePhysicalFaces
  ActualWholeCalibratedHalfhandle ActualStrictHalfhandleInterior ActualChangedCutAttachment
  ActualWholeHalfhandleNativeExtension ActualClosedCompactComponentDeletion

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

/-- Exact original bottom whole-map reading of the OLD frontier. -/
theorem original_bottom_old_frontier_iff_feet (F : CofinalFamily R) (n : ℕ)
    (i : BottomIndex (F.stage (n+1)))
    (q : WholeHalfHandleDomain ((physicalFamily (F.stage (n+1))).Sb i).calibrated.base.radius) :
    ((physicalFamily (F.stage (n+1))).Sb i).calibrated.map q∈frontier (oldTail F n) ↔
      (q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1 := by
  constructor
  · intro hf
    exact (((physicalFamily (F.stage (n+1))).Sb i).retained q).mp
      ((original_retention_topology R (F.k (n+1))).1.frontier_subset hf)
  · intro hfeet
    let D := F.stage (n+1)
    let B := stageBottomFoot D i (q.1.1:ℝ) hfeet
    have hb := full_foot_mem_old_frontier ((physicalFamily (F.stage (n+1))).Sb i).chart (oldTail F n)
      ((physicalFamily (F.stage (n+1))).Sb i).calibrated.base.radius (q.1.1:ℝ) B hfeet (q.1.2,q.2)
    have he : B.chart (wholeAmbientParameters q)=((physicalFamily (F.stage (n+1))).Sb i).calibrated.map q :=
      (B.whole_foot (q.1.2,q.2)).2.1.trans (((physicalFamily (F.stage (n+1))).Sb i).restriction q)
    change B.chart (wholeAmbientParameters q)∈frontier (oldTail F n) at hb
    rwa [he] at hb

/-- The actual old/new seam of the original bottom free face is exactly
its two original axial feet, including every normal rim/roof corner. -/
theorem original_bottom_free_mem_retained_iff_feet (F : CofinalFamily R) (n : ℕ)
    (i : BottomIndex (F.stage (n+1)))
    (q : WholeHalfHandleDomain ((physicalFamily (F.stage (n+1))).Sb i).calibrated.base.radius)
    (hfree : ‖(q.1.2:Fin 3→ℝ)‖=((physicalFamily (F.stage (n+1))).Sb i).calibrated.base.radius ∨ (q.2:ℝ)=1) :
    ((physicalFamily (F.stage (n+1))).Sb i).calibrated.map q∈retainedOldCut F n ↔
      (q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1 := by
  rw [retainedOldCut_eq_frontier_inter]
  exact and_iff_left ((original_bottom_whole_frontier_iff F n i q).mpr hfree) |>.trans
    (original_bottom_old_frontier_iff_feet F n i q)

/-- Exact original top whole-map reading of the OLD frontier. -/
theorem original_top_old_frontier_iff_feet (F : CofinalFamily R) (n : ℕ)
    (i : TopIndex (F.stage (n+1)))
    (q : WholeHalfHandleDomain ((physicalFamily (F.stage (n+1))).St i).calibrated.base.radius) :
    ((physicalFamily (F.stage (n+1))).St i).calibrated.map q∈frontier (oldTail F n) ↔
      (q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1 := by
  constructor
  · intro hf
    exact (((physicalFamily (F.stage (n+1))).St i).retained q).mp
      ((original_retention_topology R (F.k (n+1))).1.frontier_subset hf)
  · intro hfeet
    let D := F.stage (n+1)
    let B := stageTopFoot D i (q.1.1:ℝ) hfeet
    have hb := full_foot_mem_old_frontier ((physicalFamily (F.stage (n+1))).St i).chart (oldTail F n)
      ((physicalFamily (F.stage (n+1))).St i).calibrated.base.radius (q.1.1:ℝ) B hfeet (q.1.2,q.2)
    have he : B.chart (wholeAmbientParameters q)=((physicalFamily (F.stage (n+1))).St i).calibrated.map q :=
      (B.whole_foot (q.1.2,q.2)).2.1.trans (((physicalFamily (F.stage (n+1))).St i).restriction q)
    change B.chart (wholeAmbientParameters q)∈frontier (oldTail F n) at hb
    rwa [he] at hb

/-- The actual old/new seam of the original top free face is exactly
its two original axial feet, including every normal rim/roof corner. -/
theorem original_top_free_mem_retained_iff_feet (F : CofinalFamily R) (n : ℕ)
    (i : TopIndex (F.stage (n+1)))
    (q : WholeHalfHandleDomain ((physicalFamily (F.stage (n+1))).St i).calibrated.base.radius)
    (hfree : ‖(q.1.2:Fin 3→ℝ)‖=((physicalFamily (F.stage (n+1))).St i).calibrated.base.radius ∨ (q.2:ℝ)=1) :
    ((physicalFamily (F.stage (n+1))).St i).calibrated.map q∈retainedOldCut F n ↔
      (q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1 := by
  rw [retainedOldCut_eq_frontier_inter]
  exact and_iff_left ((original_top_whole_frontier_iff F n i q).mpr hfree) |>.trans
    (original_top_old_frontier_iff_feet F n i q)

end Poincare4D.ActualChangedCutAdjunction
