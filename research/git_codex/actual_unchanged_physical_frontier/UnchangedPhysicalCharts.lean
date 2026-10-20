import ActualRegularFootOpenCornerChart
import OriginalTopRegularFootOpenCorner
import ActualRetainedNeighborhood

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualUnchangedPhysicalFrontier
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ActualOpenHalfhandleFootPairChart ActualRegularFootOpenCornerChart
  OriginalTopRegularFootOpenCorner ActualTopOpenCorner

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- At a retained bottom level point, the actual original regular chart is
restricted to the existing retention neighborhood and the complement of a
closed geometric obstacle. Both its height and its literal physical normal
are preserved. No local raw-tail equality is assumed. -/
theorem exists_bottom_chart_avoiding_closed (R : OriginalRealization U) (n : ℕ)
    (p : P) (hret : bottom (U:Set P) p∈retainedSet R n)
    (hlevel : R.function (bottom (U:Set P) p)=R.inputs.level n)
    (C : Set (CappedCylinder (U:Set P))) (hC : IsClosed C)
    (hpC : bottom (U:Set P) p∉C) :
    ∃ D : OriginalFootOpenCornerData R n p,
      ∃ V : Set (CappedCylinder (U:Set P)), ∃ hV : IsOpen V, retainedSet R n⊆V ∧
      ∃ φ : OpenPartialHomeomorph OpenFootModel (CappedCylinder (U:Set P)),
        φ=(D.chart.restrOpen (V∩Cᶜ) (hV.inter hC.isOpen_compl)).symm ∧
        bottom (U:Set P) p∈φ.target ∧
        ∀ y∈φ.source, φ y∉C ∧
          (φ y∈retainedSet R n ↔ 0≤y.1.1) ∧
          (φ y∈range (bottom (U:Set P)) ↔ (y.2:ℝ)=0) ∧
          φ y∉range (top (U:Set P)) := by
  obtain ⟨D⟩ := exists_original_regular_foot_open_corner_chart R n p
    ((R.bottom_baseline p).symm.trans hlevel)
  obtain ⟨V,hV,hsub,hraw⟩ := exists_actual_retention_neighborhood R n
  let e := D.chart.restrOpen (V∩Cᶜ) (hV.inter hC.isOpen_compl)
  let φ := e.symm
  refine ⟨D,V,hV,hsub,φ,rfl,?_,?_⟩
  · exact ⟨D.point_source,hsub hret,hpC⟩
  · intro y hy
    have hw : φ y∈D.chart.source ∧ φ y∈V∩Cᶜ := e.map_target hy
    have hid : D.chart (φ y)=y := e.right_inv hy
    have hh : y.1.1=R.function (φ y)-R.inputs.level n := by
      have hr := congrArg (fun q : OpenFootModel=>q.1.1) (D.readout (φ y) hw.1)
      rw [hid] at hr
      exact hr
    have hb := D.bottom_iff (φ y)
    rw [hid] at hb
    refine ⟨hw.2.2,?_,hb,?_⟩
    · rw [hraw (φ y) hw.2.1]
      exact ⟨fun h=>by linarith,fun h=>by linarith⟩
    · have hsmall := ((D.source_iff (φ y)).mp hw.1).2.2
      rintro ⟨q,hq⟩
      have ht := congrArg (fun w : CappedCylinder (U:Set P)=>(w.val.2:ℝ)) hq
      change (1:ℝ)=((φ y).val.2:ℝ) at ht
      linarith

/-- Top mirror: the model's second nonnegative coordinate is the actual
inward depth 1-clock at the literal U-valued top physical end. -/
theorem exists_top_chart_avoiding_closed (R : OriginalRealization U) (n : ℕ)
    (p : U) (hret : top (U:Set P) p∈retainedSet R n)
    (hlevel : R.function (top (U:Set P) p)=R.inputs.level n)
    (C : Set (CappedCylinder (U:Set P))) (hC : IsClosed C)
    (hpC : top (U:Set P) p∉C) :
    ∃ D : OriginalTopFootOpenCornerData R n p,
      ∃ V : Set (CappedCylinder (U:Set P)), ∃ hV : IsOpen V, retainedSet R n⊆V ∧
      ∃ φ : OpenPartialHomeomorph TopOpenModel (CappedCylinder (U:Set P)),
        φ=(D.chart.restrOpen (V∩Cᶜ) (hV.inter hC.isOpen_compl)).symm ∧
        top (U:Set P) p∈φ.target ∧
        ∀ y∈φ.source, φ y∉C ∧
          (φ y∈retainedSet R n ↔ 0≤y.1.1) ∧
          (φ y∈range (top (U:Set P)) ↔ (y.2:ℝ)=0) ∧
          φ y∉range (bottom (U:Set P)) := by
  obtain ⟨D⟩ := exists_original_top_regular_foot_open_corner_chart R n p
    ((R.top_baseline p).symm.trans hlevel)
  obtain ⟨V,hV,hsub,hraw⟩ := exists_actual_retention_neighborhood R n
  let e := D.chart.restrOpen (V∩Cᶜ) (hV.inter hC.isOpen_compl)
  let φ := e.symm
  refine ⟨D,V,hV,hsub,φ,rfl,?_,?_⟩
  · exact ⟨D.point_source,hsub hret,hpC⟩
  · intro y hy
    have hw : φ y∈D.chart.source ∧ φ y∈V∩Cᶜ := e.map_target hy
    have hid : D.chart (φ y)=y := e.right_inv hy
    have hh : y.1.1=R.function (φ y)-R.inputs.level n := by
      have hr := congrArg (fun q : TopOpenModel=>q.1.1) (D.readout (φ y) hw.1)
      rw [hid] at hr
      exact hr
    have hb := D.top_iff (φ y) hw.1
    rw [hid] at hb
    refine ⟨hw.2.2,?_,hb,?_⟩
    · rw [hraw (φ y) hw.2.1]
      exact ⟨fun h=>by linarith,fun h=>by linarith⟩
    · obtain ⟨_hN,hU,hsmall,_hχ⟩ := (D.source_iff (φ y)).mp hw.1
      rintro ⟨q,hq⟩
      have ht := congrArg (fun w : CappedCylinder (U:Set P)=>(w.val.2:ℝ)) hq
      change (0:ℝ)=((φ y).val.2:ℝ) at ht
      linarith

end Poincare4D.ActualUnchangedPhysicalFrontier
