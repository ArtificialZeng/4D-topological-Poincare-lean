import SlabStrictWindowChart

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCompactSlabCorners
open ProperCobordism OriginalCountableMorseDecomposition NativeComparisonTransport ActualRegularFootOpenCornerChart

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

theorem actual_mem_top_iff (w : CappedCylinder (U:Set P)) :
    w∈range (top (U:Set P)) ↔ (w.val.2:ℝ)=1 := by
  constructor
  · rintro ⟨q,rfl⟩; rfl
  · intro h
    have hU : w.val.1∈U := by
      rcases w.property with ht|hU
      · change (w.val.2:ℝ)<1 at ht
        linarith
      · exact hU
    refine ⟨⟨w.val.1,hU⟩,?_⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact Subtype.ext h.symm

theorem actualNativeSmoothChart_interval_source (w₀ w : CappedCylinder (U:Set P))
    (hw : w∈(actualNativeSmoothChart w₀).source) :
    w.val.2∈(chartAt (EuclideanHalfSpace 1) w₀.val.2).source := by
  change w∈(chartAt NativeChart5 (w₀ : CappedBoundary.cappedOpen U)).source at hw
  change True ∧ (w.val.1∈(chartAt Euclidean4 w₀.val.1).source ∧
    w.val.2∈(chartAt (EuclideanHalfSpace 1) w₀.val.2).source) at hw
  exact hw.2.2

theorem actualNativeSmoothChart_normal_left (w₀ : CappedCylinder (U:Set P))
    (ht : (w₀.val.2:ℝ)<1) (w : CappedCylinder (U:Set P)) :
    ((actualNativeSmoothChart w₀) w).2.val 0=(w.val.2:ℝ) := by
  change ((chartAt (EuclideanHalfSpace 1) w₀.val.2) w.val.2).val 0=(w.val.2:ℝ)
  rw [Icc_chartedSpaceChartAt_of_le_top ht]
  change (w.val.2:ℝ)-0=(w.val.2:ℝ)
  ring

theorem actualNativeSmoothChart_normal_right (w₀ : CappedCylinder (U:Set P))
    (ht : (w₀.val.2:ℝ)=1) (w : CappedCylinder (U:Set P)) :
    ((actualNativeSmoothChart w₀) w).2.val 0=1-(w.val.2:ℝ) := by
  change ((chartAt (EuclideanHalfSpace 1) w₀.val.2) w.val.2).val 0=1-(w.val.2:ℝ)
  rw [Icc_chartedSpaceChartAt_of_top_le ht.ge]
  rfl

/-- Every actual native point produces an inactive-cut smooth corner
chart. The physical zero set is read from the ORIGINAL interval endpoints;
interior centers are restricted away from both of these endpoints. -/
theorem exists_actual_native_physical_chart (w₀ : CappedCylinder (U:Set P)) :
    ∃ e : PartialDiffeomorph nativeModel cornerModel5 (CappedCylinder (U:Set P)) Corner5 ∞,
    ∃ side : PhysicalSide,
      w₀∈e.source ∧
      (∀w∈e.source,0<(e w).1.val 0) ∧
      (∀w∈e.source,w∈range (bottom (U:Set P)) ↔ side=PhysicalSide.bottom ∧ (e w).2.2.val 0=0) ∧
      (∀w∈e.source,w∈range (top (U:Set P)) ↔ side=PhysicalSide.top ∧ (e w).2.2.val 0=0) ∧
      (side=PhysicalSide.interior → ∀w∈e.source,0<(e w).2.2.val 0) := by
  let A := actualNativeSmoothChart w₀
  let c := 1-(splitFour (A w₀).1).1
  let B := nativeInactiveCutChart c
  let E := A.trans B
  have hA : w₀∈A.source := mem_chart_source NativeChart5 w₀
  have hE : w₀∈E.source := by
    refine ⟨hA,?_⟩
    change 0<(splitFour (A w₀).1).1+c
    dsimp only [c]
    linarith
  have hcut : ∀w∈E.source,0<(E w).1.val 0 := by
    intro w hw
    exact (B.map_source hw.2)
  have hnormal (w : CappedCylinder (U:Set P)) : (E w).2.2.val 0=(A w).2.val 0 :=
    nativeInactiveCutChart_last c (A w)
  by_cases ht : (w₀.val.2:ℝ)<1
  · have hlast (w : CappedCylinder (U:Set P)) : (E w).2.2.val 0=(w.val.2:ℝ) :=
      (hnormal w).trans (actualNativeSmoothChart_normal_left w₀ ht w)
    have hupper (w : CappedCylinder (U:Set P)) (hw : w∈E.source) : (w.val.2:ℝ)<1 := by
      have h := actualNativeSmoothChart_interval_source w₀ w hw.1
      rwa [Icc_chartedSpaceChartAt_of_le_top ht] at h
    by_cases hzero : (w₀.val.2:ℝ)=0
    · refine ⟨E,PhysicalSide.bottom,hE,hcut,?_,?_,?_⟩
      · intro w hw
        rw [native_mem_bottom_iff U w,hlast]
        simp only [true_and]
      · intro w hw
        rw [actual_mem_top_iff]
        constructor
        · intro h; exact False.elim ((hupper w hw).ne h)
        · rintro ⟨h,_⟩; cases h
      · intro h; cases h
    · let V : Set (CappedCylinder (U:Set P)) := {w | 0<(w.val.2:ℝ)}
      have hV : IsOpen V := isOpen_lt continuous_const (by fun_prop)
      let e := DifferentialGeometry.Topology.PartialDiffeomorph.restrict E V hV
      have he (w : CappedCylinder (U:Set P)) : w∈e.source ↔ w∈E.source ∧ w∈V := by
        rfl
      have he₀ : w₀∈e.source := (he w₀).mpr ⟨hE,lt_of_le_of_ne w₀.val.2.property.1 (Ne.symm hzero)⟩
      refine ⟨e,PhysicalSide.interior,he₀,?_,?_,?_,?_⟩
      · intro w hw; exact hcut w ((he w).mp hw).1
      · intro w hw
        rw [native_mem_bottom_iff U w]
        constructor
        · intro h; exact False.elim (((he w).mp hw).2.ne' h)
        · rintro ⟨h,_⟩; cases h
      · intro w hw
        rw [actual_mem_top_iff]
        constructor
        · intro h; exact False.elim ((hupper w ((he w).mp hw).1).ne h)
        · rintro ⟨h,_⟩; cases h
      · intro _ w hw
        change 0<(E w).2.2.val 0
        rw [hlast]
        exact ((he w).mp hw).2
  · have htop : (w₀.val.2:ℝ)=1 := le_antisymm w₀.val.2.property.2 (le_of_not_gt ht)
    have hlast (w : CappedCylinder (U:Set P)) : (E w).2.2.val 0=1-(w.val.2:ℝ) :=
      (hnormal w).trans (actualNativeSmoothChart_normal_right w₀ htop w)
    have hlower (w : CappedCylinder (U:Set P)) (hw : w∈E.source) : 0<(w.val.2:ℝ) := by
      have h := actualNativeSmoothChart_interval_source w₀ w hw.1
      rwa [Icc_chartedSpaceChartAt_of_top_le htop.ge] at h
    refine ⟨E,PhysicalSide.top,hE,hcut,?_,?_,?_⟩
    · intro w hw
      rw [native_mem_bottom_iff U w]
      constructor
      · intro h; exact False.elim ((hlower w hw).ne' h)
      · rintro ⟨h,_⟩; cases h
    · intro w hw
      rw [actual_mem_top_iff,hlast]
      constructor
      · intro h; exact ⟨rfl,by linarith⟩
      · rintro ⟨_,h⟩; linarith
    · intro h; cases h

/-- This includes physical-boundary critical points inside the window.
Only the actual smooth native chart and strict height inequalities enter. -/
theorem exists_actual_strict_window_smooth_corner
    (R : OriginalRealization U) (n m : ℕ) (x₀ : Slab R n m)
    (hx : R.function x₀.val∈Ioo (R.inputs.level n) (R.inputs.level m)) :
    Nonempty (MarkedSlabCornerChart R n m x₀) := by
  obtain ⟨e,side,he,hcut,hbot,htop,hint⟩ := exists_actual_native_physical_chart x₀.val
  exact ⟨markedStrictWindowChart R n m x₀ hx e he side hcut hbot htop hint⟩

end Poincare4D.ActualCompactSlabCorners
