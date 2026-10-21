import ActualSlabTopLowerCorner
import SlabUpperQuarterCoordinates

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCompactSlabCorners
open ProperCobordism OriginalCountableMorseDecomposition NativeComparisonTransport
open ActualRegularFootOpenCornerChart ActualRegularFootHalfcorner
open OriginalTopRegularFootOpenCorner ActualTopOpenCorner

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- The actual upper-cut/bottom corner retains the original closed stage
and reads the inward cut coordinate b-g, not the reflected physical depth. -/
theorem exists_actual_top_upper_slab_corner
    (R : OriginalRealization U) (n m : ℕ) (hab : R.inputs.level n<R.inputs.level m)
    (p : U) (hp : R.top_function p=R.inputs.level m) :
    ∃ χ : FootCoordinates U,
    ∃ C : OpenPartialHomeomorph (Slab R n m) Corner5,
      p∈χ.source ∧ (∀y∈χ.source,(χ y).1=R.top_function y) ∧
      (⟨top (U:Set P) p,by
        change R.function (top (U:Set P) p)∈Icc (R.inputs.level n) (R.inputs.level m)
        rw [R.top_baseline,hp]; exact ⟨hab.le,le_rfl⟩⟩ : Slab R n m)∈C.source ∧
      (∀w : Slab R n m,w∈C.source ↔
        w.val∈(regularTopFootOpenChart R m p χ).source ∧ R.inputs.level n<R.function w.val) ∧
      (∀w∈C.source,(C w).1.val 0=R.inputs.level m-R.function w.val ∧
        (C w).2.1=(χ ((nativeTopChart p) w.val).1).2 ∧ (C w).2.2.val 0=1-(w.val.val.2:ℝ)) ∧
      (∀u∈C.target,(C.symm u).val=nativeTopInverse
        (χ.symm (R.inputs.level m-u.1.val 0-u.2.2.val 0,u.2.1),
          ⟨u.2.2.val 0,u.2.2.property⟩)) := by
  obtain ⟨D⟩ := exists_original_top_regular_foot_open_corner_chart R m p hp
  let a := R.inputs.level n
  let b := R.inputs.level m
  let e := D.chart.trans (footHeightShift (b-a)).toOpenPartialHomeomorph
  have he (w : CappedCylinder (U:Set P)) : w∈e.source ↔ w∈D.chart.source := by
    change (w∈D.chart.source ∧ True) ↔ _
    tauto
  have hread : ∀w∈e.source,(e w).1.1=R.function w-a := by
    intro w hw
    change (D.chart w).1.1+(b-a)=_
    have h := D.readout w ((he w).mp hw)
    have hh := congrArg (fun q : OpenFootModel => q.1.1) h
    dsimp only [Prod.fst] at hh
    dsimp [b]
    linarith
  have hx₀ : R.function (top (U:Set P) p)∈Icc a b := by
    rw [R.top_baseline,hp]
    exact ⟨hab.le,le_rfl⟩
  let L := closedBandRestriction e R.function a b hread (top (U:Set P) p)
    ((he _).mpr D.point_source) hx₀
  let Q := quarterRightChart (b-a) (sub_pos.mpr hab)
  let C := L.trans Q
  have hL (w : Slab R n m) : w∈L.source ↔ w.val∈e.source :=
    closedBandRestriction_source _ _ _ _ _ _ _ _ w
  have hLv (w : Slab R n m) (hw : w.val∈e.source) : (L w).val=e w.val :=
    closedBandRestriction_apply_val _ _ _ _ _ _ _ _ w hw
  have hsrc (w : Slab R n m) : w∈C.source ↔ w.val∈D.chart.source ∧ a<R.function w.val := by
    change (w∈L.source ∧ L w∈Q.source) ↔ _
    constructor
    · rintro ⟨hw,hq⟩
      have hwe := (hL w).mp hw
      have hq' := (quarterRightChart_source (b-a) (sub_pos.mpr hab) (L w)).mp hq
      rw [hLv w hwe,hread w.val hwe] at hq'
      exact ⟨(he w.val).mp hwe,by linarith⟩
    · rintro ⟨hw,hwa⟩
      have hwe := (he w.val).mpr hw
      refine ⟨(hL w).mpr hwe,?_⟩
      apply (quarterRightChart_source (b-a) (sub_pos.mpr hab) (L w)).mpr
      rw [hLv w hwe,hread w.val hwe]
      linarith
  refine ⟨D.base_chart,C,D.base_source,D.base_height,?_,?_,?_,?_⟩
  · apply (hsrc _).mpr
    refine ⟨D.point_source,?_⟩
    rw [R.top_baseline,hp]
    exact hab
  · intro w
    rw [hsrc w,D.formula]
  · intro w hw
    have hwd := ((hsrc w).mp hw).1
    have hwe := (he w.val).mpr hwd
    have hq := quarterRightChart_readout (b-a) (sub_pos.mpr hab) (L w)
    rw [hLv w hwe] at hq
    have hd := D.readout w.val hwd
    refine ⟨?_,?_,?_⟩
    · have hh := hread w.val hwe
      change (Q (L w)).1.val 0=b-R.function w.val
      linarith [hq.1]
    · exact hq.2.1.trans (congrArg (fun q : OpenFootModel => q.1.2) hd)
    · exact hq.2.2.trans (congrArg (fun q : OpenFootModel => (q.2:ℝ)) hd)
  · intro u hu
    have hinv := closedBandRestriction_inverse_val e R.function a b hread
      (top (U:Set P) p) ((he _).mpr D.point_source) hx₀ (Q.symm u) hu.2
    have hqinv := quarterRightChart_inverse_readout (b-a) (sub_pos.mpr hab) u hu.1
    change (L.symm (Q.symm u)).val=_
    rw [hinv,hqinv]
    change D.chart.symm (((b-a-u.1.val 0)-(b-a),u.2.1),⟨u.2.2.val 0,u.2.2.property⟩)=_
    rw [D.inverse_formula]
    congr 1
    apply Prod.ext
    · congr 1
      apply Prod.ext
      · dsimp [b];ring
      · rfl
    · rfl

end Poincare4D.ActualCompactSlabCorners
