import SlabQuarterCoordinates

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

/-- The ACTUAL closed-slab chart at a lower-cut/physical-bottom corner.
The old open foot chart is reused; closed-band restriction and the true
interval endpoint chart supply the new second boundary. Whole source and
inverse formulas retain the original g and actual native time. -/
theorem exists_actual_top_lower_slab_corner
    (R : OriginalRealization U) (n m : ℕ) (hab : R.inputs.level n<R.inputs.level m)
    (p : U) (hp : R.top_function p=R.inputs.level n) :
    ∃ χ : FootCoordinates U,
    ∃ C : OpenPartialHomeomorph (Slab R n m) Corner5,
      p∈χ.source ∧ (∀y∈χ.source,(χ y).1=R.top_function y) ∧
      (⟨top (U:Set P) p,by change R.function (top (U:Set P) p)∈Icc (R.inputs.level n) (R.inputs.level m); rw [R.top_baseline,hp]; exact ⟨le_rfl,hab.le⟩⟩ : Slab R n m)∈C.source ∧
      (∀w : Slab R n m,w∈C.source ↔
        w.val∈(regularTopFootOpenChart R n p χ).source ∧ R.function w.val<R.inputs.level m) ∧
      (∀w∈C.source,(C w).1.val 0=R.function w.val-R.inputs.level n ∧
        (C w).2.1=(χ ((nativeTopChart p) w.val).1).2 ∧ (C w).2.2.val 0=1-(w.val.val.2:ℝ)) ∧
      (∀u∈C.target,(C.symm u).val=nativeTopInverse
        (χ.symm (R.inputs.level n+u.1.val 0-u.2.2.val 0,u.2.1),
          ⟨u.2.2.val 0,u.2.2.property⟩)) := by
  obtain ⟨D⟩ := exists_original_top_regular_foot_open_corner_chart R n p hp
  let a := R.inputs.level n
  let b := R.inputs.level m
  have hread : ∀w∈D.chart.source,(D.chart w).1.1=R.function w-a := by
    intro w hw
    rw [D.readout w hw]
  have hx₀ : R.function (top (U:Set P) p)∈Icc a b := by
    rw [R.top_baseline,hp]
    exact ⟨le_rfl,hab.le⟩
  let L := closedBandRestriction D.chart R.function a b hread (top (U:Set P) p)
    D.point_source hx₀
  let Q := quarterLeftChart (b-a) (sub_pos.mpr hab)
  let C := L.trans Q
  have hL (w : Slab R n m) : w∈L.source ↔ w.val∈D.chart.source :=
    closedBandRestriction_source _ _ _ _ _ _ _ _ w
  have hLv (w : Slab R n m) (hw : w.val∈D.chart.source) : (L w).val=D.chart w.val :=
    closedBandRestriction_apply_val _ _ _ _ _ _ _ _ w hw
  have hsrc (w : Slab R n m) : w∈C.source ↔ w.val∈D.chart.source ∧ R.function w.val<b := by
    change (w∈L.source ∧ L w∈Q.source) ↔ _
    constructor
    · rintro ⟨hw,hq⟩
      have he := (hL w).mp hw
      have hq' := (quarterLeftChart_source (b-a) (sub_pos.mpr hab) (L w)).mp hq
      rw [hLv w he,hread w.val he] at hq'
      exact ⟨he,by linarith⟩
    · rintro ⟨hw,hwb⟩
      refine ⟨(hL w).mpr hw,?_⟩
      apply (quarterLeftChart_source (b-a) (sub_pos.mpr hab) (L w)).mpr
      rw [hLv w hw,hread w.val hw]
      linarith
  refine ⟨D.base_chart,C,D.base_source,D.base_height,?_,?_,?_,?_⟩
  · apply (hsrc _).mpr
    refine ⟨D.point_source,?_⟩
    rw [R.top_baseline,hp]
    exact hab
  · intro w
    rw [hsrc w,D.formula]
  · intro w hw
    have he := ((hsrc w).mp hw).1
    have hq := quarterLeftChart_readout (b-a) (sub_pos.mpr hab) (L w)
    rw [hLv w he,D.readout w.val he] at hq
    exact hq
  · intro u hu
    have hqu : u∈Q.target := hu.1
    have hlu : Q.symm u∈L.target := hu.2
    have hinv := closedBandRestriction_inverse_val D.chart R.function a b hread
      (top (U:Set P) p) D.point_source hx₀ (Q.symm u) hlu
    have hqinv := quarterLeftChart_inverse_readout (b-a) (sub_pos.mpr hab) u hqu
    change (L.symm (Q.symm u)).val=_
    rw [hinv,hqinv,D.inverse_formula]

end Poincare4D.ActualCompactSlabCorners
