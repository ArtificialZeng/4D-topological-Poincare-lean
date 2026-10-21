import ActualSlabMarkedFaces
import ActualLevelTransport
import ActualNativeRegularGap

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSlabCutCollars
open ProperCobordism OriginalCountableMorseDecomposition NativeComparisonTransport
open ActualCompactSlabCorners CountableMorseSupplier ActualIsolatedCriticalValueGap
open RegularCollarAttachment RegularLevelTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- One internally chosen uniform width gives three-stratum regularity in
BOTH inward cut bands of the same original closed slab. The old whole
window is not assumed boundary-regular. -/
theorem exists_actual_cut_regular_bands (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) :
    ∃ ε : ℝ, 0<ε ∧ ε<R.inputs.level m-R.inputs.level n ∧
      (∀t∈Icc (R.inputs.level n) (R.inputs.level n+ε),
        RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function) t) ∧
      (∀t∈Icc (R.inputs.level m-ε) (R.inputs.level m),
        RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function) t) := by
  have hcenter (k : ℕ) :
      RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function) (R.inputs.level k) := by
    refine ⟨?_,?_,?_⟩
    · intro x hx
      exact R.inputs.regular k x ⟨hx.ge,hx.le.trans (R.inputs.lower k).le⟩
    · intro x hx
      exact R.inputs.bottom_regular k x ⟨hx.ge,hx.le.trans (R.inputs.lower k).le⟩
    · intro x hx
      exact R.inputs.top_regular k x ⟨hx.ge,hx.le.trans (R.inputs.lower k).le⟩
  let a := R.inputs.level n
  let b := R.inputs.level m
  obtain ⟨δa,hδa,_,hga⟩ := exists_original_morse_punctured_gap R.data a
  obtain ⟨δb,hδb,_,hgb⟩ := exists_original_morse_punctured_gap R.data b
  let d := min δa (min δb (b-a))
  have hd : 0<d := lt_min hδa (lt_min hδb (sub_pos.mpr hab))
  let ε := d/2
  have hε : 0<ε := half_pos hd
  have hεa : ε<δa := (half_lt_self hd).trans_le (min_le_left _ _)
  have hεb : ε<δb := (half_lt_self hd).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεab : ε<b-a := (half_lt_self hd).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ε,hε,hεab,?_,?_⟩
  · intro t ht
    by_cases h : t=a
    · exact h ▸ hcenter n
    · apply hga t _ h
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]
  · intro t ht
    by_cases h : t=b
    · exact h ▸ hcenter m
    · apply hgb t _ h
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]
      linarith [ht.1]

/-- The EXISTING real global native regular-flow product is instantiated
on both produced narrow bands. Its original end-preserving product data
are outputs, not new hypotheses. Empty cut levels are allowed. -/
theorem exists_actual_cut_product_data (R : OriginalRealization U) (n m : ℕ)
    (hab : R.inputs.level n<R.inputs.level m) :
    ∃ ε : ℝ, ∃ hε : 0<ε,
      ε<R.inputs.level m-R.inputs.level n ∧
      Nonempty (NativeCollarData U R.function (R.inputs.level n) (R.inputs.level n+ε)
        (le_add_of_nonneg_right hε.le)) ∧
      Nonempty (NativeCollarData U R.function (R.inputs.level m-ε) (R.inputs.level m)
        (sub_le_self _ hε.le)) := by
  obtain ⟨ε,hε,hεab,hl,hu⟩ := exists_actual_cut_regular_bands R n m hab
  refine ⟨ε,hε,hεab,?_,?_⟩
  · exact exists_actual_regular_collar_attachment U R.function (R.inputs.level n) (R.inputs.level n+ε)
      R.bottom_function R.top_function R.data.smooth R.data.sublevels R.bottom_baseline R.top_baseline
      (lt_add_of_pos_right _ hε)
      (fun x hx => (hl _ hx).1 x rfl)
      (fun x hx => (hl _ hx).2.1 x rfl)
      (fun x hx => (hl _ hx).2.2 x rfl)
  · exact exists_actual_regular_collar_attachment U R.function (R.inputs.level m-ε) (R.inputs.level m)
      R.bottom_function R.top_function R.data.smooth R.data.sublevels R.bottom_baseline R.top_baseline
      (sub_lt_self _ hε)
      (fun x hx => (hu _ hx).1 x rfl)
      (fun x hx => (hu _ hx).2.1 x rfl)
      (fun x hx => (hu _ hx).2.2 x rfl)

#check @Poincare4D.RegularCollarAttachment.exists_actual_regular_collar_attachment
#check @Poincare4D.RegularLevelTransport.sliceHomeomorph
#check @Poincare4D.RegularLevelTransport.sweep_ends

end Poincare4D.ActualSlabCutCollars
