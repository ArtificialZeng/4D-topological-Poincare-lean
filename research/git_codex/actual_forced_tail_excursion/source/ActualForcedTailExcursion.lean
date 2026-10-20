import ActualClosedTailCompactRegion
import RetainedClosedComponents

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.ActualForcedTailExcursion

/-- A real continuous interval curve in the raw set A, anchored in a retained
ambient A-component, lies in a SINGLE physical preimage-retained component.
The passage from raw A to retained A is proved by actual component saturation. -/
theorem continuous_curve_mem_retained_component
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : C(Y, X)) (γ : ℝ → Y) (hγ : Continuous γ) {A : Set X}
    (hanchor : e (γ 0) ∈ RetainedClosedComponents.retained A)
    (hraw : ∀ t ∈ Icc (0 : ℝ) 1, e (γ t) ∈ A) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      γ t ∈ connectedComponentIn
        {y : Y | e y ∈ RetainedClosedComponents.retained A} (γ 0) := by
  have hamb : IsPreconnected ((e ∘ γ) '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image (e ∘ γ) (e.continuous.comp hγ).continuousOn
  have hambient : (e ∘ γ) '' Icc (0 : ℝ) 1 ⊆
      connectedComponentIn A (e (γ 0)) :=
    hamb.subset_connectedComponentIn ⟨0, by constructor <;> norm_num, rfl⟩
      (by rintro _ ⟨t, ht, rfl⟩; exact hraw t ht)
  have hretained : ∀ t ∈ Icc (0 : ℝ) 1,
      e (γ t) ∈ RetainedClosedComponents.retained A := by
    intro t ht
    exact RetainedClosedComponents.component_subset_retained hanchor
      (hambient ⟨t, ht, rfl⟩)
  have hphysical : IsPreconnected (γ '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image γ hγ.continuousOn
  have himage : γ '' Icc (0 : ℝ) 1 ⊆ connectedComponentIn
      {y : Y | e y ∈ RetainedClosedComponents.retained A} (γ 0) :=
    hphysical.subset_connectedComponentIn ⟨0, by constructor <;> norm_num, rfl⟩
      (by rintro _ ⟨t, ht, rfl⟩; exact hretained t ht)
  intro t ht
  exact himage ⟨t, ht, rfl⟩

open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- Distinct physical components of the SAME actual retained bottom tail
force a true interior parameter below the SAME original level. No desired
negative point, smoothness, transversality, or simply connected level is input. -/
theorem exists_bottom_negative_excursion
    (R : OriginalRealization U) (m : ℕ) (p q : P) (γ : ℝ → P)
    (hγ : Continuous γ) (h0 : γ 0 = p) (h1 : γ 1 = q)
    (hp : bottom (U : Set P) p ∈ retainedSet R m)
    (hq : bottom (U : Set P) q ∈ retainedSet R m)
    (hsep : q ∉ connectedComponentIn
      {z : P | bottom (U : Set P) z ∈ retainedSet R m} p) :
    ∃ t ∈ Ioo (0 : ℝ) 1, R.bottom_function (γ t) < R.inputs.level m := by
  by_contra! hnone
  have hpheight : R.inputs.level m ≤ R.bottom_function p := by
    have h := hp.1
    change R.inputs.level m ≤ R.function (bottom (U : Set P) p) at h
    rwa [R.bottom_baseline] at h
  have hqheight : R.inputs.level m ≤ R.bottom_function q := by
    have h := hq.1
    change R.inputs.level m ≤ R.function (bottom (U : Set P) q) at h
    rwa [R.bottom_baseline] at h
  have hnonnegative : ∀ t ∈ Icc (0 : ℝ) 1,
      R.inputs.level m ≤ R.bottom_function (γ t) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, h0]
      exact hpheight
    · rcases eq_or_lt_of_le ht.2 with h' | h'
      · rw [h', h1]
        exact hqheight
      · exact hnone t ⟨h, h'⟩
  have hanchor : bottom (U : Set P) (γ 0) ∈
      RetainedClosedComponents.retained
        {x : CappedCylinder (U : Set P) | R.inputs.level m ≤ R.function x} := by
    change bottom (U : Set P) (γ 0) ∈ retainedSet R m
    rw [h0]
    exact hp
  have hc := continuous_curve_mem_retained_component (bottom (U : Set P)) γ hγ hanchor
    (by
      intro t ht
      change R.inputs.level m ≤ R.function (bottom (U : Set P) (γ t))
      rw [R.bottom_baseline]
      exact hnonnegative t ht) (1 : ℝ) (by constructor <;> norm_num)
  change γ 1 ∈ connectedComponentIn
    {z : P | bottom (U : Set P) z ∈ retainedSet R m} (γ 0) at hc
  rw [h0, h1] at hc
  exact hsep hc

/-- The literal top-end analogue, on the SAME R and SAME original level m. -/
theorem exists_top_negative_excursion
    (R : OriginalRealization U) (m : ℕ) (p q : U) (γ : ℝ → U)
    (hγ : Continuous γ) (h0 : γ 0 = p) (h1 : γ 1 = q)
    (hp : top (U : Set P) p ∈ retainedSet R m)
    (hq : top (U : Set P) q ∈ retainedSet R m)
    (hsep : q ∉ connectedComponentIn
      {z : U | top (U : Set P) z ∈ retainedSet R m} p) :
    ∃ t ∈ Ioo (0 : ℝ) 1, R.top_function (γ t) < R.inputs.level m := by
  by_contra! hnone
  have hpheight : R.inputs.level m ≤ R.top_function p := by
    have h := hp.1
    change R.inputs.level m ≤ R.function (top (U : Set P) p) at h
    rwa [R.top_baseline] at h
  have hqheight : R.inputs.level m ≤ R.top_function q := by
    have h := hq.1
    change R.inputs.level m ≤ R.function (top (U : Set P) q) at h
    rwa [R.top_baseline] at h
  have hnonnegative : ∀ t ∈ Icc (0 : ℝ) 1,
      R.inputs.level m ≤ R.top_function (γ t) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, h0]
      exact hpheight
    · rcases eq_or_lt_of_le ht.2 with h' | h'
      · rw [h', h1]
        exact hqheight
      · exact hnone t ⟨h, h'⟩
  have hanchor : top (U : Set P) (γ 0) ∈
      RetainedClosedComponents.retained
        {x : CappedCylinder (U : Set P) | R.inputs.level m ≤ R.function x} := by
    change top (U : Set P) (γ 0) ∈ retainedSet R m
    rw [h0]
    exact hp
  have hc := continuous_curve_mem_retained_component (top (U : Set P)) γ hγ hanchor
    (by
      intro t ht
      change R.inputs.level m ≤ R.function (top (U : Set P) (γ t))
      rw [R.top_baseline]
      exact hnonnegative t ht) (1 : ℝ) (by constructor <;> norm_num)
  change γ 1 ∈ connectedComponentIn
    {z : U | top (U : Set P) z ∈ retainedSet R m} (γ 0) at hc
  rw [h0, h1] at hc
  exact hsep hc

end Poincare4D.ActualForcedTailExcursion
