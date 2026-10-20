import RetainedSignScalar
import OriginalRetainedParameterLoci

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.ActualRetainedComplementIntervals
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- Complete literal bottom retained-complement intervals, including compact
raw-tail islands. The actual retained feet, original level equalities and
ORIGINAL scalar derivative signs are produced, not supplied. -/
theorem exists_bottom_retained_complement_intervals
    (R : OriginalRealization U) (m : ℕ) (γ : ℝ → P)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Euclidean4) ∞ γ)
    (hp : bottom (U : Set P) (γ 0) ∈ retainedSet R m)
    (hq : bottom (U : Set P) (γ 1) ∈ retainedSet R m)
    (h0 : R.inputs.level m < R.bottom_function (γ 0))
    (h1 : R.inputs.level m < R.bottom_function (γ 1))
    (htrans : ∀ t ∈ Icc (0 : ℝ) 1,
      R.bottom_function (γ t) = R.inputs.level m →
        deriv (fun s => R.bottom_function (γ s)) t ≠ 0) :
    ∃ (N : ℕ) (l r : Fin N → ℝ),
      (∀ i, 0 < l i ∧ l i < r i ∧ r i < 1 ∧
        bottom (U : Set P) (γ (l i)) ∈ retainedSet R m ∧
        bottom (U : Set P) (γ (r i)) ∈ retainedSet R m ∧
        R.bottom_function (γ (l i)) = R.inputs.level m ∧
        R.bottom_function (γ (r i)) = R.inputs.level m ∧
        deriv (fun s => R.bottom_function (γ s)) (l i) < 0 ∧
        0 < deriv (fun s => R.bottom_function (γ s)) (r i)) ∧
      (∀ i j, i < j → r i < l j) ∧
      {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧
        bottom (U : Set P) (γ t) ∉ retainedSet R m} = ⋃ i, Ioo (l i) (r i) := by
  let φ : ℝ → ℝ := fun t => R.bottom_function (γ t)
  have hφ : ContDiff ℝ ∞ φ := (R.data.bottom_smooth.comp hγ).contDiff
  obtain ⟨hQ, hraw, hK⟩ := original_curve_retained_parameter_data R m
    (bottom (U : Set P)) γ hγ.continuous φ (fun t => R.bottom_baseline (γ t))
  exact finite_retained_complement_intervals φ hφ (R.inputs.level m)
    {t : ℝ | bottom (U : Set P) (γ t) ∈ retainedSet R m}
    hQ hraw hK hp hq h0 h1 htrans

/-- The corresponding COMPLETE original top-end complement interval theorem,
with SAME R and original level and with genuine retained feet at both ends. -/
theorem exists_top_retained_complement_intervals
    (R : OriginalRealization U) (m : ℕ) (γ : ℝ → U)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Euclidean4) ∞ γ)
    (hp : top (U : Set P) (γ 0) ∈ retainedSet R m)
    (hq : top (U : Set P) (γ 1) ∈ retainedSet R m)
    (h0 : R.inputs.level m < R.top_function (γ 0))
    (h1 : R.inputs.level m < R.top_function (γ 1))
    (htrans : ∀ t ∈ Icc (0 : ℝ) 1,
      R.top_function (γ t) = R.inputs.level m →
        deriv (fun s => R.top_function (γ s)) t ≠ 0) :
    ∃ (N : ℕ) (l r : Fin N → ℝ),
      (∀ i, 0 < l i ∧ l i < r i ∧ r i < 1 ∧
        top (U : Set P) (γ (l i)) ∈ retainedSet R m ∧
        top (U : Set P) (γ (r i)) ∈ retainedSet R m ∧
        R.top_function (γ (l i)) = R.inputs.level m ∧
        R.top_function (γ (r i)) = R.inputs.level m ∧
        deriv (fun s => R.top_function (γ s)) (l i) < 0 ∧
        0 < deriv (fun s => R.top_function (γ s)) (r i)) ∧
      (∀ i j, i < j → r i < l j) ∧
      {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧
        top (U : Set P) (γ t) ∉ retainedSet R m} = ⋃ i, Ioo (l i) (r i) := by
  let φ : ℝ → ℝ := fun t => R.top_function (γ t)
  have hφ : ContDiff ℝ ∞ φ := (R.data.top_smooth.comp hγ).contDiff
  obtain ⟨hQ, hraw, hK⟩ := original_curve_retained_parameter_data R m
    (top (U : Set P)) γ hγ.continuous φ (fun t => R.top_baseline (γ t))
  exact finite_retained_complement_intervals φ hφ (R.inputs.level m)
    {t : ℝ | top (U : Set P) (γ t) ∈ retainedSet R m}
    hQ hraw hK hp hq h0 h1 htrans

end Poincare4D.ActualRetainedComplementIntervals
