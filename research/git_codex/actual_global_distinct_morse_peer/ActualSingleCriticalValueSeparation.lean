import ActualNativeCriticalValueShift
import FiniteShiftAvoidance

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualFiniteCriticalValueSeparation
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open ActualNativeCriticalValueShift

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {a b : ℝ}

/-- Actual original-data producer: internally choose a CURRENT-function
Morse chart, invoke the genuine compact-supported native shift and choose
its actual small amplitude outside finitely many forbidden values. -/
theorem exists_actual_shift_avoiding_finite_with_support
    (D₀ : OriginalMorseData U g f₀ f₁)
    (p : CappedCylinder (U:Set P))
    (hcp : IsCriticalPointAt nativeModel g p) (hp : g p ∈ Ioo a b)
    {B : Set ℝ} (hB : B.Finite) :
    ∃ (g' : CappedCylinder (U:Set P) → ℝ) (D' : OriginalMorseData U g' f₀ f₁)
      (K : Set (CappedCylinder (U:Set P))),
      IsCompact K ∧ K ⊆ g ⁻¹' Ioo a b ∧
      (∀ x ∈ K, nativeModel.IsInteriorPoint x) ∧ EqOn g' g Kᶜ ∧
      ModifiedWithin g a b g' ∧
      (∀ x, IsCriticalPointAt nativeModel g' x ↔ IsCriticalPointAt nativeModel g x) ∧
      (∀ x, IsCriticalPointAt nativeModel g x →
        morseIndex nativeModel g' x = morseIndex nativeModel g x) ∧
      (∀ x, IsCriticalPointAt nativeModel g x → x ≠ p → g' x = g x) ∧
      g' p ∉ B ∧ D'.neighborhood = D₀.neighborhood ∧
      D'.bottom_neighborhood = D₀.bottom_neighborhood \ K ∧
      D'.top_neighborhood = D₀.top_neighborhood \ K := by
  classical
  have hcharts := hasSeparatedHandleCharts_of_morse U D₀.smooth D₀.morse
    D₀.neighborhood D₀.neighborhood_open D₀.boundary_in D₀.noncritical
  obtain ⟨_hfinite, k, hk, D, hD, _hdisjoint⟩ := hcharts {p} isCompact_singleton
  let z : {x : CappedCylinder (U:Set P) |
      x ∈ ({p} : Set (CappedCylinder (U:Set P))) ∧ IsCriticalPointAt nativeModel g x} :=
    ⟨p, by simp only [mem_singleton_iff]; exact ⟨rfl,hcp⟩⟩
  have hcenter : (D z).p = p := (hD z).1
  have hcD : IsCriticalPointAt nativeModel g (D z).p := hcenter.symm ▸ hcp
  have hpD : g (D z).p ∈ Ioo a b := hcenter.symm ▸ hp
  have hev := eventually_exists_actual_critical_value_shift_with_support D₀ (D z) hcD hpD
  obtain ⟨ε, _hεpos, hε, havoid⟩ := exists_small_shift_avoiding hev (g p) hB
  obtain ⟨g', D', K, hK, _hKD, hband, hKi, heq, _heqD, hm,
    hcrit, hindex, hp', hothers, _hbottom, _htop, hN, hBN, hTN⟩ := hε
  refine ⟨g', D', K, hK, hband, hKi, heq, hm, hcrit, hindex, ?_, ?_, hN, hBN, hTN⟩
  · intro x hx hxp
    exact hothers x hx (by simpa only [hcenter] using hxp)
  · have hpvalue : g' p = g p + ε := by simpa only [hcenter] using hp'
    rw [hpvalue]
    exact havoid

/-- The earlier smaller interface simply discards the retained real support. -/
theorem exists_actual_shift_avoiding_finite
    (D₀ : OriginalMorseData U g f₀ f₁)
    (p : CappedCylinder (U:Set P))
    (hcp : IsCriticalPointAt nativeModel g p) (hp : g p ∈ Ioo a b)
    {B : Set ℝ} (hB : B.Finite) :
    ∃ (g' : CappedCylinder (U:Set P) → ℝ) (D' : OriginalMorseData U g' f₀ f₁),
      ModifiedWithin g a b g' ∧
      (∀ x, IsCriticalPointAt nativeModel g' x ↔ IsCriticalPointAt nativeModel g x) ∧
      (∀ x, IsCriticalPointAt nativeModel g x →
        morseIndex nativeModel g' x = morseIndex nativeModel g x) ∧
      (∀ x, IsCriticalPointAt nativeModel g x → x ≠ p → g' x = g x) ∧
      g' p ∉ B ∧ D'.neighborhood = D₀.neighborhood := by
  obtain ⟨g', D', _K, _hK, _hband, _hInt, _heq, hm, hc, hi,
    ho, hpB, hN, _hBN, _hTN⟩ :=
    exists_actual_shift_avoiding_finite_with_support D₀ p hcp hp hB
  exact ⟨g', D', hm, hc, hi, ho, hpB, hN⟩

end Poincare4D.ActualFiniteCriticalValueSeparation
