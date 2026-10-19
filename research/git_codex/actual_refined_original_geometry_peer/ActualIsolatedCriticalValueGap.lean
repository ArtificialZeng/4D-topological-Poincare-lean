import IsolatedCriticalValueGap
import ActualMorseInputs

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualIsolatedCriticalValueGap
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Actual original-data producer: every nearby value except the center
is globally regular for the original native g AND both original end maps.
The center itself may be a critical value. No gap is a premise. -/
theorem exists_actual_punctured_regular_gap
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (hpg : IsProperMap g)
    (hfinite : ∀K : Set (CappedCylinder (U:Set P)), IsCompact K →
      {x | x∈K ∧ IsCriticalPointAt nativeModel g x}.Finite)
    (hf₀ : ContMDiff 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) ∞ f₀) (hp₀ : IsProperMap f₀)
    (hm₀ : ∀x, IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x →
      IsNondegenerateCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hf₁ : ContMDiff 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) ∞ f₁) (hp₁ : IsProperMap f₁)
    (hm₁ : ∀x, IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x →
      IsNondegenerateCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x)
    (c : ℝ) :
    ∃δ : ℝ, 0<δ ∧ δ≤1 ∧ ∀t : ℝ, |t-c|<δ → t≠c →
      RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) t := by
  have hfin := badValues_locally_finite U g f₀ f₁ hpg hfinite
    hf₀ hp₀ hm₀ hf₁ hp₁ hm₁
  obtain ⟨δ,hδ,hδ1,hgap⟩ := exists_punctured_gap (badValues U g f₀ f₁) hfin c
  refine ⟨δ,hδ,hδ1,?_⟩
  intro t ht htc
  exact (regularAt_iff_not_bad t).mpr (hgap t ht htc)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Each closed positive-side band inherits regularity at EVERY point. -/
theorem right_closed_band_regular {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {c δ a b : ℝ}
    (hgap : ∀t : ℝ, |t-c|<δ → t≠c → RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) t)
    (hca : c<a) (_hab : a≤b) (hbd : b<c+δ) :
    ∀t∈Icc a b, RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) t := by
  intro t ht
  have hct : c<t := hca.trans_le ht.1
  apply hgap t _ (ne_of_gt hct)
  rw [abs_of_pos (sub_pos.mpr hct)]
  linarith [ht.2]

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
/-- Each closed negative-side band inherits regularity at EVERY point. -/
theorem left_closed_band_regular {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
    {f₀ : P→ℝ} {f₁ : U→ℝ} {c δ a b : ℝ}
    (hgap : ∀t : ℝ, |t-c|<δ → t≠c → RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) t)
    (hda : c-δ<a) (_hab : a≤b) (hbc : b<c) :
    ∀t∈Icc a b, RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) t := by
  intro t ht
  have htc : t<c := ht.2.trans_lt hbc
  apply hgap t _ (ne_of_lt htc)
  rw [abs_of_neg (sub_neg.mpr htc)]
  linarith [ht.1]

/-- Convenience wrapper consumes the EXISTING original Morse data record,
not a new certificate or duplicate definition. -/
theorem exists_original_morse_punctured_gap
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
    (D : OriginalMorseData U g f₀ f₁) (c : ℝ) :
    ∃δ : ℝ, 0<δ ∧ δ≤1 ∧ ∀t : ℝ, |t-c|<δ → t≠c →
      RegularAt (g:=g) (f₀:=f₀) (f₁:=f₁) t :=
  exists_actual_punctured_regular_gap U g f₀ f₁ D.proper D.finite
    D.bottom_smooth D.bottom_proper D.bottom_morse D.top_smooth D.top_proper D.top_morse c

end Poincare4D.ActualIsolatedCriticalValueGap
