import PlanarArcStrip
import DifferentialGeometry.Analysis.Integration.Measure.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos

/-! A single actual vector transverse to every tangent plane along a smooth
one-parameter family in real four-space. The sweep has real dimension three
and measure zero. This constructs transverse data rather than assuming a
normal frame or a whole-arc chart.

The short Hausdorff-dimension argument below follows the primary library
proof in DifferentialGeometry/Analysis/Calculus/Sard.lean,
ContDiffOn.addHaar_image_eq_zero_of_finrank_lt (Apache-2.0;
Joseph Tooby-Smith and Codex, 2026). It imports the smaller actual Hausdorff
measure lemma instead of the unrelated full Sard closure. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CleanArcRealization
open Set Metric Topology MeasureTheory
open scoped ContDiff ENNReal

abbrev FourSpace := ℂ × ℂ

def tangentSweep (A : ℝ → Plane →L[ℝ] FourSpace) (p : ℝ × Plane) : FourSpace := A p.1 p.2

theorem contDiff_tangentSweep {A : ℝ → Plane →L[ℝ] FourSpace}
    (hA : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (tangentSweep A) :=
  (hA.comp contDiff_fst).clm_apply contDiff_snd

theorem tangentSweep_measure_zero {A : ℝ → Plane →L[ℝ] FourSpace}
    (hA : ContDiff ℝ ∞ A) : (Measure.addHaar : Measure FourSpace) (range (tangentSweep A)) = 0 := by
  have hf : ContDiff ℝ 1 (tangentSweep A) := (contDiff_tangentSweep hA).of_le (by simp)
  have hloc : dimH (range (tangentSweep A)) ≤ dimH (univ : Set (ℝ × Plane)) := by
    rw [← image_univ]
    refine dimH_image_le_of_locally_lipschitzOn fun x _ => ?_
    obtain ⟨K,t,ht,hK⟩ := hf.contDiffAt.exists_lipschitzOnWith
    exact ⟨K,t,by simpa using ht,hK⟩
  have hd : Module.finrank ℝ (ℝ × Plane) < Module.finrank ℝ FourSpace := by
    norm_num [Module.finrank_prod]
  apply DifferentialGeometry.MeasureTheory.addHaar_eq_zero_of_dimH_lt
  calc
    dimH (range (tangentSweep A)) ≤ dimH (univ : Set (ℝ × Plane)) := hloc
    _ = (Module.finrank ℝ (ℝ × Plane) : ℝ≥0∞) := Real.dimH_univ_eq_finrank _
    _ < (Module.finrank ℝ FourSpace : ℝ≥0∞) := by exact_mod_cast hd

/-- Such a transverse vector can be chosen in every prescribed nonempty open
set. This is useful for compatibility with endpoint normal choices. -/
theorem exists_transverse_in_open {A : ℝ → Plane →L[ℝ] FourSpace}
    (hA : ContDiff ℝ ∞ A) {O : Set FourSpace} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ v ∈ O, ∀ t : ℝ, v ∉ LinearMap.range (A t).toLinearMap := by
  have hnot : ¬ O ⊆ range (tangentSweep A) := by
    intro h
    have hz := measure_mono_null h (tangentSweep_measure_zero hA)
    exact (ne_of_gt (hO.measure_pos (Measure.addHaar : Measure FourSpace) hne)) hz
  obtain ⟨v,hvO,hv⟩ := not_subset.mp hnot
  refine ⟨v,hvO,?_⟩
  intro t h
  obtain ⟨z,hz⟩ := h
  exact hv ⟨(t,z),hz⟩

theorem exists_constant_transverse {A : ℝ → Plane →L[ℝ] FourSpace}
    (hA : ContDiff ℝ ∞ A) : ∃ v : FourSpace, v ≠ 0 ∧
      ∀ t : ℝ, v ∉ LinearMap.range (A t).toLinearMap := by
  obtain ⟨v,_,hv⟩ := exists_transverse_in_open hA isOpen_univ ⟨0,mem_univ _⟩
  refine ⟨v,?_,hv⟩
  intro he
  exact hv 0 ⟨0,by simp [he]⟩

/-- The consumer is an actual smooth immersed-surface derivative along the
chosen source arc, not a named abstract family of desired normal planes. -/
theorem exists_transverse_along_surface {δ : Plane → FourSpace} {α : ℝ → Plane}
    (hδ : ContDiff ℝ ∞ δ) (hα : ContDiff ℝ ∞ α) :
    ∃ v : FourSpace, v ≠ 0 ∧ ∀ t : ℝ, v ∉ LinearMap.range (fderiv ℝ δ (α t)).toLinearMap := by
  apply exists_constant_transverse
  exact ((hδ.fderiv_right (by simp)).comp hα)

end Poincare4D.CleanArcRealization
