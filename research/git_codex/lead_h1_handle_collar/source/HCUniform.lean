import HCCompact
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
namespace Poincare4D.H1.Handle
lemma hc_compact_level_band {A : Type*} [TopologicalSpace A] {K R : Set A}
    (hK : IsCompact K) (hR : IsOpen R) {f : A → ℝ} (hf : Continuous f) {c : ℝ}
    (hlevel : K ∩ {w | f w = c} ⊆ R) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ K, |f w - c| < ε → w ∈ R := by
  have hbad : IsCompact (f '' (K \ R)) :=
    (hK.inter_right hR.isClosed_compl).image hf
  have hc : c ∈ (f '' (K \ R))ᶜ := by
    rintro ⟨w, ⟨hwK, hwR⟩, hwc⟩
    exact hwR (hlevel ⟨hwK, hwc⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hbad.isClosed.isOpen_compl c hc
  refine ⟨ε, hε, ?_⟩
  intro w hwK hw
  by_contra hwR
  have hballw : f w ∈ ball c ε := by simpa [mem_ball, Real.dist_eq] using hw
  exact hball hballw ⟨w, ⟨hwK, hwR⟩, rfl⟩
end Poincare4D.H1.Handle
