import GPLOneCommonStatements

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Topology
open scoped ContDiff
namespace Poincare4D.GPL

/-- The local form of the equal-dimensional Sard argument used in GPLDiskRegular. -/
theorem criticalValuesOn_null (Q : E → E) (Ω : Set E)
    (hQ : ∀ p ∈ Ω, DifferentiableAt ℝ Q p) :
    chartHaar (Q '' {p | p ∈ Ω ∧ (fderiv ℝ Q p).det = 0}) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero chartHaar
    (fun p hp => (hQ p hp.1).hasFDerivAt.hasFDerivWithinAt)
  exact fun p hp => hp.2

/-- One arbitrarily small value avoids the bad values of the whole family. -/
theorem exists_small_common_regular_on {ι : Type*} [Countable ι]
    (Q : ι → E → E) (Ω : ι → Set E)
    (hQ : ∀ i p, p ∈ Ω i → DifferentiableAt ℝ (Q i) p) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E, ‖v‖ < ε ∧ ∀ i p, p ∈ Ω i → Q i p = v → (fderiv ℝ (Q i) p).det ≠ 0 := by
  let B : ι → Set E := fun i => Q i '' {p | p ∈ Ω i ∧ (fderiv ℝ (Q i) p).det = 0}
  have hn : chartHaar (⋃ i, B i) = 0 :=
    measure_iUnion_null fun i => criticalValuesOn_null (Q i) (Ω i) (hQ i)
  obtain ⟨v, hv, hgood⟩ : ∃ v : E, v ∈ ball 0 ε ∧ v ∉ ⋃ i, B i := by
    by_contra! hn'
    have hz : chartHaar (ball (0 : E) ε) = 0 :=
      le_antisymm ((measure_mono hn').trans hn.le) bot_le
    exact (ne_of_gt (isOpen_ball.measure_pos chartHaar ⟨0, mem_ball_self hε⟩)) hz
  exact ⟨v, mem_ball_zero_iff.mp hv, fun i p hp hval hdet =>
    hgood (mem_iUnion.mpr ⟨i, p, ⟨hp, hdet⟩, hval⟩)⟩

/-- Every branch uses the pullback of the same cutoff on the common chart. -/
theorem exists_small_shared_cutoff {ι κ : Type*} [Finite ι] [Finite κ]
    (F : ι → ℂ → E) (G : κ → ℂ → E) (ρ : E → ℝ)
    (hF : ∀ i, ContDiff ℝ ∞ (F i)) (hG : ∀ j, ContDiff ℝ ∞ (G j))
    (hρ : ContDiff ℝ ∞ ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E, ‖v‖ < ε ∧ ∀ i j z w, 0 < ρ (F i z) →
      movedSheet (F i) (ρ ∘ F i) v z = G j w →
      SheetTransverse (movedSheet (F i) (ρ ∘ F i) v) (G j) z w := by
  let β : ι → ℂ → ℝ := fun i => ρ ∘ F i
  have hβ (i : ι) : ContDiff ℝ ∞ (β i) := hρ.comp (hF i)
  have hfd (i : ι) := (hF i).differentiable (by simp)
  have hgd (j : κ) := (hG j).differentiable (by simp)
  have hβd (i : ι) := (hβ i).differentiable (by simp)
  let Q : ι × κ → E → E := fun ij => cutoffDifference (F ij.1) (G ij.2) (β ij.1)
  let Ω : ι × κ → Set E := fun ij => {p | 0 < β ij.1 p.1}
  have hΩ (ij : ι × κ) : IsOpen (Ω ij) :=
    isOpen_lt continuous_const ((hβ ij.1).continuous.comp continuous_fst)
  have hQ (ij : ι × κ) : ContDiffOn ℝ ∞ (Q ij) (Ω ij) := by
    intro p hp
    have hpos : 0 < β ij.1 p.1 := hp
    have hd := (((hG ij.2).comp contDiff_snd).sub ((hF ij.1).comp contDiff_fst)).contDiffAt
      (x := p)
    have hβp := ((hβ ij.1).comp contDiff_fst).contDiffAt (x := p)
    exact ((hβp.inv (ne_of_gt hpos)).smul hd).contDiffWithinAt
  obtain ⟨v, hv, hreg⟩ := exists_small_common_regular_on Q Ω
    (fun ij p hp => ((hQ ij).contDiffAt ((hΩ ij).mem_nhds hp)).differentiableAt (by simp)) hε
  refine ⟨v, hv, fun i j z w hpos hi => ?_⟩
  have hne : β i z ≠ 0 := ne_of_gt hpos
  have hval : Q (i, j) (z, w) = v := by
    have hdiff : G j w - F i z = β i z • v := by
      rw [← hi]
      exact add_sub_cancel_left (F i z) (β i z • v)
    change (β i z)⁻¹ • (G j w - F i z) = v
    rw [hdiff, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hreg' := derivative_injective_of_det_ne (hreg (i, j) (z, w) hpos hval)
  have hd := cutoff_difference_derivative (hfd i) (hgd j) (hβd i) (p := (z, w)) hne hi
  apply (sheetTransverse_iff_difference_det
    (movedSheet_differentiable (hfd i) (hβd i) v) (hgd j) z w).mpr
  apply det_ne_of_injective
  intro a b hab
  apply hreg'
  have hh := congrArg (fun y : E => (β i z)⁻¹ • y) hab
  rw [hd] at hh
  simpa only [smul_apply, smul_smul, inv_mul_cancel₀ hne, one_smul] using hh

end Poincare4D.GPL
