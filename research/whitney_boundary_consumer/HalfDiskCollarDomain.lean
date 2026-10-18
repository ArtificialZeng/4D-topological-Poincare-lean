import BoundaryBandCore
import BoundaryWhitneyMove

/-! Compactness selects a fixed base collar and one normal-width bound for
the literal half-disk Whitney model, including its small outer continuations. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.WhitneyBoundaryConsumer

open Set Metric Topology
open WhitneyBoundaryRealization
open CoreReembedding

/-- The complete diameter and upper semicircle, including both corners. -/
def halfBoundary : Set ℂ :=
  {z | ‖z‖ ≤ 1 ∧ 0 ≤ z.im ∧ (Complex.normSq z = 1 ∨ z.im = 0)}

private theorem circle_parameter_of_upper {z : ℂ}
    (hn : Complex.normSq z = 1) (hi : 0 ≤ z.im) :
    ∃ t ∈ Icc (-1 : ℝ) 1, UpperArc.circle t = z := by
  let d := 1 + z.im
  have hd : 0 < d := by dsimp [d]; linarith
  have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, pow_two] using hn
  have hre : -1 ≤ z.re ∧ z.re ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg z.im, sq_nonneg (z.re - 1), sq_nonneg (z.re + 1)]
  let t := z.re / d
  have ht : t ∈ Icc (-1 : ℝ) 1 := by
    constructor
    · apply (le_div_iff₀ hd).mpr
      dsimp [d]
      linarith [hre.1]
    · apply (div_le_iff₀ hd).mpr
      dsimp [d]
      linarith [hre.2]
  have ht2 : t ^ 2 = (1 - z.im) / d := by
    dsimp [t]
    field_simp
    dsimp [d]
    nlinarith
  refine ⟨t, ht, ?_⟩
  apply Complex.ext
  · change 2 * t / (1 + t ^ 2) = z.re
    rw [ht2]
    dsimp [t, d]
    field_simp
    ring
  · change (1 - t ^ 2) / (1 + t ^ 2) = z.im
    rw [ht2]
    dsimp [d]
    field_simp
    ring

private theorem halfBoundary_zero_iff (z : ℂ) :
    (z, (0 : ℂ)) ∈ movingZero ∪ stationaryZero ↔ z ∈ halfBoundary := by
  constructor
  · rintro (⟨t, ht, he⟩ | ⟨t, ht, he⟩)
    · have hz : (t : ℂ) = z := congrArg Prod.fst he
      subst z
      refine ⟨?_, by simp, Or.inr (by simp)⟩
      simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_le.mpr ht
    · have hz : UpperArc.circle t = z := congrArg Prod.fst he
      subst z
      exact ⟨(UpperArc.norm_circle t).le, UpperArc.circle_im_nonneg ht,
        Or.inl (UpperArc.circle_normSq t)⟩
  · intro hz
    rcases hz.2.2 with hn | hi
    · obtain ⟨t, ht, he⟩ := circle_parameter_of_upper hn hz.2.1
      exact Or.inr ⟨t, ht, by simp only [he]⟩
    · apply Or.inl
      have hre : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hz.1
      refine ⟨z.re, abs_le.mp hre, ?_⟩
      change ((z.re : ℂ), (0 : ℂ)) = (z, 0)
      apply Prod.ext
      · exact Complex.ext (by simp) (by simpa only [Complex.ofReal_im] using hi.symm)
      · rfl

private theorem isCompact_halfBoundary : IsCompact halfBoundary := by
  have hc : IsClosed halfBoundary :=
    (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        ((isClosed_eq Complex.continuous_normSq continuous_const).union
          (isClosed_eq Complex.continuous_im continuous_const)))
  exact (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset hc
    (fun z hz ↦ mem_closedBall_zero_iff.mpr hz.1)

private theorem exists_base_outside_interior {B : Set ℂ} (hB : IsOpen B)
    (hboundary : halfBoundary ⊆ B) :
    ∃ a > 0, ∀ η : ℝ, 0 < η → η ≤ a →
      BoundaryWhitneyMove.Base η \ B ⊆ {z | ‖z‖ < 1 ∧ 0 < z.im} := by
  let K := (BoundaryWhitneyMove.Base 1 ∩ {z : ℂ | 1 ≤ ‖z‖ ∨ z.im ≤ 0}) ∩ Bᶜ
  have hK : IsCompact K :=
    ((BoundaryWhitneyMove.isCompact_base 1).inter_right
      ((isClosed_le continuous_const continuous_norm).union
        (isClosed_le Complex.continuous_im continuous_const))).inter_right hB.isClosed_compl
  let defect : ℂ → ℝ := fun z ↦ max (‖z‖ - 1) (-z.im)
  have hdefect : Continuous defect :=
    (continuous_norm.sub continuous_const).max Complex.continuous_im.neg
  have hpositive : ∀ z ∈ K, 0 < defect z := by
    intro z hz
    by_contra hnot
    have hd : defect z ≤ 0 := le_of_not_gt hnot
    have hn : ‖z‖ ≤ 1 := by
      have := (le_max_left (‖z‖ - 1) (-z.im)).trans hd
      linarith
    have hi : 0 ≤ z.im := by
      have := (le_max_right (‖z‖ - 1) (-z.im)).trans hd
      linarith
    have hedge : Complex.normSq z = 1 ∨ z.im = 0 := by
      rcases hz.1.2 with hnorm | him
      · left
        have he : ‖z‖ = 1 := le_antisymm hn hnorm
        nlinarith [Complex.sq_norm z]
      · exact Or.inr (le_antisymm him hi)
    exact hz.2 (hboundary ⟨hn, hi, hedge⟩)
  obtain ⟨c, hc, hcbound⟩ := hK.exists_forall_le' hdefect.continuousOn hpositive
  refine ⟨min 1 (c / 2), lt_min zero_lt_one (half_pos hc), ?_⟩
  intro η _ hη z hz
  have hη1 : η ≤ 1 := hη.trans (min_le_left _ _)
  have hηc : η ≤ c / 2 := hη.trans (min_le_right _ _)
  have hn : ‖z‖ ≤ 1 + η := mem_closedBall_zero_iff.mp hz.1.1
  have hi : -η ≤ z.im := hz.1.2
  by_contra hnot
  have hbad : 1 ≤ ‖z‖ ∨ z.im ≤ 0 := by
    by_cases hn' : ‖z‖ < 1
    · exact Or.inr (le_of_not_gt (fun hi' ↦ hnot ⟨hn', hi'⟩))
    · exact Or.inl (le_of_not_gt hn')
  have hzK : z ∈ K := by
    refine ⟨⟨⟨?_, ?_⟩, hbad⟩, hz.2⟩
    · apply mem_closedBall_zero_iff.mpr
      linarith
    · change -(1 : ℝ) ≤ z.im
      linarith
  have hupper : defect z ≤ η := max_le (by linarith) (by linarith)
  have := (hcbound z hzK).trans hupper
  linarith

/-- A fixed open base collar, inside any prescribed boundary neighborhood,
contains every sufficiently small model boundary and supports a uniform normal
ball inside the actual band domain. Its complement is in the strict half-disk. -/
theorem exists_halfDisk_collar_domain (O : Set (ℂ × ℂ)) (hO : IsOpen O)
    (hcore : movingZero ∪ stationaryZero ⊆ O)
    (J : Set ℂ) (hJ : IsOpen J) (hboundaryJ : halfBoundary ⊆ J) :
    ∃ a > 0, ∃ B : Set ℂ, IsOpen B ∧ B ⊆ J ∧ halfBoundary ⊆ B ∧
      ∀ η : ℝ, 0 < η → η ≤ a →
        (∀ z ∈ B, ∀ w : ℂ, ‖w‖ < 2 * η → (z, w) ∈ O) ∧
        (∀ z ∈ BoundaryWhitneyMove.Base η,
          (Complex.normSq z = 1 ∨ z.im = 0) → z ∈ B) ∧
        (BoundaryWhitneyMove.Base η \ B ⊆ {z | ‖z‖ < 1 ∧ 0 < z.im}) := by
  have hzero : halfBoundary ×ˢ ({0} : Set ℂ) ⊆ O := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩
    have hw' : w = 0 := hw
    subst w
    exact hcore ((halfBoundary_zero_iff z).mpr hz)
  obtain ⟨U, N, hU, hN, hboundaryU, hzeroN, hUN⟩ :=
    generalized_tube_lemma isCompact_halfBoundary isCompact_singleton hO hzero
  have h0N : (0 : ℂ) ∈ N := hzeroN (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hN 0 h0N
  let B := U ∩ J
  have hB : IsOpen B := hU.inter hJ
  have hboundaryB : halfBoundary ⊆ B := fun z hz ↦ ⟨hboundaryU hz, hboundaryJ hz⟩
  obtain ⟨b, hb, hsmall⟩ := exists_base_outside_interior hB hboundaryB
  refine ⟨min b (r / 2), lt_min hb (half_pos hr), B, hB, inter_subset_right,
    hboundaryB, ?_⟩
  intro η hη hηa
  have hηb : η ≤ b := hηa.trans (min_le_left _ _)
  have hηr : η ≤ r / 2 := hηa.trans (min_le_right _ _)
  have hout := hsmall η hη hηb
  refine ⟨?_, ?_, hout⟩
  · intro z hz w hw
    apply hUN
    refine ⟨hz.1, hball ?_⟩
    apply mem_ball_zero_iff.mpr
    linarith
  · intro z hz hedge
    by_contra hnB
    obtain ⟨hn, hi⟩ := hout ⟨hz, hnB⟩
    rcases hedge with hnSq | him
    · nlinarith [Complex.sq_norm z, norm_nonneg z]
    · linarith

end Poincare4D.WhitneyBoundaryConsumer
