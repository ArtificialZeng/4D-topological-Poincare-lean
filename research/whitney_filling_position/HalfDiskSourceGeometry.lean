import HalfDiskParameterGeometry

/-! Geometric source facts used by the actual half-disk position producer. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.WhitneyFillingPosition
open Set Metric Topology
open WhitneyBoundaryConsumer WhitneyBoundaryConsumer.HalfDiskParameter
open WhitneyBoundaryRealization

theorem circle_parameter_of_upper {z : ℂ}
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

theorem isCompact_closedHalfDisk : IsCompact closedHalfDisk := by
  have he : closedHalfDisk = closedBall (0 : ℂ) 1 ∩ {z : ℂ | 0 ≤ z.im} := by
    ext z
    simp only [closedHalfDisk, Set.mem_ofPred_eq, Set.mem_inter_iff, mem_closedBall_zero_iff]
  rw [he]
  exact (isCompact_closedBall (0 : ℂ) 1).inter_right
    (isClosed_le continuous_const Complex.continuous_im)

theorem isOpen_openHalfDisk : IsOpen openHalfDisk :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_im)

theorem openHalfDisk_subset_closedHalfDisk : openHalfDisk ⊆ closedHalfDisk :=
  fun _ hz => ⟨hz.1.le,hz.2.le⟩

theorem closedHalfDisk_diff_openHalfDisk : closedHalfDisk \ openHalfDisk = halfBoundary := by
  ext z
  constructor
  · rintro ⟨hz,hnot⟩
    refine ⟨hz.1,hz.2,?_⟩
    by_cases hn : ‖z‖ < 1
    · right
      have hi : ¬ 0 < z.im := fun hi => hnot ⟨hn,hi⟩
      exact le_antisymm (le_of_not_gt hi) hz.2
    · left
      have he : ‖z‖ = 1 := le_antisymm hz.1 (le_of_not_gt hn)
      nlinarith [Complex.sq_norm z]
  · intro hz
    refine ⟨⟨hz.1,hz.2.1⟩,?_⟩
    rintro ⟨hn,hi⟩
    rcases hz.2.2 with hs | him
    · nlinarith [Complex.sq_norm z,norm_nonneg z]
    · linarith

theorem halfBoundary_subset_two_curve_ranges :
    halfBoundary ⊆ range (fun t : ℝ => (t : ℂ)) ∪ range UpperArc.circle := by
  intro z hz
  rcases hz.2.2 with hs | hi
  · obtain ⟨t,_,ht⟩ := circle_parameter_of_upper hs hz.2.1
    exact Or.inr ⟨t,ht⟩
  · left
    refine ⟨z.re,?_⟩
    exact Complex.ext (by simp) (by simpa only [Complex.ofReal_im] using hi.symm)

theorem isCompact_halfBoundary : IsCompact halfBoundary := by
  rw [← closedHalfDisk_diff_openHalfDisk]
  exact isCompact_closedHalfDisk.diff isOpen_openHalfDisk

end Poincare4D.WhitneyFillingPosition
