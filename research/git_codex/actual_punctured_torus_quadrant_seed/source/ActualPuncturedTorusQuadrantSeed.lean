import ActualTargetWindowCell

/-! Literal half-band source seed. Derived from preserved DS160 CP1 draft,
with Codex compiler repairs and actual embedding into the original torSurf.
No floorDomain image/homeomorphism or edge-marking result is asserted. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualPuncturedTorusQuadrant

open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.BingShrinking.Whitehead

/-! ### The half-band lift and its two halves -/

/-- The literal half-band lift, including the inner radius cut and the two
boundary branches `re = 0` and `re = 1/2`. -/
def quarterLift : Set ℂ :=
  {w | 0 ≤ w.re ∧ w.re ≤ 1 / 2 ∧ -(1 / 2) ≤ w.im ∧ w.im ≤ 0 ∧
    (1 / 40 : ℝ) ^ 2 ≤ w.re ^ 2 + w.im ^ 2}

/-- The band half of `quarterLift`, `1/4 ≤ re ≤ 1/2`. -/
def bandHalf : Set ℂ :=
  {w | 1 / 4 ≤ w.re ∧ w.re ≤ 1 / 2 ∧ -(1 / 2) ≤ w.im ∧ w.im ≤ 0}

theorem mem_quarterLift {w : ℂ} :
    w ∈ quarterLift ↔ 0 ≤ w.re ∧ w.re ≤ 1 / 2 ∧ -(1 / 2) ≤ w.im ∧ w.im ≤ 0 ∧
      (1 / 40 : ℝ) ^ 2 ≤ w.re ^ 2 + w.im ^ 2 := Iff.rfl

theorem mem_bandHalf {w : ℂ} :
    w ∈ bandHalf ↔ 1 / 4 ≤ w.re ∧ w.re ≤ 1 / 2 ∧ -(1 / 2) ≤ w.im ∧ w.im ≤ 0 := Iff.rfl

theorem bandHalf_subset_quarterLift : bandHalf ⊆ quarterLift := by
  rintro w ⟨h1, h2, h3, h4⟩
  refine ⟨by linarith, h2, h3, h4, ?_⟩
  nlinarith [sq_nonneg w.im]

theorem liftQ_subset_quarterLift : liftQ ⊆ quarterLift := by
  rintro w ⟨h1, h2, h3, h4, h5⟩
  refine ⟨h1, by linarith, h3, h4, ?_⟩
  have : (1 / 40 : ℝ) ^ 2 = 1 / 1600 := by norm_num
  linarith

theorem quarterLift_subset_union : quarterLift ⊆ liftQ ∪ bandHalf := by
  rintro w ⟨h1, h2, h3, h4, h5⟩
  by_cases hX : w.re ≤ 1 / 4
  · exact Or.inl ⟨h1, hX, h3, h4, by norm_num at h5 ⊢; exact h5⟩
  · exact Or.inr ⟨le_of_lt (lt_of_not_ge hX), h2, h3, h4⟩

theorem quarterLift_eq_union : quarterLift = liftQ ∪ bandHalf :=
  le_antisymm quarterLift_subset_union (union_subset liftQ_subset_quarterLift bandHalf_subset_quarterLift)

/-! ### CP1: compactness and injectivity of `π` on `quarterLift` -/

theorem isClosed_quarterLift : IsClosed quarterLift := by
  unfold quarterLift
  simp only [Set.ofPred_and]
  exact (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_re continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        ((isClosed_le Complex.continuous_im continuous_const).inter
          (isClosed_le continuous_const (by fun_prop : Continuous fun w : ℂ => w.re ^ 2 + w.im ^ 2)))))

theorem quarterLift_subset_ball : quarterLift ⊆ Metric.closedBall (0 : ℂ) 1 := by
  rintro w ⟨h1, h2, h3, h4, -⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  apply norm_le_of_sq (by norm_num : (0 : ℝ) ≤ 1)
  nlinarith [sq_nonneg w.re, sq_nonneg w.im, sq_nonneg (w.re - 1 / 2), sq_nonneg (w.im + 1 / 2)]

theorem isCompact_quarterLift : IsCompact quarterLift :=
  Metric.isCompact_of_isClosed_isBounded isClosed_quarterLift
    (Metric.isBounded_closedBall.subset quarterLift_subset_ball)

theorem injOn_π_quarterLift : InjOn π quarterLift := by
  intro z hz w hw h
  obtain ⟨m, n, hmn⟩ := π_eq_π_iff.mp h
  have hre : (m : ℝ) = z.re - w.re := by
    have := congrArg Complex.re hmn
    simp at this
    linarith
  have him : (n : ℝ) = z.im - w.im := by
    have := congrArg Complex.im hmn
    simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      zero_add, add_zero] at this
    linarith
  have hm0 : m = 0 := by
    apply int_eq_zero_of_abs_lt
    rw [hre]
    rw [abs_lt]
    constructor <;> linarith [hz.1, hz.2.1, hw.1, hw.2.1]
  have hn0 : n = 0 := by
    apply int_eq_zero_of_abs_lt
    rw [him]
    rw [abs_lt]
    constructor <;> linarith [hz.2.2.1, hz.2.2.2.1, hw.2.2.1, hw.2.2.2.1]
  rw [hm0, hn0] at hmn
  simpa using hmn


/-- The same original quotient map lands in the original punctured torus. -/
theorem quarterLift_pi_mem_torSurf {w : ℂ} (hw : w ∈ quarterLift) : π w ∈ torSurf := by
  rcases quarterLift_subset_union hw with h | h
  · apply Or.inl
    refine ⟨w, ?_, rfl⟩
    simpa only [refl_ff] using (refl_mem_Lpage (a := false) (b := false) h)
  · exact Or.inr ⟨w, ⟨h.1, by linarith [h.2.1]⟩, rfl⟩

/-- Actual quotient restriction, with no desired image certificate. -/
def quarterMap : C(quarterLift, torSurf) where
  toFun w := ⟨π w.val, quarterLift_pi_mem_torSurf w.property⟩
  continuous_toFun := (continuous_π.comp continuous_subtype_val).subtype_mk _

theorem quarterMap_val (w : quarterLift) : (quarterMap w).val = π w.val := rfl

theorem quarterMap_injective : Function.Injective quarterMap := by
  intro z w h
  apply Subtype.ext
  exact injOn_π_quarterLift z.property w.property (congrArg Subtype.val h)

theorem quarterMap_isClosedEmbedding : IsClosedEmbedding quarterMap := by
  have : CompactSpace quarterLift := isCompact_iff_compactSpace.mp isCompact_quarterLift
  exact quarterMap.continuous.isClosedEmbedding quarterMap_injective

end Poincare4D.ActualPuncturedTorusQuadrant
