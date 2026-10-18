import Poincare4D.StandardKirbyReference

/-! An independent closed complement of a standard slice neighborhood in the
Euclidean four-ball. Its polar product chart and its complete reference tube
are constructed explicitly. No comparison with the actual plumbing parent,
and no Kirby framing of that parent, is assumed or claimed. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.StandardDottedComplement
open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology
open FramingInvariant FiniteOuterTorusTwist

def carrier (ε : ℝ) : Set (ℂ × ℂ) :=
  {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ 1 ∧ ε ≤ ‖p.1‖}

abbrev Space (ε : ℝ) := carrier ε

/-- Its ambient region really is the Euclidean unit four-ball with a
first-coordinate radius constraint, using the independent real coordinates. -/
theorem mem_carrier_iff_ball (ε : ℝ) (p : ℂ × ℂ) :
    p ∈ carrier ε ↔
      StandardKirbyReference.realCoordinates p ∈ closedBall (0 : StandardKirbyReference.E4) 1 ∧
      ε ≤ ‖p.1‖ := by
  rw [mem_closedBall_zero_iff]
  have hn := StandardKirbyReference.norm_realCoordinates_sq p
  have hp := norm_nonneg (StandardKirbyReference.realCoordinates p)
  change (_ ≤ 1 ∧ _) ↔ (_ ≤ 1 ∧ _)
  constructor <;> rintro ⟨h, hε⟩ <;> refine ⟨?_, hε⟩ <;> nlinarith

def radialBody (ε : ℝ) : Set (ℝ × ℂ) :=
  {p | ε ≤ p.1 ∧ p.1 ^ 2 + ‖p.2‖ ^ 2 ≤ 1}

theorem first_ne_zero {ε : ℝ} (hε : 0 < ε) (p : Space ε) : p.val.1 ≠ 0 := by
  apply norm_pos_iff.mp
  exact hε.trans_le p.property.2

theorem radial_pos {ε : ℝ} (hε : 0 < ε) (p : radialBody ε) : 0 < p.val.1 :=
  hε.trans_le p.property.1

/-- Genuine polar coordinates on the whole closed complement, including its
two boundary faces. The radial coordinate is never zero. -/
def coordinates {ε : ℝ} (hε : 0 < ε) : Space ε ≃ₜ Circle × radialBody ε where
  toFun p := (phase p.val.1 (first_ne_zero hε p),
    ⟨(‖p.val.1‖, p.val.2), p.property.2, p.property.1⟩)
  invFun p := ⟨((p.2.val.1 : ℂ) * (p.1 : ℂ), p.2.val.2), by
    have hn : ‖(p.2.val.1 : ℂ) * (p.1 : ℂ)‖ = p.2.val.1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (radial_pos hε p.2), Circle.norm_coe, mul_one]
    change _ ≤ 1 ∧ ε ≤ _
    rw [hn]
    exact ⟨p.2.property.2, p.2.property.1⟩⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change (‖p.val.1‖ : ℂ) * (p.val.1 / (‖p.val.1‖ : ℂ)) = p.val.1
      exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr
        (norm_ne_zero_iff.mpr (first_ne_zero hε p)))
    · rfl
  right_inv p := by
    have hn : ‖(p.2.val.1 : ℂ) * (p.1 : ℂ)‖ = p.2.val.1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (radial_pos hε p.2), Circle.norm_coe, mul_one]
    apply Prod.ext
    · apply Subtype.ext
      change ((p.2.val.1 : ℂ) * (p.1 : ℂ)) /
        (‖(p.2.val.1 : ℂ) * (p.1 : ℂ)‖ : ℂ) = (p.1 : ℂ)
      rw [hn]
      exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (radial_pos hε p.2).ne')
    · apply Subtype.ext
      exact Prod.ext hn rfl
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      let g : Space ε → ℂ := fun p => p.val.1
      have hg : Continuous g := continuous_fst.comp continuous_subtype_val
      exact hg.div (Complex.continuous_ofReal.comp hg.norm)
        (fun p => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (first_ne_zero hε p)))
    · apply Continuous.subtype_mk
      exact (continuous_fst.comp continuous_subtype_val).norm.prodMk
        (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    fun_prop

@[simp] theorem coordinates_radial {ε : ℝ} (hε : 0 < ε) (p : Space ε) :
    ((coordinates hε p).2 : ℝ × ℂ) = (‖p.val.1‖, p.val.2) := rfl

@[simp] theorem coordinates_phase {ε : ℝ} (hε : 0 < ε) (p : Space ε) :
    (coordinates hε p).1 = phase p.val.1 (first_ne_zero hε p) := rfl

/-- The original S3 face is literally the equality face of the Euclidean
ball equation; it is not redefined using an image of the plumbing model. -/
def sphereFace (ε : ℝ) : Set (Space ε) :=
  {p | ‖p.val.1‖ ^ 2 + ‖p.val.2‖ ^ 2 = 1}

theorem reference_tube_mem {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (hr1 : r < 1)
    (hsmall : ε ^ 2 + r ^ 2 ≤ 1)
    (p : loopCircle × closedBall (0 : ℂ) r) :
    (StandardKirbyReference.tube r hr hr1 p).val ∈ carrier ε := by
  have hw := mem_closedBall_zero_iff.mp p.2.property
  have hw1 : (p.2 : ℂ) ∈ ball 0 1 := mem_ball_zero_iff.mpr (hw.trans_lt hr1)
  have hh := StandardKirbyReference.height_pos hw1
  have hs := StandardKirbyReference.height_sq hw1
  refine ⟨(StandardKirbyReference.tube r hr hr1 p).property.le, ?_⟩
  rw [StandardKirbyReference.tube_first, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hh, Circle.norm_coe, mul_one]
  nlinarith [norm_nonneg (p.2 : ℂ), sq_nonneg (r - ‖(p.2 : ℂ)‖)]

/-- The complete existing reference tube lies in the actual complement,
with every complex normal parameter unchanged. -/
def referenceTube {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (hr1 : r < 1)
    (hsmall : ε ^ 2 + r ^ 2 ≤ 1) :
    C(loopCircle × closedBall (0 : ℂ) r, Space ε) where
  toFun p := ⟨(StandardKirbyReference.tube r hr hr1 p).val,
    reference_tube_mem hε hr hr1 hsmall p⟩
  continuous_toFun := (continuous_subtype_val.comp
    (StandardKirbyReference.tube r hr hr1).continuous).subtype_mk _

@[simp] theorem referenceTube_value {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (hr1 : r < 1)
    (hsmall : ε ^ 2 + r ^ 2 ≤ 1) (p : loopCircle × closedBall (0 : ℂ) r) :
    (referenceTube hε hr hr1 hsmall p).val =
      ((StandardKirbyReference.height p.2 : ℂ) * (phaseCoordinate p.1 : ℂ), (p.2 : ℂ)) := rfl

theorem referenceTube_mem_sphereFace {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (hr1 : r < 1)
    (hsmall : ε ^ 2 + r ^ 2 ≤ 1) (p : loopCircle × closedBall (0 : ℂ) r) :
    referenceTube hε hr hr1 hsmall p ∈ sphereFace ε :=
  (StandardKirbyReference.tube r hr hr1 p).property

theorem isClosedEmbedding_referenceTube {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (hr1 : r < 1)
    (hsmall : ε ^ 2 + r ^ 2 ≤ 1) :
    IsClosedEmbedding (referenceTube hε hr hr1 hsmall) := by
  apply (referenceTube hε hr hr1 hsmall).continuous.isClosedEmbedding
  intro p q h
  apply (StandardKirbyReference.isClosedEmbedding_tube r hr hr1).injective
  apply Subtype.ext
  exact congrArg (fun x : Space ε => x.val) h

theorem coordinates_referenceTube_phase {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (hr1 : r < 1)
    (hsmall : ε ^ 2 + r ^ 2 ≤ 1) (p : loopCircle × closedBall (0 : ℂ) r) :
    (coordinates hε (referenceTube hε hr hr1 hsmall p)).1 = phaseCoordinate p.1 := by
  have hw1 : (p.2 : ℂ) ∈ ball 0 1 := mem_ball_zero_iff.mpr
    ((mem_closedBall_zero_iff.mp p.2.property).trans_lt hr1)
  have hh := StandardKirbyReference.height_pos hw1
  apply Subtype.ext
  change ((StandardKirbyReference.height p.2 : ℂ) * (phaseCoordinate p.1 : ℂ)) /
    (‖(StandardKirbyReference.height p.2 : ℂ) * (phaseCoordinate p.1 : ℂ)‖ : ℂ) = _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh, Circle.norm_coe, mul_one]
  exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hh.ne')

theorem coordinates_referenceTube_radial {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (hr1 : r < 1)
    (hsmall : ε ^ 2 + r ^ 2 ≤ 1) (p : loopCircle × closedBall (0 : ℂ) r) :
    ((coordinates hε (referenceTube hε hr hr1 hsmall p)).2 : ℝ × ℂ) =
      (StandardKirbyReference.height p.2, (p.2 : ℂ)) := by
  have hw1 : (p.2 : ℂ) ∈ ball 0 1 := mem_ball_zero_iff.mpr
    ((mem_closedBall_zero_iff.mp p.2.property).trans_lt hr1)
  apply Prod.ext
  · change ‖(StandardKirbyReference.height p.2 : ℂ) * (phaseCoordinate p.1 : ℂ)‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (StandardKirbyReference.height_pos hw1), Circle.norm_coe, mul_one]
  · rfl

end Poincare4D.StandardDottedComplement
