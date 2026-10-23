import CornerPolarRank
import CornerPLCoordinates

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteOuterCornerPS
open GlobalSelfPlumbing
open scoped ContDiff

def coordinate (n : ℕ) (c d : ℝ) (b : Bool) (p : E) : E :=
  ((FiniteKinkPorts.outerRadius n-(affineDeficits b p.1).1,
    normalRadius-(affineDeficits b p.1).2),(c+p.2.1,d+p.2.2))
def coordinateInverse (n : ℕ) (c d : ℝ) (b : Bool) (q : E) : E :=
  let u := FiniteKinkPorts.outerRadius n-q.1.1
  let v := normalRadius-q.1.2
  ((u-v,if b then v else u),(q.2.1-c,q.2.2-d))

theorem coordinate_contDiff (n : ℕ) (c d : ℝ) (b : Bool) :
    ContDiff ℝ ∞ (coordinate n c d b) := by
  cases b
  · change ContDiff ℝ ∞ (fun p : E =>
      ((FiniteKinkPorts.outerRadius n-p.1.2, normalRadius-(p.1.2-p.1.1)),
        (c+p.2.1,d+p.2.2)))
    fun_prop
  · change ContDiff ℝ ∞ (fun p : E =>
      ((FiniteKinkPorts.outerRadius n-(p.1.2+p.1.1), normalRadius-p.1.2),
        (c+p.2.1,d+p.2.2)))
    fun_prop

theorem coordinateInverse_contDiff (n : ℕ) (c d : ℝ) (b : Bool) :
    ContDiff ℝ ∞ (coordinateInverse n c d b) := by
  cases b
  · change ContDiff ℝ ∞ (fun q : E =>
      (((FiniteKinkPorts.outerRadius n-q.1.1)-(normalRadius-q.1.2),
        FiniteKinkPorts.outerRadius n-q.1.1),(q.2.1-c,q.2.2-d)))
    fun_prop
  · change ContDiff ℝ ∞ (fun q : E =>
      (((FiniteKinkPorts.outerRadius n-q.1.1)-(normalRadius-q.1.2),
        normalRadius-q.1.2),(q.2.1-c,q.2.2-d)))
    fun_prop

theorem coordinate_leftInverse (n : ℕ) (c d : ℝ) (b : Bool) :
    Function.LeftInverse (coordinateInverse n c d b) (coordinate n c d b) := by
  intro p
  cases b <;> dsimp [coordinateInverse,coordinate,affineDeficits] <;>
    apply Prod.ext <;> apply Prod.ext <;> dsimp <;> ring

theorem coordinate_derivative_injective (n : ℕ) (c d : ℝ) (b : Bool) (p : E) :
    Function.Injective (fderiv ℝ (coordinate n c d b) p) :=
  ActualCorrectedSeamImmersion.derivative_injective_of_leftInverse
    (coordinate_contDiff n c d b) (coordinateInverse_contDiff n c d b)
    (coordinate_leftInverse n c d b) p

theorem affineDeficits_agrees (b : Bool) (p : E) (h : onPiece b p) :
    affineDeficits b p.1 = deficits p.1 := by
  cases b
  · change p.1.1 ≤ 0 at h
    simp [affineDeficits,deficits,max_eq_right h,max_eq_left (neg_nonneg.mpr h),sub_eq_add_neg]
  · change 0 ≤ p.1.1 at h
    simp [affineDeficits,deficits,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]

theorem extension_agrees (n : ℕ) (c d : ℝ) (b : Bool) (p : E) (h : onPiece b p) :
    extension n c d b p = physical n c d p := by
  simp only [extension,physical,affineDeficits_agrees b p h]

theorem extension_eq (n : ℕ) (c d : ℝ) (b : Bool) :
    extension n c d b = polar ∘ coordinate n c d b := rfl

theorem extension_contDiff (n : ℕ) (c d : ℝ) (b : Bool) :
    ContDiff ℝ ∞ (extension n c d b) :=
  polar_contDiff.comp (coordinate_contDiff n c d b)

theorem coordinate_radii_pos (n : ℕ) (c d : ℝ) (b : Bool) (p : domain)
    (h : onPiece b (raw p.val)) :
    0 < (coordinate n c d b (raw p.val)).1.1 ∧
    0 < (coordinate n c d b (raw p.val)).1.2 := by
  have he := affineDeficits_agrees b (raw p.val) h
  simp only [coordinate,he]
  have h1 := p.property.1
  have h2 := p.property.2.1
  have hn := Nat.cast_nonneg (α := ℝ) n
  change 0 < FiniteKinkPorts.outerRadius n - (deficits p.val.1.val).1 ∧
    0 < normalRadius-(deficits p.val.1.val).2
  dsimp [FiniteKinkPorts.outerRadius] at *
  constructor
  · linarith
  · norm_num [normalRadius] at h2 ⊢
    linarith

theorem extension_derivative_injective (n : ℕ) (c d : ℝ) (b : Bool) (p : domain)
    (h : onPiece b (raw p.val)) :
    Function.Injective (fderiv ℝ (extension n c d b) (raw p.val)) := by
  have hr := coordinate_radii_pos n c d b p h
  rw [extension_eq,fderiv_comp _ (polar_contDiff.differentiable (by simp) _)
    ((coordinate_contDiff n c d b).differentiable (by simp) _)]
  exact (polar_derivative_injective _ hr.1.ne' hr.2.ne').comp
    (coordinate_derivative_injective n c d b _)

end Poincare4D.ActualFiniteOuterCornerPS
