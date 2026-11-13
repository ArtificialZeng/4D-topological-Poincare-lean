import PCollEstimate
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas
open BoundaryPeriodicLocal (gap epsilon phaseConstant leftParameter rightParameter)

def cornerFwd (negative : Bool) (d : ℝ) (x : ℝ × ℂ) : ℝ × ℝ × ℝ :=
  let b := collarBase negative d
    (AffineMap.lineMap (leftParameter negative) (rightParameter negative) (2 * x.1), x.2.re)
  collarAngle negative d (b.1, b.2, x.2.im)

theorem collarCoordR_eq (negative : Bool) (lam : ℝ → ℝ) (p : (ℝ × ℂ) × ℝ) :
    collarCoordR negative lam p = (p.2, cornerFwd negative (regDepth lam p.2 p.1.2) p.1) := rfl

theorem param_ne (negative : Bool) : rightParameter negative - leftParameter negative ≠ 0 := by
  have hg : gap = 1 / 8 := by
    simp only [BoundaryPeriodicLocal.gap, GlobalSelfPlumbing.portRadius, GlobalSelfPlumbing.normalRadius]
    norm_num
  cases negative <;> simp [BoundaryPeriodicLocal.rightParameter, BoundaryPeriodicLocal.leftParameter, hg] <;>
    nlinarith [Real.pi_pos]

theorem base_inv (negative : Bool) (d u r : ℝ) :
    collarBaseInv negative d (collarBase negative d (u, r)) = (u, r) := by
  cases negative
  · simp only [collarBaseInv, collarBase, Bool.false_eq_true, ↓reduceIte]
    ext <;> simp <;> ring
  · set b := collarBase true d (u, r) with hb
    have h1 : b.1 = (smoothGraph d (u + r / 2) - u + r / 2) / 2 := by simp [hb, collarBase]
    have h2 : b.2 = (smoothGraph d (u + r / 2) + u + 3 * r / 2) / 2 := by simp [hb, collarBase]
    have h3 : b.2 - b.1 = u + r / 2 := by rw [h1, h2]; ring
    simp only [collarBaseInv, ↓reduceIte]
    rw [h3]
    ext
    · simp only; rw [h1, h2]; ring
    · simp only; rw [h1, h2]; ring

theorem fwd_fst (negative : Bool) (d : ℝ) (x : ℝ × ℂ) :
    (cornerFwd negative d x).1 = (collarBase negative d
      (AffineMap.lineMap (leftParameter negative) (rightParameter negative) (2 * x.1), x.2.re)).1 := by
  simp [cornerFwd, collarAngle]

theorem im_fwd (negative : Bool) (d : ℝ) (x : ℝ × ℂ) : imOf negative (cornerFwd negative d x) = x.2.im := by
  cases negative <;> simp [imOf, cornerFwd, collarAngle, BoundaryPeriodicLocal.epsilon] <;> ring

theorem beta_fwd (negative : Bool) (d : ℝ) (x : ℝ × ℂ) :
    betaOf negative d (cornerFwd negative d x) = (collarBase negative d
      (AffineMap.lineMap (leftParameter negative) (rightParameter negative) (2 * x.1), x.2.re)).2 := by
  rw [betaOf, im_fwd]
  cases negative <;> simp [cornerFwd, collarAngle, BoundaryPeriodicLocal.epsilon]

theorem cornerInv_eq (negative : Bool) (d : ℝ) (y : ℝ × ℝ × ℝ) :
    cornerInv negative d y =
      (((collarBaseInv negative d (y.1, betaOf negative d y)).1 - leftParameter negative) /
          (rightParameter negative - leftParameter negative) / 2,
        ⟨(collarBaseInv negative d (y.1, betaOf negative d y)).2, imOf negative y⟩) := rfl

theorem cornerInv_fwd (negative : Bool) (d : ℝ) (x : ℝ × ℂ) :
    cornerInv negative d (cornerFwd negative d x) = x := by
  have hp := param_ne negative
  rw [cornerInv_eq, beta_fwd, fwd_fst, im_fwd]
  have hpair : ((collarBase negative d
      (AffineMap.lineMap (leftParameter negative) (rightParameter negative) (2 * x.1), x.2.re)).1,
      (collarBase negative d
      (AffineMap.lineMap (leftParameter negative) (rightParameter negative) (2 * x.1), x.2.re)).2) =
      collarBase negative d
      (AffineMap.lineMap (leftParameter negative) (rightParameter negative) (2 * x.1), x.2.re) := rfl
  rw [hpair, base_inv]
  ext
  · simp only [AffineMap.lineMap_apply_module]
    field_simp
    ring
  · simp
end Poincare4D.ParentCollarLead
