import PCA2ReadoutPieces

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentCollarLead.PCA2
open ThreeStageSmoothAtlas

/-- Away from sigma=0 the radial row is not affine in true depth, even arbitrarily near zero. -/
theorem radial_midpoint_ne {σ d : ℝ} (hσ : 0 < σ) (hd : 0 < d) :
    collarRadius1 0 σ + collarRadius1 (2*d) σ ≠ 2*collarRadius1 d σ := by
  intro he
  let a := Real.sqrt (σ^2+d^2)
  let b := Real.sqrt (σ^2+(2*d)^2)
  have ha : a^2 = σ^2+d^2 := Real.sq_sqrt (by positivity)
  have hb : b^2 = σ^2+(2*d)^2 := Real.sq_sqrt (by positivity)
  have hz : Real.sqrt (σ^2+(0 : ℝ)^2) = σ := by simp [Real.sqrt_sq hσ.le]
  simp only [collarRadius1,hz] at he
  have hab : 2*a = σ+b := by dsimp [a,b]; linarith only [he]
  have hh := congrArg (fun x : ℝ => x^2) hab
  have hp : σ*(σ-b) = 0 := by nlinarith only [ha,hb,hh]
  have heq : σ-b = 0 := (mul_eq_zero.mp hp).resolve_left hσ.ne'
  nlinarith [sq_pos_of_pos hd]

example : collarRadius1 0 (1/8) + collarRadius1 (1/2048) (1/8) ≠
    2*collarRadius1 (1/4096) (1/8) := by
  simpa only [show (2 : ℝ)*(1/4096) = 1/2048 by norm_num] using
    radial_midpoint_ne (σ := 1/8) (d := 1/4096) (by norm_num) (by norm_num)

end Poincare4D.ParentCollarLead.PCA2
