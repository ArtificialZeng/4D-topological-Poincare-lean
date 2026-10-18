import Poincare4D.CocoreCylinderCoordinates

/-! The existing marked long-cylinder ball coordinates extend to a genuine
homeomorphism of the whole ambient three-space. This preserves the already
chosen ball coordinates; no new arbitrary ball parameterization is used. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.LongCylinderAmbient
open Set Metric Topology unitInterval
open GlobalSelfPlumbing ActualParentKirbyBridge
open CocoreCylinderCoordinates

/-- Global version of the long-cylinder height conversion. -/
def height : ℝ ≃ₜ ℝ where
  toFun u := 2 * u - 3
  invFun y := (y + 3) / 2
  left_inv u := by dsimp; ring
  right_inv y := by dsimp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The actual global ambient extension of `longCylinderBall`. -/
def ambient {r : ℝ} (hr : 0 < r) : (ℝ × ℂ) ≃ₜ CocoreBall.E3 :=
  (height.prodCongr (Homeomorph.smulOfNeZero (normalRadius / r)
      (div_ne_zero (by norm_num [normalRadius]) hr.ne'))).trans
    (CocoreBall.linearCoordinates.trans CocoreBall.ambientHomeomorph)

theorem ambient_apply {r : ℝ} (hr : 0 < r) (p : ℝ × ℂ) :
    ambient hr p = CocoreBall.ambientHomeomorph
      (CocoreBall.linearCoordinates (2 * p.1 - 3, (normalRadius / r) • p.2)) := rfl

/-- Every point of the original closed long cylinder has exactly its existing
chosen ball coordinate, including both ends and the entire normal disk edge. -/
theorem ambient_longCylinder {r : ℝ} (hr : 0 < r)
    (p : Icc (0 : ℝ) 3 × closedBall (0 : ℂ) r) :
    ambient hr ((p.1 : ℝ), (p.2 : ℂ)) = (longCylinderBall hr p : CocoreBall.E3) := by
  rw [ambient_apply]
  change _ = CocoreBall.ambientHomeomorph (CocoreBall.linearCoordinates
    (((homeomorph hr).symm ((iccHomeoI 0 3 (by norm_num)) p.1, p.2)).1,
      ((homeomorph hr).symm ((iccHomeoI 0 3 (by norm_num)) p.1, p.2)).2))
  congr 2
  apply Prod.ext
  · rw [homeomorph_symm_height]
    rw [iccHomeoI_apply_coe]
    ring
  · rw [homeomorph_symm_normal]

theorem ambient_symm_longCylinder {r : ℝ} (hr : 0 < r)
    (p : Icc (0 : ℝ) 3 × closedBall (0 : ℂ) r) :
    (ambient hr).symm (longCylinderBall hr p : CocoreBall.E3) =
      ((p.1 : ℝ), (p.2 : ℂ)) := by
  rw [← ambient_longCylinder hr p, Homeomorph.symm_apply_apply]

theorem ambient_symm_ball {r : ℝ} (hr : 0 < r)
    (d : closedBall (0 : CocoreBall.E3) 1) :
    (ambient hr).symm (d : CocoreBall.E3) =
      ((((longCylinderBall hr).symm d).1 : ℝ), (((longCylinderBall hr).symm d).2 : ℂ)) := by
  simpa only [Homeomorph.apply_symm_apply] using
    ambient_symm_longCylinder hr ((longCylinderBall hr).symm d)

end Poincare4D.LongCylinderAmbient
