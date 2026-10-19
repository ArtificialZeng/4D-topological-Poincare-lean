import Poincare4D.BoundaryPhaseCoordinates
import Poincare4D.GlobalPlumbingFilling
import Poincare4D.ActualKinkLoop

/-! Actual sphere and closed-disk coordinates on the child's outer attaching
solid torus. The full normal coordinate is retained. No framing comparison
with a zero longitude is asserted by this change of parameters. -/

noncomputable section

namespace Poincare4D.BoundaryTubeMarking

open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology GlobalSelfPlumbing BoundaryPhaseCoordinates

def circleCoordinate : sphere (0 : Plane) 3 ≃ₜ loopCircle :=
  (((sphereScale 3 (by norm_num)).symm.trans phaseCircleHomeomorph).trans
    (AddCircle.homeomorphCircle one_ne_zero).symm)

theorem circleCoordinate_symm_coe (z : loopCircle) :
    ((circleCoordinate.symm z : sphere (0 : Plane) 3) : Plane) =
      (3 : ℝ) • ((AddCircle.homeomorphCircle one_ne_zero z : Circle) : Plane) := rfl

theorem circleCoordinate_symm_coe_real (t : ℝ) :
    ((circleCoordinate.symm (t : loopCircle) : sphere (0 : Plane) 3) : Plane) =
      (3 : ℝ) • (Circle.exp (2*Real.pi*t) : Plane) := by
  rw [circleCoordinate_symm_coe, AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_apply_mk]
  simp only [div_one]

def diskScale (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    closedBall (0 : Plane) r ≃ₜ closedBall (0 : Plane) s where
  toFun z := ⟨(s/r) • (z : Plane), mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hs hr)]
    calc
      (s/r)*‖(z : Plane)‖ ≤ (s/r)*r :=
        mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp z.2) (div_pos hs hr).le
      _ = s := div_mul_cancel₀ s hr.ne')⟩
  invFun z := ⟨(r/s) • (z : Plane), mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hs)]
    calc
      (r/s)*‖(z : Plane)‖ ≤ (r/s)*s :=
        mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp z.2) (div_pos hr hs).le
      _ = r := div_mul_cancel₀ r hs.ne')⟩
  left_inv z := by
    apply Subtype.ext
    change (r/s) • ((s/r) • (z : Plane)) = z
    rw [smul_smul, show r/s*(s/r) = 1 by field_simp, one_smul]
  right_inv z := by
    apply Subtype.ext
    change (s/r) • ((r/s) • (z : Plane)) = z
    rw [smul_smul, show s/r*(r/s) = 1 by field_simp, one_smul]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val : Continuous (fun z : closedBall (0 : Plane) r =>
      (z : Plane))).const_smul (s/r)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val : Continuous (fun z : closedBall (0 : Plane) s =>
      (z : Plane))).const_smul (r/s)

theorem diskScale_coe (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (z : closedBall (0 : Plane) r) :
    ((diskScale r s hr hs z : closedBall (0 : Plane) s) : Plane) = (s/r) • (z : Plane) := rfl

theorem diskScale_symm_coe (r s : ℝ) (hr : 0 < r) (hs : 0 < s)
    (z : closedBall (0 : Plane) s) :
    (((diskScale r s hr hs).symm z : closedBall (0 : Plane) r) : Plane) =
      (r/s) • (z : Plane) := rfl

theorem diskScale_zero (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    diskScale r s hr hs ⟨0, by simp [hr.le]⟩ = ⟨0, by simp [hs.le]⟩ := by
  apply Subtype.ext
  simp only [diskScale_coe, smul_zero]

def torusCoordinates (δ : ℝ) (hδ : 0 < δ) :
    OuterTorus ≃ₜ loopCircle × closedBall (0 : Plane) δ :=
  circleCoordinate.prodCongr (diskScale normalRadius δ (by norm_num) hδ)

theorem torusCoordinates_apply (δ : ℝ) (hδ : 0 < δ) (p : OuterTorus) :
    torusCoordinates δ hδ p =
      (circleCoordinate p.1, diskScale normalRadius δ (by norm_num) hδ p.2) := rfl

theorem torusCoordinates_core (δ : ℝ) (hδ : 0 < δ) (z : sphere (0 : Plane) 3) :
    torusCoordinates δ hδ (z, GlobalPlumbingCore.normalZero) =
      (circleCoordinate z, ⟨0, by simp [hδ.le]⟩) := by
  refine Prod.ext ?_ ?_
  · rfl
  · exact diskScale_zero normalRadius δ (by norm_num) hδ

def boundaryCircleHomeomorph : CellBoundary 2 ≃ₜ loopCircle := ActualKinkLoop.boundaryCircle

theorem boundaryCircleHomeomorph_apply (s : CellBoundary 2) :
    boundaryCircleHomeomorph s = circleCoordinate (GlobalPlumbingFilling.boundaryParameter s) := by
  apply circleCoordinate.symm.injective
  rw [Homeomorph.symm_apply_apply]
  apply Subtype.ext
  rw [circleCoordinate_symm_coe]
  change (3 : ℝ) • ((AddCircle.homeomorphCircle one_ne_zero
    ((ActualKinkLoop.complexCircleBoundary.symm.trans
      (AddCircle.homeomorphCircle one_ne_zero).symm) s) : Circle) : Plane) = _
  rw [Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  rfl

end Poincare4D.BoundaryTubeMarking
