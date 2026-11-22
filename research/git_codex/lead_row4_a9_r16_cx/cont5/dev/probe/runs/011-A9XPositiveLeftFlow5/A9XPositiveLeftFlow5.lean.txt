import A9XNegativeSeamRead4

noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.A9X
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (leftParameter rightParameter gap localCoordinates polarMap)

theorem positiveFirstArm_flow (l : ℝ) (hl : l ≤ 0)
    (hm : l ∈ Icc (leftParameter false) (rightParameter false)) (u : unitInterval) :
    generatorLocalFlowCoords false (generatorTimeAt false l hm) u =
      (((u : ℝ)*normalRadius+(2-(u : ℝ))*(-l)) • (Circle.exp (Real.pi/2) : ℂ),
        ((u : ℝ)*normalRadius) • (Circle.exp (Real.pi/2) : ℂ)) := by
  have hg : Real.pi/2+l ∈ Icc (leftParameter true) (rightParameter true) := by
    have hm₀ : -gap ≤ l := hm.1
    change Real.pi/2-gap ≤ Real.pi/2+l ∧ Real.pi/2+l ≤ 3*Real.pi/2+gap
    exact ⟨by linarith,by linarith [Real.pi_pos,BoundaryPeriodicLocal.gap_pos]⟩
  have hl' : Real.pi/2+l ≤ Real.pi/2 := by linarith
  have hread : generatorLocalCoordinates false (generatorTimeAt false l hm) =
      generatorLocalCoordinates true (generatorTimeAt true (Real.pi/2+l) hg) := by
    rw [negativeLeft_boundary _ hl' hg,generatorLocalCoordinates,generatorTimeAt_read]
    have e : localCoordinates false (l,0,0) = (-l,Real.pi/2,Real.pi/2) := by
      change (-l,Real.pi/2+0/2+(1:ℝ)*BoundaryPeriodicLocal.weight (-l)*0,
        -(1:ℝ)*(Real.pi/2+0/2)+Real.pi+(1-BoundaryPeriodicLocal.weight (-l))*0) = _
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring
    rw [e,show Real.pi/2-(Real.pi/2+l) = -l by ring]
    simp [polarMap,LocalPlumbingBoundary.firstRadius,LocalPlumbingBoundary.secondRadius,hl]
  rw [generatorLocalFlowCoords,hread,← generatorLocalFlowCoords,negativeLeft_flow _ hl' hg]
  rw [show Real.pi/2-(Real.pi/2+l) = -l by ring]

theorem joinExp_threeHalfPi : (Circle.exp (3*Real.pi/2) : ℂ) = -Complex.I := by
  rw [Circle.coe_exp]
  have he : ((3*Real.pi/2 : ℝ) : ℂ) * Complex.I =
      ((Real.pi/2 : ℝ) : ℂ)*Complex.I + (Real.pi : ℂ)*Complex.I := by push_cast; ring
  rw [he,Complex.exp_add,Complex.exp_pi_mul_I,← Circle.coe_exp,circleExp_halfPi,mul_neg,mul_one]

end Poincare4D.A9X
