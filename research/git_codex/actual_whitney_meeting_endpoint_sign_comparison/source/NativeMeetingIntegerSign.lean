import NativeMeetingMatrixAlgebra

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualWhitneyMeetingEndpointSignComparison

/-- Integer-valued sign keeps all orientation corrections under multiplication. -/
theorem integerSign_mul (x y : ℝ) : integerSign (x*y)=integerSign x*integerSign y := by
  simp [integerSign,sign_mul]

theorem integerSign_self_mul {x : ℝ} (hx : x≠0) : integerSign x*integerSign x=1 := by
  rcases lt_or_gt_of_ne hx with hn|hp
  · simp [integerSign,sign_neg hn]
  · simp [integerSign,sign_pos hp]

/-- Solve the genuine determinant identity for the actual intersection coefficient;
nonzero correction determinants are proved geometrically in the actual consumer. -/
theorem integerSign_solve_corrections (d k c j p : ℝ)
    (hk : k≠0) (hc : c≠0) (hp : p≠0) (hd : d=k*c*j*p) :
    integerSign j=integerSign d*integerSign k*integerSign c*integerSign p := by
  rw [hd,integerSign_mul,integerSign_mul,integerSign_mul]
  calc
    integerSign j=(integerSign k*integerSign k)*(integerSign c*integerSign c)*
        (integerSign p*integerSign p)*integerSign j := by
      rw [integerSign_self_mul hk,integerSign_self_mul hc,integerSign_self_mul hp]
      ring
    _= _ := by ring

end Poincare4D.ActualWhitneyMeetingEndpointSignComparison
#print axioms Poincare4D.ActualWhitneyMeetingEndpointSignComparison.integerSign_solve_corrections
