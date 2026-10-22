import EndpointWhitneyTarget

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualEndpointWhitneyDeterminants
open ActualSmoothMorseNormalProducts WholeWhitneyCollar ActualTransverseSphereCornerChart

/-- A genuine independent pair in the original E2 normal plane has nonzero
literal two-coordinate determinant. -/
theorem normalDet_ne_zero_of_independent {v w : E2}
    (hi : LinearIndependent ℝ ![v,w]) : normalDet v w ≠ 0 := by
  intro hd
  have h0 : w 0 • v + (-v 0) • w = 0 := by
    ext i
    fin_cases i
    · change w 0 * v 0 + (-v 0) * w 0 = 0
      ring
    · change w 0 * v 1 + (-v 0) * w 1 = 0
      dsimp [normalDet] at hd
      nlinarith
  have h1 : w 1 • v + (-v 1) • w = 0 := by
    ext i
    fin_cases i
    · change w 1 * v 0 + (-v 1) * w 0 = 0
      dsimp [normalDet] at hd
      nlinarith
    · change w 1 * v 1 + (-v 1) * w 1 = 0
      ring
  have hv0 := (LinearIndependent.pair_iff.mp hi _ _ h0).2
  have hv1 := (LinearIndependent.pair_iff.mp hi _ _ h1).2
  have hv : v=0 := by
    ext i
    fin_cases i
    · change v 0 = 0
      linarith
    · change v 1 = 0
      linarith
  exact hi.ne_zero 0 hv

/-- First-normal annihilation and injectivity of the ACTUAL paired normals
make the second reading injective on the actual first-sheet derivative. -/
theorem second_reading_injective_of_pair
    (L : E2 →L[ℝ] (EuclideanSpace ℝ (Fin 4))) (NT NS : (EuclideanSpace ℝ (Fin 4)) →L[ℝ] E2)
    (hL : Injective L) (hpair : Injective (NT.prod NS))
    (hzero : ∀ v, NT (L v)=0) : Injective (NS.comp L) := by
  intro v w he
  apply hL
  apply hpair
  exact Prod.ext ((hzero v).trans (hzero w).symm) he

end Poincare4D.ActualEndpointWhitneyDeterminants
