import NegativeLocalZeroCorners

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualNegativeLocalZeroCover
open Set
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualFullLocalArcFormula

/-- Full original negative open local arc, with both phase corners and time zero.
The original tree hypotheses are the only inputs. -/
theorem negativeLocalZeroCoverTarget_holds : negativeLocalZeroCoverTarget := by
  intro T _hT w hk τ₀ hτ₀
  change coverAt T w τ₀
  by_cases hleft:arcLongitudinal true τ₀=Real.pi/2
  · exact corner_cover T w hk τ₀ hτ₀ false hleft
  by_cases hright:arcLongitudinal true τ₀=3*Real.pi/2
  · exact corner_cover T w hk τ₀ hτ₀ true hright
  by_cases hL:arcLongitudinal true τ₀<Real.pi/2
  · exact away_cover T w hk τ₀ hτ₀ false false hL
  by_cases hR:arcLongitudinal true τ₀<3*Real.pi/2
  · exact away_cover T w hk τ₀ hτ₀ true false ⟨lt_of_le_of_ne (le_of_not_gt hL) (Ne.symm hleft),hR⟩
  · exact away_cover T w hk τ₀ hτ₀ false true (lt_of_le_of_ne (le_of_not_gt hR) (Ne.symm hright))
end Poincare4D.ActualNegativeLocalZeroCover
#print axioms Poincare4D.ActualNegativeLocalZeroCover.negativeLocalZeroCoverTarget_holds
