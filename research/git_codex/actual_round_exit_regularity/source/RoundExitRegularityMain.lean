import RoundExitRegularityCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRoundExitRegularity
open ActualRoundExitGerm

/-- The unchanged fixed-exit target follows from actual boundary cleanliness
of B and the original source geometry, with no new map or success premise. -/
theorem roundExitRegularityTarget_holds : roundExitRegularityTarget := by
  intro X _ _ _ _ r s O T Q S a b A C F N B α hs he hr
  exact ⟨lower_exit_sphere, actual_round_boundary_regularity B α hs he hr
    (-Complex.I) lower_exit_sphere lower_exit_not_corner⟩

end Poincare4D.ActualRoundExitRegularity
