import UnitCapSectionMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapPrescribedSection
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualUnitCapIntegerInsertion

/-- The actual global insertion producer, followed by the strong SAME-L
section supplier. No L, sigma or non-tangency succeeds by assumption. -/
theorem actual_unit_cap_prescribed_section : unitCapPrescribedSectionInsertionTarget := by
  intro X _ _ _ _ cap hc himm c theta0 beta a U E m caller hcaller ha hcol hsource
  obtain ⟨L⟩ := unitCapIntegerInsertionTarget_holds X cap hc himm c theta0 beta a U E m caller hcaller
  exact ⟨L,actual_chosen_unit_cap_prescribed_section X cap hc himm c theta0 beta a U E m caller L ha hcol hsource⟩
end Poincare4D.ActualUnitCapPrescribedSection
#print axioms Poincare4D.ActualUnitCapPrescribedSection.actual_unit_cap_prescribed_section
