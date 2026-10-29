import CrossHomotopyCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeCellCollapse
open Set Function Metric Topology unitInterval

theorem nativeCrossCollapseTarget_holds : nativeCrossCollapseTarget := by
  exact ⟨{
    retract_continuous := cross_retraction_continuous
    homotopy_continuous := cross_homotopy_continuous
    retract_axes := cross_maps_axes
    norm_decreases := cross_norm_decreases
    retract_fixed := fun _ hp => cross_fixed hp
    homotopy_fixed := fun t _ hp => cross_homotopy_fixed t hp
    homotopy_zero := cross_homotopy_zero
    homotopy_one := cross_homotopy_one
    closed_maps := cross_homotopy_closed
    open_maps := cross_homotopy_open
    left_wedge := fun t _ hp => ⟨cross_left_retraction hp,cross_left_homotopy t hp⟩
    right_wedge := fun t _ hp => ⟨cross_right_retraction hp,cross_right_homotopy t hp⟩
  }⟩

end Poincare4D.ActualNativeCellCollapse
#print axioms Poincare4D.ActualNativeCellCollapse.nativeCrossCollapseTarget_holds
