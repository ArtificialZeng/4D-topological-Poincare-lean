import UnitSelfRoom
import UnitSelfPairCore
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapSelfPairPreservation
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitPolarTwistPatch ActualUnitCapIntegerInsertion
open ActualOriginalSameCapBoundaryFrame ActualUnitGClearIntegerRepair

theorem unitSelfGClearRepairTarget_holds : unitSelfGClearRepairTarget := by
  intro X _ _ _ _ cap g C hC hg hc himm oldHint c theta0 beta a U hU caller M Dold
    hopen hpU hpg hcaller ha hcol hsource hunique
  obtain ⟨room⟩ := unitSelfCollarRoomTarget_holds X cap hc.continuous.continuousOn
    c theta0 beta a U ha hopen hpU (hsource theta0) hunique
  have hU0 : ∀ x∈room.U0,JFour.IsInteriorPoint x := fun x hx=>hU x (room.subset_U hx)
  obtain ⟨R⟩ := actual_unit_g_clear_integer_repair X cap g C hC hg hc himm oldHint c theta0 beta a room.U0
    hU0 caller M Dold room.open_U0 room.contains_anchor hpg hcaller ha hcol hsource
  have hiso : SourceCollarIsolated cap c beta a R.O := fun z hz hzo=>
    room.source_isolated z hz (R.subset_U hzo)
  have hs (m : ℤ) : Nonempty (UnitCapSelfPairData (R.F.L m)) :=
    unitSelfPairChosenTarget_holds X cap c theta0 beta a R.O R.E m caller (R.F.L m) hcol hiso
  exact ⟨{room:=room,repaired:=R,all_self:=fun m=>Classical.choice (hs m)}⟩
end Poincare4D.ActualUnitCapSelfPairPreservation
#print axioms Poincare4D.ActualUnitCapSelfPairPreservation.unitSelfGClearRepairTarget_holds
