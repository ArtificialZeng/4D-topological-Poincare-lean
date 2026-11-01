import UnitCommonOrientationCore
import UnitCapSectionMain
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapCommonOrientation
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion
open ActualUnitCapPrescribedSection ActualUnitCapNativeBottomCoordinates
open ActualUnitCapRelativeNormalMatching ActualUnitUniformIntegerInsertion

/-- Intermediate conditional ONLY on the exact independently proved native
bottom factory. Final Main supplies its real source-bound producer. -/
theorem unitCommonOrientationFamily_of_bottom (hBottom : unitCapBottomChosenTarget) :
    unitCommonOrientationFamilyTarget := by
  intro X _ _ _ _ cap hc himm oldHint C0 c theta0 beta a U hU E caller hcaller ha hcol hsource
  obtain ⟨D,b,epsilon,hb,hbq,he,hebound,hL⟩ :=
    actual_unit_uniform_insertion X cap hc himm c theta0 beta a U E caller hcaller
  let L : ∀ m : ℤ,UnitCapIntegerInsertionData E m caller := fun m=>Classical.choose (hL m)
  have hfixed : ∀ m,(L m).D=D ∧ (L m).commonBound=b ∧ (L m).P.epsilon=epsilon :=
    fun m=>Classical.choose_spec (hL m)
  let Sec : ∀ m,UnitCapPrescribedSectionData (L m) := fun m=>Classical.choice
    (actual_chosen_unit_cap_prescribed_section X cap hc himm c theta0 beta a U E m caller
      (L m) ha hcol hsource)
  let Bot : ∀ m,UnitCapBottomCoordinatesData (L m) (Sec m) := fun m=>Classical.choice
    (hBottom X cap c theta0 beta a U E m caller (L m) (Sec m))
  let Mat : ∀ m,UnitCapRelativeNormalMatchingData C0 (L m) (Sec m).sigma := fun m=>Classical.choice
    (actual_unit_cap_relative_normal_matching X cap hc C0 oldHint c theta0 beta a U hU
      E m caller (L m) (Sec m).sigma)
  obtain ⟨G⟩ := unitCommonOrientationGivenTarget_holds X cap hc C0 c theta0 beta a U E caller
    epsilon he L (fun m=>(hfixed m).2.2) Sec Bot Mat
  exact ⟨{
    D := D
    b := b
    epsilon := epsilon
    b_pos := hb
    b_quarter := hbq
    epsilon_pos := he
    epsilon_bound := hebound
    L := L
    fixed_D := fun m=>(hfixed m).1
    fixed_b := fun m=>(hfixed m).2.1
    fixed_epsilon := fun m=>(hfixed m).2.2
    Sec := Sec
    Bot := Bot
    Match := Mat
    common := G }⟩
end Poincare4D.ActualUnitCapCommonOrientation
#print axioms Poincare4D.ActualUnitCapCommonOrientation.unitCommonOrientationFamily_of_bottom
