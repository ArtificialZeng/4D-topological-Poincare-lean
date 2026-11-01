import UnitGClearRepairTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitGClearIntegerRepair
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitCapPrescribedSection
open ActualOriginalSameCapBoundaryFrame ActualUnitCapRelativeNormalMatching
open ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming ActualNormalQuotientBundle
open ActualUnitCapCommonOrientation ActualUnitCapRelativeIntegerChange
open ActualUnitCapGClearMixedTransfer

theorem unitGClearIntegerRepairTarget_holds : unitGClearIntegerRepairTarget := by
  intro X _ _ _ _ cap g C hC hg hc himm oldHint c theta0 beta a U hU caller M Dold
    hopen hpU hpg hcaller ha hcol hsource
  obtain ⟨O,ho,hOU,hpO,hclear,hE⟩ := actual_unit_g_clear_room (X:=X)
    cap g C hC hg c theta0 beta a U ha hopen hpU hpg (hsource theta0) hcol
  obtain ⟨E⟩ := hE
  have hO : ∀ x∈O,JFour.IsInteriorPoint x := fun x hx=>hU x (hOU hx)
  obtain ⟨F,hRepair⟩ := actual_unit_prescribed_section_repair X cap hc himm oldHint
    c theta0 beta a O hO E caller M Dold hcaller ha hcol hsource
  obtain ⟨Repair⟩ := hRepair
  have htransfer (m : ℤ) := actual_unit_g_clear_mixed_transfer (X:=X)
    cap g C c theta0 beta a O E m caller (F.L m) hclear
  refine ⟨{
    O := O
    open_O := ho
    subset_U := hOU
    contains_anchor := hpO
    g_clear := hclear
    E := E
    F := F
    repair := Repair
    mixed := fun m=>(htransfer m).1
    mixed_pairs := ?_
    mixed_germ := fun m=>(htransfer m).2 }⟩
  intro m
  ext p
  constructor
  · rintro ⟨hx,hy,hxy⟩
    exact ⟨hx,hy,((htransfer m).1 p.1 hx p.2 hy).mp hxy⟩
  · rintro ⟨hx,hy,hxy⟩
    exact ⟨hx,hy,((htransfer m).1 p.1 hx p.2 hy).mpr hxy⟩

end Poincare4D.ActualUnitGClearIntegerRepair
#print axioms Poincare4D.ActualUnitGClearIntegerRepair.unitGClearIntegerRepairTarget_holds
