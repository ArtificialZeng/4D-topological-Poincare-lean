import UnitRelativeFamilyCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapRelativeIntegerChange
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitCapPrescribedSection
open ActualOriginalSameCapBoundaryFrame ActualUnitCapRelativeNormalMatching
open ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming ActualNormalQuotientBundle
open ActualUnitCapCommonOrientation

theorem unitPrescribedSectionRepairTarget_holds : unitPrescribedSectionRepairTarget := by
  intro X _ _ _ _ cap hc himm oldHint c theta0 beta a U hU E caller M Dold hcaller ha hcol hsource
  obtain ⟨F⟩ := actual_unit_common_orientation_family X cap hc himm oldHint Dold.coordinates
    c theta0 beta a U hU E caller hcaller ha hcol hsource
  exact ⟨F,unitRelativeIntegerFamilyTarget_holds X cap hc c theta0 beta a U E caller M Dold F⟩

theorem actual_unit_relative_integer_family : unitRelativeIntegerFamilyTarget :=
  unitRelativeIntegerFamilyTarget_holds

theorem actual_unit_prescribed_section_repair : unitPrescribedSectionRepairTarget :=
  unitPrescribedSectionRepairTarget_holds

end Poincare4D.ActualUnitCapRelativeIntegerChange
#print axioms Poincare4D.ActualUnitCapRelativeIntegerChange.actual_unit_relative_integer_family
#print axioms Poincare4D.ActualUnitCapRelativeIntegerChange.actual_unit_prescribed_section_repair
