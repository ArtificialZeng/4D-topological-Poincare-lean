import UnitNormalMatchingCore
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapRelativeNormalMatching
/-- SAME chosen cap insertion and independently prescribed section, with
ACTUAL new global coordinates matching the whole unchanged source. Primitive
old coordinates/interior room remain explicitly visible in this target. -/
theorem actual_unit_cap_relative_normal_matching : unitCapRelativeNormalMatchingTarget :=
  unitCapRelativeNormalMatchingTarget_holds
end Poincare4D.ActualUnitCapRelativeNormalMatching
#print axioms Poincare4D.ActualUnitCapRelativeNormalMatching.actual_unit_cap_relative_normal_matching
