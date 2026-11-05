import NativeTubeRoleFixedNormalCore
import NativeTubeRoleGlobalOfFixedNormal

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeTubeRoleCoefficient

/-- Actual supplier of the unchanged full global raw. The genuine fixed-normal
orientation leaf is discharged internally, then finite local-degree transport
and actual normal-parallel homotopies give one unit before all normals. -/
theorem nativeTubeRoleCoefficientTarget_holds : nativeTubeRoleCoefficientTarget :=
  nativeTubeRoleCoefficient_of_fixedNormalOrientation actual_native_fixed_normal_orientation

#print axioms nativeTubeRoleCoefficientTarget_holds
end Poincare4D.ActualNativeTubeRoleCoefficient
