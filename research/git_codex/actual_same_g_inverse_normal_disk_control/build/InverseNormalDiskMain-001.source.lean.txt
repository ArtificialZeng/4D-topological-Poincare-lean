import InverseNormalDiskCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGInverseNormalDiskControl

theorem inverseNormalDiskControlTarget_holds : inverseNormalDiskControlTarget := by
  intro X _ _ _ _ cap g C P G c beta a S R U Dov rho hrho
  exact actual_inverse_disk_control Dov rho hrho

end Poincare4D.ActualSameGInverseNormalDiskControl
#print axioms Poincare4D.ActualSameGInverseNormalDiskControl.inverseNormalDiskControlTarget_holds
