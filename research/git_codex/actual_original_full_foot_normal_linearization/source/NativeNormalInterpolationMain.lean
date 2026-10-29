import NativeNormalJetCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeNormalLinearization
open Set Function Metric Topology
open scoped ContDiff

theorem nativeNormalInterpolationTarget_holds : nativeNormalInterpolationTarget := by
  intro Phi center O rho hO hr hf htrace
  refine ⟨native_interpolation_joint_smooth hO hr hf,?_,?_,?_,?_⟩
  · intro t z hz
    exact native_interpolation_zero htrace t hz
  · intro t z hz
    exact native_interpolation_jet hO hr hf htrace t hz
  · intro p
    simp [nativeInterpolation]
  · intro p
    simp [nativeInterpolation]

end Poincare4D.ActualNativeNormalLinearization
#print axioms Poincare4D.ActualNativeNormalLinearization.nativeNormalInterpolationTarget_holds
