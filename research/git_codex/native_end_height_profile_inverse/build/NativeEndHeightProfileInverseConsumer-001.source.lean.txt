import NativeEndHeightProfileInverse

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped ContDiff
open Poincare4D.NativeRelativeCriticalSwap.NativeCancelPhysicalEnds
namespace Poincare4D.NativeEndHeightProfileInverseConsumer

theorem exact_raw_profile_inverse :
  ∀ a b h : ℝ, 0<h → 2*h<b-a →
    ∃ J : ℝ ≃ₜ ℝ,
      (∀ r, J r=endHeightProfile a b h r) ∧ StrictMono J ∧
      ContDiff ℝ ∞ (J : ℝ→ℝ) ∧ ContDiff ℝ ∞ (J.symm : ℝ→ℝ) ∧
      (∀ r, 0<deriv (J : ℝ→ℝ) r) ∧ (∀ r, 0<deriv (J.symm : ℝ→ℝ) r) ∧
      EqOn J id (Ioo a b)ᶜ ∧ EqOn J.symm id (Ioo a b)ᶜ ∧
      MapsTo J (Ioo a b) (Ioo a b) ∧ MapsTo J.symm (Ioo a b) (Ioo a b)
 :=
  Poincare4D.NativeEndHeightProfileInverse.nativeEndHeightProfileInverseTarget_holds

end Poincare4D.NativeEndHeightProfileInverseConsumer
