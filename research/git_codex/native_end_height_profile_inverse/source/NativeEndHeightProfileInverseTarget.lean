import NativeCancelEndProfile
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Hom.Set

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped ContDiff
open Poincare4D.NativeRelativeCriticalSwap.NativeCancelPhysicalEnds
namespace Poincare4D.NativeEndHeightProfileInverse

/-- Exact original interpolation profile, globally inverted without changing
its definition. All bounds are the existing SourceData collar bounds. -/
def nativeEndHeightProfileInverseTarget : Prop :=
  ∀ a b h : ℝ, 0<h → 2*h<b-a →
    ∃ J : ℝ ≃ₜ ℝ,
      (∀ r, J r=endHeightProfile a b h r) ∧ StrictMono J ∧
      ContDiff ℝ ∞ (J : ℝ→ℝ) ∧ ContDiff ℝ ∞ (J.symm : ℝ→ℝ) ∧
      (∀ r, 0<deriv (J : ℝ→ℝ) r) ∧ (∀ r, 0<deriv (J.symm : ℝ→ℝ) r) ∧
      EqOn J id (Ioo a b)ᶜ ∧ EqOn J.symm id (Ioo a b)ᶜ ∧
      MapsTo J (Ioo a b) (Ioo a b) ∧ MapsTo J.symm (Ioo a b) (Ioo a b)

#print nativeEndHeightProfileInverseTarget
end Poincare4D.NativeEndHeightProfileInverse
