import OrderedCutLevelAtlas
import OriginalSmoothBufferTransport

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap
namespace Poincare4D.OriginalSlabOrderedRealization
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open OriginalCountableMorseDecomposition
variable {P:Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U:Opens P} {g g':CappedCylinder (U:Set P)→ℝ} {a b:ℝ}

/-- Band-internal injectivity and unchanged exterior values give genuine
GLOBAL native critical-value injectivity, using actual band preservation. -/
theorem modifiedWithin_global_native_injective
    (hmod:ModifiedWithin g a b g')
    (hcrit:∀x,IsCriticalPointAt nativeModel g' x↔IsCriticalPointAt nativeModel g x)
    (hold:InjOn g {x|IsCriticalPointAt nativeModel g x})
    (hband:InjOn g' {x|g' x∈Ioo a b∧IsCriticalPointAt nativeModel g' x}) :
    InjOn g' {x|IsCriticalPointAt nativeModel g' x} := by
  have hpre:∀x,g' x∈Ioo a b↔g x∈Ioo a b:=fun x=>Set.ext_iff.mp hmod.preimage_Ioo x
  intro x hx y hy hxy
  by_cases hxb:g' x∈Ioo a b
  · exact hband ⟨hxb,hx⟩ ⟨hxy ▸ hxb,hy⟩ hxy
  · have hyb:g' y∉Ioo a b:=by rwa [←hxy]
    have hxo:g x∉Ioo a b:=fun h=>hxb ((hpre x).mpr h)
    have hyo:g y∉Ioo a b:=fun h=>hyb ((hpre y).mpr h)
    exact hold ((hcrit x).mp hx) ((hcrit y).mp hy)
      ((hmod.eqOn hxo).symm.trans (hxy.trans (hmod.eqOn hyo)))

omit [ChartedSpace Euclidean4 P] in
/-- The explicit lower endpoint normalization is preserved by true
ModifiedWithin: inside the old slab the NEW value remains above a. -/
theorem modifiedWithin_normalized_lower_bound
    (hmod:ModifiedWithin g a b g') (hold:∀x,-3<g x) (ha:-3≤a) :
    ∀x,-3<g' x := by
  intro x
  by_cases hx:g x∈Ioo a b
  · exact ha.trans_lt (hmod.mapsTo hx).1
  · rw [hmod.eqOn hx]
    exact hold x

/-- New native critical values in the slab are physical-regular by the
ENTIRE original boundary-regular window. Outside they retain their original
physical-regular value. Neither property is supplied for the new function. -/
theorem modifiedWithin_native_values_physical_regular
    {f₀:P→ℝ} {f₁:U→ℝ}
    (hmod:ModifiedWithin g a b g')
    (hcrit:∀x,IsCriticalPointAt nativeModel g' x↔IsCriticalPointAt nativeModel g x)
    (hold:∀x,IsCriticalPointAt nativeModel g x→
      (∀y:P,f₀ y=g x→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ y)∧
      (∀y:U,f₁ y=g x→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ y))
    (hB:∀y:P,f₀ y∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ y)
    (hT:∀y:U,f₁ y∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ y) :
    ∀x,IsCriticalPointAt nativeModel g' x→
      (∀y:P,f₀ y=g' x→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ y)∧
      (∀y:U,f₁ y=g' x→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ y) := by
  intro x hx
  by_cases hxb:g x∈Ioo a b
  · have hnew:g' x∈Icc a b:=Ioo_subset_Icc_self (hmod.mapsTo hxb)
    constructor
    · intro y hy
      apply hB y
      rwa [hy]
    · intro y hy
      apply hT y
      rwa [hy]
  · rw [hmod.eqOn hxb]
    exact hold x ((hcrit x).mp hx)

end Poincare4D.OriginalSlabOrderedRealization
