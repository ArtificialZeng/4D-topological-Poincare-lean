import FiniteHighSlabInduction
import OriginalSlabOrderedRealization

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap
namespace Poincare4D.ActualFiniteHighSlabPi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open OriginalCountableMorseDecomposition ActualNativeStageInclusionPi1
variable {P:Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U:Opens P} {a b t:ℝ}

/-- Actual ORIGINAL-data finite high-index slab result. All critical
points/crossings/regular buffers are chosen internally from the genuine
proper compact-slab data. This is the pi1 map of the LITERAL inclusion. -/
theorem actual_finite_high_slab_pi1 (R:OriginalRealization U)
    (hinj:InjOn R.function {x|IsCriticalPointAt nativeModel R.function x})
    (hphysical:∀x,IsCriticalPointAt nativeModel R.function x→
      (∀y:P,R.bottom_function y=R.function x→
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.bottom_function y)∧
      (∀y:U,R.top_function y=R.function x→
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.top_function y))
    (hab:a<b)
    (ha:RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function) a)
    (hb:RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function) b)
    (hB:∀x:P,R.bottom_function x∈Icc a b→
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.bottom_function x)
    (hT:∀x:U,R.top_function x∈Icc a b→
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.top_function x)
    (hk:∀x,R.function x∈Ioo a b→IsCriticalPointAt nativeModel R.function x→
      3≤morseIndex nativeModel R.function x)
    (hPC:PathConnectedSpace (SublevelSpace R.function a)) :
    PathConnectedSpace (SublevelSpace R.function b) ∧
      ∀x:SublevelSpace R.function a,
        Bijective (FundamentalGroup.map (sublevelInclusion (g:=R.function) hab.le) x) :=
  actual_finite_high_slab_of_critical_count R hinj hphysical
    (criticalSlab R a b).ncard a b rfl hab ha hb hB hT hk hPC

/-- Genuine consumer on the SAME already rebuilt sorted R and its actual
cut t. The proved low-index threshold supplies high indices on (t,b),
without assuming all sphere-to-t intervals are regular. Endpoint b regularity
and actual LOWER path connectedness remain honestly explicit. -/
theorem actual_ordered_upper_slab_pi1 (R:OriginalRealization U)
    (hinj:InjOn R.function {x|IsCriticalPointAt nativeModel R.function x})
    (hphysical:∀x,IsCriticalPointAt nativeModel R.function x→
      (∀y:P,R.bottom_function y=R.function x→
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.bottom_function y)∧
      (∀y:U,R.top_function y=R.function x→
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.top_function y))
    (ht:t∈Ioo a b)
    (hrt:RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function) t)
    (hrb:RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function) b)
    (hB:∀x:P,R.bottom_function x∈Icc a b→
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.bottom_function x)
    (hT:∀x:U,R.top_function x∈Icc a b→
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.top_function x)
    (hlow:∀x,R.function x∈Ioo a b→IsCriticalPointAt nativeModel R.function x→
      morseIndex nativeModel R.function x≤2→R.function x<t)
    (hPC:PathConnectedSpace (SublevelSpace R.function t)) :
    PathConnectedSpace (SublevelSpace R.function b) ∧
      ∀x:SublevelSpace R.function t,
        Bijective (FundamentalGroup.map (sublevelInclusion (g:=R.function) ht.2.le) x) := by
  apply actual_finite_high_slab_pi1 R hinj hphysical ht.2 hrt hrb
    (fun x hx=>hB x ⟨ht.1.le.trans hx.1,hx.2⟩)
    (fun x hx=>hT x ⟨ht.1.le.trans hx.1,hx.2⟩) _ hPC
  intro x hx hc
  by_contra hn
  have hle:morseIndex nativeModel R.function x≤2:=by omega
  have hxt:=hlow x ⟨ht.1.trans hx.1,hx.2⟩ hc hle
  exact (not_lt_of_ge hx.1.le) hxt

end Poincare4D.ActualFiniteHighSlabPi1
