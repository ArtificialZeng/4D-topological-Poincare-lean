import FiniteReverseSlabInduction
import SameOriginalReverseStagePi1

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.ActualFiniteReverseSlabPi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open OriginalCountableMorseDecomposition ActualNativeStageInclusionPi1 ActualFiniteHighSlabPi1

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- The actual same-original singleton producer discharges the crossing
input consumed by finite reverse induction. No abstract `LocalReverseCrossingInput`
is assumed: every interval window and its original inclusion map are produced
from the original realization, critical-point injectivity and physical-end
regularity. -/
theorem local_reverse_crossing_of_actual_data
    (R : OriginalRealization U)
    (hinj : InjOn R.function {x | IsCriticalPointAt nativeModel R.function x})
    (hphysical : ∀x,IsCriticalPointAt nativeModel R.function x→
      (∀y:P,R.bottom_function y=R.function x→
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.bottom_function y) ∧
      (∀y:U,R.top_function y=R.function x→
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.top_function y)) :
    LocalReverseCrossingInput R := by
  intro q hq hk a b hqab
  have hab : a < b := hqab.1.trans hqab.2
  have hη : 0 < b-a := sub_pos.mpr hab
  obtain ⟨ℓ,r,hℓr,haℓ,hℓq,hqr,hrb,_hwidth,_hsym,honly,hregℓ,hregr,hcross⟩ :=
    Poincare4D.ActualReverseNativeStagePi1.exists_same_original_reverse_native_stage_pi1
      R hinj hphysical q hq hk a b hqab (b-a) hη
  exact ⟨ℓ,r,hℓr,haℓ,hℓq,hqr,hrb,honly,hregℓ,hregr,hcross⟩

/-- Finite original reverse slabs no longer require a supplied local-crossing
oracle: the same-original local producer is explicitly substituted. Other
outer interval hypotheses remain exactly those of finite induction. -/
theorem finite_reverse_slab_of_actual_data
    (R : OriginalRealization U)
    (hinj : InjOn R.function {x | IsCriticalPointAt nativeModel R.function x})
    (hphysical : ∀x,IsCriticalPointAt nativeModel R.function x→
      (∀y:P,R.bottom_function y=R.function x→
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.bottom_function y) ∧
      (∀y:U,R.top_function y=R.function x→
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.top_function y))
    (N : ℕ) :
    ∀a b:ℝ,(criticalSlab R a b).ncard=N→∀hab:a<b,
      RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function) a→
      RegularAt (g:=R.function) (f₀:=R.bottom_function) (f₁:=R.top_function) b→
      (∀x:P,R.bottom_function x∈Icc a b→
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.bottom_function x)→
      (∀x:U,R.top_function x∈Icc a b→
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R.top_function x)→
      (∀x,R.function x∈Ioo a b→IsCriticalPointAt nativeModel R.function x→
        morseIndex nativeModel R.function x≤2)→
      ∀_hPC:PathConnectedSpace (SublevelSpace (fun x=>-R.function x) (-b)),
        PathConnectedSpace (SublevelSpace (fun x=>-R.function x) (-a)) ∧
        ∀x:SublevelSpace (fun y=>-R.function y) (-b),
          Bijective (FundamentalGroup.map
            (sublevelInclusion (g:=fun y=>-R.function y) (neg_le_neg hab.le)) x) :=
  finite_reverse_slab_of_local_crossings R
    (local_reverse_crossing_of_actual_data R hinj hphysical) N

end Poincare4D.ActualFiniteReverseSlabPi1
