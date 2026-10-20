import ActualRegularSuperlevelPi1
import FiniteHighSlabInduction

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.ActualFiniteReverseSlabPi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open ActualNativeStageInclusionPi1 ActualSuperlevelRegularDeformation ActualFiniteHighSlabPi1

variable {P:Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U:Opens P} {g:CappedCylinder (U:Set P)→ℝ} {f₀:P→ℝ} {f₁:U→ℝ} {a b:ℝ}

/-- The SAME genuine positive-g flow supplies target superlevel PC and the
LITERAL natural inclusion's pi1 map together. No negative global data. -/
theorem actual_regular_superlevel_connected_inclusion_pi1
    (D:OriginalMorseData U g f₀ f₁) (hab:a<b)
    (hreg:∀x,g x∈Icc a b→¬IsCriticalPointAt nativeModel g x)
    (hB:∀x:P,f₀ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hT:∀x:U,f₁ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x)
    [PathConnectedSpace (SublevelSpace (fun x=>-g x) (-b))] :
    PathConnectedSpace (SublevelSpace (fun x=>-g x) (-a)) ∧
      ∀x:SublevelSpace (fun y=>-g y) (-b),
        Bijective (FundamentalGroup.map
          (sublevelInclusion (g:=fun y=>-g y) (neg_le_neg hab.le)) x) := by
  obtain ⟨S⟩:=exists_actual_regular_superlevel_retraction D hab hreg hB hT
  exact ⟨upper_pathConnected_of_strong_retraction S,fun x=>S.inclusion_pi1_bijective x⟩

end Poincare4D.ActualFiniteReverseSlabPi1
