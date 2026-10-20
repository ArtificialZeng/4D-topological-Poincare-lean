import ActualRegularSuperlevelDeformation

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.ActualSuperlevelRegularDeformation
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open ActualNativeStageInclusionPi1

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U:Opens P} {g:CappedCylinder (U:Set P)→ℝ}
  {f₀:P→ℝ} {f₁:U→ℝ} {a b:ℝ}

/-- This is the FG.map of the LITERAL original superlevel inclusion
{g>=b}->{g>=a}, expressed by actual negative-function subtypes. No arbitrary
abstract group isomorphism, no source path connectedness and no Dneg input. -/
theorem actual_regular_superlevel_inclusion_pi1_bijective
    (D:OriginalMorseData U g f₀ f₁) (hab:a<b)
    (hreg:∀x,g x∈Icc a b→¬IsCriticalPointAt nativeModel g x)
    (hBreg:∀x:P,f₀ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg:∀x:U,f₁ x∈Icc a b→¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x)
    (x:SublevelSpace (fun y=>-g y) (-b)) :
    Bijective (FundamentalGroup.map
      (sublevelInclusion (g:=fun y=>-g y) (neg_le_neg hab.le)) x) := by
  obtain ⟨S⟩:=exists_actual_regular_superlevel_retraction D hab hreg hBreg hTreg
  exact S.inclusion_pi1_bijective x

end Poincare4D.ActualSuperlevelRegularDeformation
