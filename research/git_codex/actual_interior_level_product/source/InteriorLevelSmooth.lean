import InteriorLevelMain

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.InteriorLevelSmooth
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism NativeComparisonTransport CountableMorseSupplier ProperMorseHandleCharts
open NativeRelativeCriticalSwap InteriorCorridorTargets InteriorCorridorUniform InteriorLevelTargets InteriorLevelRoom
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {K O : Set (CappedCylinder (U:Set P))}

/-- Genuine ambient smooth clock; no smooth structure on the level is asserted. -/
theorem ambient_clock_smooth (D₀ : OriginalMorseData U g f₀ f₁) (a : ℝ) :
    ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ (fun y=>g y-a) :=
  D₀.smooth.sub contMDiff_const

/-- The ambient point formula of the inverse is smooth on all SAME W. -/
theorem ambient_backflow_smooth (D₀ : OriginalMorseData U g f₀ f₁)
    (A : InteriorField g K O) (F : CompleteCorridorFlow A) (a : ℝ) :
    ContMDiff nativeModel nativeModel ∞ (fun y=>F.flow (-(g y-a)) y) :=
  F.smooth.comp (((ambient_clock_smooth D₀ a).neg).prodMk contMDiff_id)

/-- The ambient forward point formula is the actual produced smooth flow. -/
theorem ambient_forward_smooth (A : InteriorField g K O) (F : CompleteCorridorFlow A) :
    ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞
      (fun z : ℝ×CappedCylinder (U:Set P)=>F.flow z.1 z.2) := F.smooth

#print axioms ambient_backflow_smooth
end Poincare4D.InteriorLevelSmooth
