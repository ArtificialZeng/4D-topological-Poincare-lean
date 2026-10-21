import NativeNegativeDualCharts

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeRelativeCriticalSwap.NativeNegativeDualChartCheckpoint
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CountableMorseSupplier
open NativeFlow NativeBoundaryFlow RegularLevelSmoothTransport

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit:Finset (CappedCylinder (U:Set P))}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

open NativeNegativeDualTargets NativeNegativeDualCharts

/-- The actual index, carrier and radii producer for every ORIGINAL critical
chart. Original criticality is derived, and original nondegeneracy comes from
the supplied actual MorseStrip on its original height interval. -/
def chartFamily (hM : MorseStrip fiveModel g a b) (D : GradientLikeStrip fiveModel g a b crit)
    (p : CappedCylinder (U:Set P)) (hp : p∈crit) : MorseNormalChart fiveModel (fun x=>-g x) p :=
  negatedChart (D.chart p hp) (hM.nondegenerate p
    (D.inStrip p hp (D.chart p hp).p_mem_image_ball) (critical_of_normalChart (D.chart p hp)))

theorem nativeNegativeDualChartTarget_holds :
    nativeNegativeDualChartTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) (crit:=crit) := by
  intro hg hab hM D F p hp
  refine ⟨chartFamily hM D p hp,rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩
  · exact negatedChart_apply _ _
  · exact negatedChart_symm_apply _ _
  · exact negatedChart_image_ball _ _
  · exact negatedChart_image_morse_le _ _

#print axioms nativeNegativeDualChartTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.NativeNegativeDualChartCheckpoint
