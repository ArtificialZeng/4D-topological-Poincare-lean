import NativeNegativeDualFlow

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NativeRelativeCriticalSwap.NativeNegativeDualFinal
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

open NativeNegativeDualChartCheckpoint NativeNegativeDualCoordinates

open NativeNegativeDualStrip
open NativeNegativeDualFlow

/-- Exact raw native negative dual on the SAME original W. Every reversed
chart/field/flow datum is actually constructed, and no success premise remains. -/
theorem nativeNegativeDualTarget_holds :
    nativeNegativeDualTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) (crit:=crit) := by
  intro hg hab hM D F
  refine ⟨reversedStrip hM D,reversedFlow hM D F,
    Poincare4D.NativeNegativeDualReference.MorseStrip.neg hM,
    fun _=>rfl,?_,fun _ _=>rfl,?_,?_⟩
  · intro x
    exact congrFun (nativeField_neg hM D) x
  · intro p hp
    have hn := hM.nondegenerate p
      (D.inStrip p hp (D.chart p hp).p_mem_image_ball)
      (critical_of_normalChart (D.chart p hp))
    refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩
    · exact negatedChart_apply (D.chart p hp) hn
    · exact negatedChart_symm_apply (D.chart p hp) hn
    · exact negatedChart_image_ball (D.chart p hp) hn
    · exact negatedChart_image_morse_le (D.chart p hp) hn
  · intro x t
    exact F.ends x (-t)

#print axioms nativeNegativeDualTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.NativeNegativeDualFinal
