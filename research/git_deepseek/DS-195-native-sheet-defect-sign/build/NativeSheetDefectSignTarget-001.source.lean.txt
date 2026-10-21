import NativeCancelBufferCone
import NativeCancelHdB

/-! Exact raw selected-sheet axial-defect sign radius for native Good.hLsigma.
This file defines an OPEN proposition; no desired sign theorem is asserted. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeSheetDefectSignTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CancelBufferCone NativeLevelTransitionTargets NativeCancelHdBTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Produce a genuine positive actual-sheet radius from the SAME original
raw D/F and SAME C. No FullConsts/Good/desired sign radius is an input. -/
def nativeSheetDefectSignTarget [_instT2 : T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (_hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p ∈ ({p,q} : Finset (CappedCylinder (U:Set P))))
    (hq : q ∈ ({p,q} : Finset (CappedCylinder (U:Set P))))
    {ε : ℝ} (_hε : 0 < ε)
    (_hchart : ∀ r hr, (D.chart r hr).r₀^2 < 2*ε ∧ 8*ε < D.rm r hr^2)
    (_hlt : g p+2*ε < g q) (C : CanonicalBufferCone D F hp hq ε),
    let Y := pChartTransition F hp hq (g p+C.data.γ) (g q-C.data.ν) C.data.ν C.data.u₀
    ∃ r : ℝ, 0 < r ∧
      ∀ v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)), v ≠ 0 → ‖v‖ < r →
        axialDefectDifferential C.e₁ (Y v)
          (pChartZ F hp hq (g q-C.data.ν) C.data.ν (Y v)) < 0

#check @nativeSheetDefectSignTarget
#print nativeSheetDefectSignTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeSheetDefectSignTargets
