import NativeCancelBufferCone
import NativeLevelTransition

/-! Exact local sheet-neighborhood producer for the SAME original native D/F.
No FullCancelConsts, Good, successful radius or capture assertion is input. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeSheetNeighborhoodTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CancelBufferCone LevelTransition NativeLevelTransitionTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Native reference exists_r₁: small actual transverse sheet points have
small normal parameter, flow inside the actual p-ball and positive actual
p-axis component. All three conclusions are OUTPUTS from the original data. -/
def nativeSheetNeighborhoodTarget [_instT2 : T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q)
    (C : CanonicalBufferCone D F hp hq ε),
    ∃ r : ℝ, 0<r ∧ ∀ v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)),
      ‖v‖<r → ‖v‖^2<ε ∧
      flowedTransitionSheet F hq (g p+C.data.γ) (g q-C.data.ν) C.data.ν C.data.u₀ v ∈
        (D.chart p hp).χ '' {y | morseNorm 5 y^2<3*ε} ∧
      0<transitionAxial C.e₁
        (pChartTransition F hp hq (g p+C.data.γ) (g q-C.data.ν) C.data.ν C.data.u₀ v)

#check @nativeSheetNeighborhoodTarget
#print nativeSheetNeighborhoodTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeSheetNeighborhoodTargets
