import NativeCancelBufferCone
import NativeFullCancelConsts

/-! The exact arbitrary-small FULL constants producer before Good chooses widths.
This file defines an OPEN target and asserts no target-holds theorem. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeSmallFullCancelConstsTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CancelBufferCone NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Produce ALL native full constants at an arbitrarily small transverse width,
from the SAME actual canonical buffer cone and original raw hypotheses.
Neither desired hdB/hcone nor any already successful FullConsts/Good is input. -/
def nativeSmallFullCancelConstsTarget [_instT2 : T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (_hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p ∈ ({p,q} : Finset (CappedCylinder (U:Set P))))
    (hq : q ∈ ({p,q} : Finset (CappedCylinder (U:Set P))))
    {ε : ℝ} (_hε : 0 < ε)
    (_hchart : ∀ r hr, (D.chart r hr).r₀^2 < 2*ε ∧ 8*ε < D.rm r hr^2)
    (_hlt : g p+2*ε < g q) (C : CanonicalBufferCone D F hp hq ε),
    ∀ R : ℝ, 0 < R → ∃ K : NativeFullCancelConsts C.data C.σ ε, K.δ' < R

#check @nativeSmallFullCancelConstsTarget
#print nativeSmallFullCancelConstsTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeSmallFullCancelConstsTargets
