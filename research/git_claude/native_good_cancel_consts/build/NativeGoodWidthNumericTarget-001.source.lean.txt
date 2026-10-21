import NativeGoodCancelConstsTarget
import NativeSmallFullCancelConsts

/-! Exact independent numeric phase. The final full Good target stays OPEN. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.GoodWidthNumericTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
/-- Choose full constants below arbitrary positive geometric ceilings, and
prove the actual 8-bound and G6-bound numerically. No sign/capture/Good
certificate or desired successful K is a premise. -/
def nativeGoodWidthNumericTarget [_instT2 : T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (δDoublePrime rCarrier : ℝ), 0<δDoublePrime → 0<rCarrier →
    ∃ K : NativeFullCancelConsts C.data C.σ ε,
      K.δ'<δDoublePrime ∧ K.δ'≤rCarrier ∧ 8*K.δ'^2≤ε ∧ K.δ'^2≤ε/16 ∧
        K.δ'^2≤21*(2*ε-(D.chart q hq).r₀^2)*(2*C.data.ν-bufferEta D hp hq ε)/(384*ε)
#check @nativeGoodWidthNumericTarget
#print nativeGoodWidthNumericTarget
end Poincare4D.NativeRelativeCriticalSwap.GoodWidthNumericTargets
