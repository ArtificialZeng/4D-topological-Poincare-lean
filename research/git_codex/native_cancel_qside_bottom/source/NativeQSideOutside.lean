import NativeQSideGeometry

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottom
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeCancelOutsideTargets
open NativeFullCancelConstsTargets NativeLevelTransitionTargets NativeCancelHdBTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance


open GoodCancelConsts NativeQRegionGeometryTargets NativeQPositiveFaceTargets NativeQSideBottomTargets
open NativeQChartFlowODETargets NativeQPositiveCoefficientTargets NativeTransverseFieldTargets NativeQChartZTargets
variable [T2Space P] {p q : CappedCylinder (U:Set P)}
  (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
  (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
  (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ} (hε : 0<ε)
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
  (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
  (K : NativeFullCancelConsts C.data C.σ ε) (G : NativeGood C K hg hε hchart hlt)
local notation "ν" => (GoodCancelConsts.νMax C K hg hε hchart hlt)
local notation "Q" => (qRegion C K hg hε hchart hlt)
local notation "N" => (qNegativeRegion C K hg hε hchart hlt)
local notation "A" => (qAxis C K hg hε hchart hlt)
local notation "Bq" => ((D.chart q hq).χ '' {y | morseNorm 5 y^2<3*ε})

include G
/-- Forward avoidance comparison for the GIVEN actual Φ. This is the native
counterpart of reference CancelFlow 268, reusable by LEAD-005. -/
theorem flow_eq_cancellationFlow_of_avoid
    (Φ : Flow ℝ (CappedCylinder (U:Set P)))
    (hcurve : ∀ z, IsMIntegralCurve (fun t=>Φ t z) (GoodCancelConsts.parameters C K hg hε hchart hlt).field)
    {x : CappedCylinder (U:Set P)} {T : ℝ}
    (havoid : ∀ s∈Ico 0 T, Φ s x∉(GoodCancelConsts.parameters C K hg hε hchart hlt).carrier) :
    ∀ s∈Icc 0 T, F.flow s x=Φ s x := by
  apply Poincare4D.NativeCancelDynamicsTools.integralCurve_eq_on_Icc_of_agree
    ((GoodCancelConsts.parameters C K hg hε hchart hlt).contMDiff_field.of_le (by simp : (1:ℕ∞ω)≤∞))
    (GoodCancelConsts.parameters C K hg hε hchart hlt).isClosed_carrier.isOpen_compl
    (fun x hx=>(GoodCancelConsts.parameters C K hg hε hchart hlt).field_eq_old_of_notMem hx)
    (hcurve x) (F.integral x) (by rw [Φ.map_zero_apply,F.flow_zero]) havoid

end Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottom
