import NativeCancelFlowLaws
import NativeOtherArmSupportEscape
import NativeArmAvoidsOfTube

/-! Exact other-arm consumer target. The width ceiling, full-time flow,
radius and finite time are outputs; comparison and avoidance are outputs. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeOtherArmNewFlowEscapeTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeCancelOutsideTargets
open NativeFullCancelConstsTargets NativeOtherArmEscapeTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

def nativeOtherArmNewFlowEscapeTarget : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ} (hε : 0<ε)
    (_hgood : F.nativeGoodPairAt ε p q hp hq)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε),
    ∃r : ℝ, 0<r ∧ ∀K : NativeFullCancelConsts C.data C.σ ε, K.δ'≤r →
      let CC : CanonicalFullCancelConsts D F hp hq ε := ⟨C,K⟩
      let k := canonicalFieldParameters D F hp hq hg hε hchart hlt CC
      ∃Φ : Flow ℝ (CappedCylinder (U:Set P)),
        (∀x, IsMIntegralCurve (fun t => Φ t x) k.field) ∧
        ContMDiff (𝓘(ℝ,ℝ).prod fiveModel) fiveModel ∞
          (fun z:ℝ×CappedCylinder (U:Set P) => Φ z.1 z.2) ∧
        ∃ρ₁ T₂ : ℝ, 0<ρ₁ ∧ 0≤T₂ ∧ ρ₁^2≤ε ∧
          ∀y : Fin 5→ℝ,
            morseNormalForm (D.chart q hq).hk (g q) y=g q-ε →
            C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y<0 →
            4*(‖negPart (D.chart q hq).hk y‖^2*‖posPart (D.chart q hq).hk y‖^2)≤ρ₁^4 →
            (∀s∈Icc 0 T₂, Φ s ((D.chart q hq).χ y)=F.flow s ((D.chart q hq).χ y)) ∧
            (∀s∈Icc 0 T₂, Φ s ((D.chart q hq).χ y)∉k.carrier) ∧
            g (Φ T₂ ((D.chart q hq).χ y))<a
#check @nativeOtherArmNewFlowEscapeTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeOtherArmNewFlowEscapeTargets
