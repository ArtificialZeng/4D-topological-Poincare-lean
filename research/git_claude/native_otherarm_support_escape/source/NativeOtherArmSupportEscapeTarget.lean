import NativeOtherArmEscape
import NativeMiddleTubeBasin

/-! Exact raw input producer specification. No theorem asserting it is supplied. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeOtherArmSupportEscapeTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts CancelBufferCone
open NativeOtherArmEscapeTargets CanonicalCancelConsts NativeFullCancelConstsTargets NativeCancelOutsideTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
/-- Produce a width ceiling; every actual full-constants field narrower than
it has a robust opposite epsilon-sheet family avoiding its ENTIRE actual
modification carrier. No successful carrier avoidance/basin/exit certificate
is an input. The ceiling is OUTPUT, later consumed by arbitrary-small width
choice. This is only Good.harm's original-flow producer, not Good itself. -/
def nativeOtherArmSupportEscapeTarget [_instT2 : T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p ∈ ({p,q} : Finset (CappedCylinder (U:Set P))))
    (hq : q ∈ ({p,q} : Finset (CappedCylinder (U:Set P))))
    (_hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ}
    (_hε : 0 < ε) (_hgood : F.nativeGoodPairAt ε p q hp hq)
    (_hchart : ∀ r hr, (D.chart r hr).r₀^2 < 2*ε ∧ 8*ε < D.rm r hr^2)
    (_hlt : g p+2*ε < g q) (C : CanonicalBufferCone D F hp hq ε),
  ∃ r : ℝ, 0 < r ∧ ∀ K : NativeFullCancelConsts C.data C.σ ε,
    K.δ' ≤ r →
    let CC : CanonicalFullCancelConsts D F hp hq ε := ⟨C,K⟩
    let k := canonicalFieldParameters D F hp hq _hg _hε _hchart _hlt CC
    ∃ ρ₁ T₂ : ℝ, 0 < ρ₁ ∧ 0 ≤ T₂ ∧ ρ₁^2 ≤ ε ∧
      g (F.flow T₂ (otherArmPoint D F hp hq C)) < a ∧
      ∀ y : Fin 5 → ℝ,
        morseNormalForm (D.chart q hq).hk (g q) y = g q-ε →
        C.σ * CancelModel.uq (D.chart q hq).hk C.data.hkq y < 0 →
        4 * (‖negPart (D.chart q hq).hk y‖^2 * ‖posPart (D.chart q hq).hk y‖^2) ≤ ρ₁^4 →
        (∀ s ∈ Icc 0 T₂, F.flow s ((D.chart q hq).χ y) ∉ k.carrier) ∧
        g (F.flow T₂ ((D.chart q hq).χ y)) < a
#check @nativeOtherArmSupportEscapeTarget
#print nativeOtherArmSupportEscapeTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeOtherArmSupportEscapeTargets
