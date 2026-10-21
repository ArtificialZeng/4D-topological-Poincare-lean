import NativeQChartFlowODERecovery
import NativeQPositiveNegative

/-! Exact SAME-actual-field/flow local q-chart evolution targets.
Only a previously proved same-field integral curve is a dynamical input;
no desired chart ODE, coefficient, stay or escape certificate is assumed. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveLyapunovTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts NativeCancelOutsideTargets NativeTransverseFieldTargets
open NativeQPositiveCoefficientTargets NativeQChartFlowODETargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
  {hp : p ∈ ({p,q}:Finset (CappedCylinder (U:Set P)))}
  {hq : q ∈ ({p,q}:Finset (CappedCylinder (U:Set P)))}

/-! Exact actual SAME-new-field q positive-square Lyapunov supplier. The strict coefficient, derivative sign and zero set are outputs. No Good, desired rate or escape input. -/
def nativeQPositiveLyapunovTarget [_instT2 : T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p ∈ ({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q ∈ ({p,q}:Finset (CappedCylinder (U:Set P))))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ} (hε : 0 < ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2 < 2*ε ∧ 8*ε < D.rm r hr^2)
    (hlt : g p+2*ε < g q) (C : CanonicalFullCancelConsts D F hp hq ε),
    let k := canonicalFieldParameters D F hp hq hg hε hchart hlt C
    (∀ y : Fin 5 → ℝ, morseNorm 5 y^2 < 3*ε → qPositiveRate k y < 0) ∧
    ∀ Φ : Flow ℝ (CappedCylinder (U:Set P)),
      (∀ z, IsMIntegralCurve (fun t => Φ t z) k.field) →
      ∀ (x : CappedCylinder (U:Set P)) (s : ℝ),
        Φ s x ∈ (D.chart q hq).χ '' {y | morseNorm 5 y^2 < 3*ε} →
        let y := fun t => (D.chart q hq).χ.symm (Φ t x)
        let rate := 2*qPositiveRate k (y s)*‖posPart (D.chart q hq).hk (y s)‖^2
        HasDerivAt (fun t => ‖posPart (D.chart q hq).hk (y t)‖^2) rate s ∧
        rate ≤ 0 ∧ (rate = 0 ↔ posPart (D.chart q hq).hk (y s) = 0)

#check @nativeQPositiveLyapunovTarget
#print nativeQPositiveLyapunovTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveLyapunovTargets
