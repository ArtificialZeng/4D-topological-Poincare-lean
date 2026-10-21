import NativeCancelFlowLaws
import NativeQChartZFormula
import NativeQPositiveCoefficient

/-! Exact SAME-actual-field/flow local q-chart evolution targets.
Only a previously proved same-field integral curve is a dynamical input;
no desired chart ODE, coefficient, stay or escape certificate is assumed. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQChartFlowODETargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts NativeCancelOutsideTargets NativeTransverseFieldTargets
open NativeQPositiveCoefficientTargets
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

/-- Literal previously proved q-chart pullback of the SAME k.field. -/
def qCancellationModel [_instT2 : T2Space P]
    (k : NativeCancelFieldAssembly.Parameters D F hp hq) (y : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ModelField.modelField (D.chart q hq).k k.rq y+k.qModel y+
    (if (D.chart q hq).χ y ∈ k.middle.orientedTube then
      (2*(k.middle.β ((D.chart q hq).χ y)*k.middle.ψ ((D.chart q hq).χ y))) •
        (-ModelField.modelField (D.chart q hq).k k.rq y)+
      (2*(k.middle.lam*(k.middle.β' ((D.chart q hq).χ y)*k.middle.ψ' ((D.chart q hq).χ y)))) •
        k.qChartZ y
    else 0)

/-- Reuse DS189's ACTUAL coefficient on the oriented tube; outside it the
middle modification is absent and the positive-coordinate rate is -theta. -/
def qPositiveRate [_instT2 : T2Space P]
    (k : NativeCancelFieldAssembly.Parameters D F hp hq) (y : Fin 5 → ℝ) : ℝ :=
  if (D.chart q hq).χ y ∈ k.middle.orientedTube then
    qPositiveCoefficient k.middle y else -ModelField.theta k.rq y

/-- Actual axial rate: original q-model plus actual q-push, and the full
negative-part contribution from the already proved qChartZ formula. -/
def qAxialRate [_instT2 : T2Space P]
    (k : NativeCancelFieldAssembly.Parameters D F hp hq) (y : Fin 5 → ℝ) : ℝ :=
  let x := (D.chart q hq).χ y
  let θ := ModelField.theta k.rq y
  let u := CancelModel.uq (D.chart q hq).hk k.middle.hkq y
  let zsq := ‖nativeTransverseZeta F hq k.middle.c₂ x‖^2
  let κ := (2*zsq+2*k.middle.ν)/(zsq+2*k.middle.ν)
  let usq := ‖negPart (D.chart q hq).hk y‖^2
  let vsq := ‖posPart (D.chart q hq).hk y‖^2
  θ*u+CancelModel.uq (D.chart q hq).hk k.middle.hkq (k.qModel y)+
    (if x ∈ k.middle.orientedTube then
      2*(k.middle.β x*k.middle.ψ x)*(-θ*u)+
        2*(k.middle.lam*(k.middle.β' x*k.middle.ψ' x))*
          ((-κ)*(vsq/(usq+vsq)))*u
    else 0)

/-- First actual NEW-flow q-chart consumer. The actual full constants C and
canonical k are FIXED; Phi is any existing Flow integral to THIS k.field.
A single actual q-ball membership is enough for all three local derivatives.
No Good, desired ODE/escape, old-F stay or qZ certificate is input. -/
def nativeQChartFlowODETarget [_instT2 : T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p ∈ ({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q ∈ ({p,q}:Finset (CappedCylinder (U:Set P))))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ} (hε : 0 < ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2 < 2*ε ∧ 8*ε < D.rm r hr^2)
    (hlt : g p+2*ε < g q) (C : CanonicalFullCancelConsts D F hp hq ε),
    let k := canonicalFieldParameters D F hp hq hg hε hchart hlt C
    ∀ Φ : Flow ℝ (CappedCylinder (U:Set P)),
      (∀ z, IsMIntegralCurve (fun t => Φ t z) k.field) →
      ∀ (x : CappedCylinder (U:Set P)) (s : ℝ),
        Φ s x ∈ (D.chart q hq).χ '' {y | morseNorm 5 y^2 < 3*ε} →
        let y := fun t => (D.chart q hq).χ.symm (Φ t x)
        HasDerivAt y (qCancellationModel k (y s)) s ∧
        HasDerivAt (fun t => ‖posPart (D.chart q hq).hk (y t)‖^2)
          (2*qPositiveRate k (y s)*‖posPart (D.chart q hq).hk (y s)‖^2) s ∧
        HasDerivAt (fun t => CancelModel.uq (D.chart q hq).hk k.middle.hkq (y t))
          (qAxialRate k (y s)) s

#check @nativeQChartFlowODETarget
#print nativeQChartFlowODETarget
end Poincare4D.NativeRelativeCriticalSwap.NativeQChartFlowODETargets
