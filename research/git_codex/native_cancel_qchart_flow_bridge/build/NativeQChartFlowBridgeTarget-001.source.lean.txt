import NativeCancelFlowLaws

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.QChartFlowBridge
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Exactly the already proved pullback of the actual assembled field; no new field. -/
def actualQVelocity {p q : CappedCylinder (U:Set P)}
    {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
    {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
    {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))}
    (k : NativeCancelFieldAssembly.Parameters D F hp hq) (y : Fin 5→ℝ) : Fin 5→ℝ :=
  ModelField.modelField (D.chart q hq).k k.rq y+k.qModel y+
    (if (D.chart q hq).χ y∈k.middle.orientedTube then
      (2*(k.middle.β ((D.chart q hq).χ y)*k.middle.ψ ((D.chart q hq).χ y))) •
        (-ModelField.modelField (D.chart q hq).k k.rq y)+
      (2*(k.middle.lam*(k.middle.β' ((D.chart q hq).χ y)*k.middle.ψ' ((D.chart q hq).χ y)))) •
        k.qChartZ y
    else 0)

/-- Actual new-flow chart derivative. Integral curves of THIS k.field are the
sole dynamical input. The original q-ball membership keeps axes and origin. -/
def qChartFlowCoordinateTarget : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (k : NativeCancelFieldAssembly.Parameters D F hp hq)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))),
    (∀ z, IsMIntegralCurve (fun t=>Φ t z) k.field) →
    ∀ (x : CappedCylinder (U:Set P)) (s : ℝ),
      Φ s x∈(D.chart q hq).χ '' {y | morseNorm 5 y^2<3*k.ε} →
      HasDerivAt (fun t=>(D.chart q hq).χ.symm (Φ t x))
        (actualQVelocity k ((D.chart q hq).χ.symm (Φ s x))) s

#check @qChartFlowCoordinateTarget
end Poincare4D.NativeRelativeCriticalSwap.QChartFlowBridge
