import NativeQChartFlowODETarget

/-! Exact original-W signed axis target corresponding to reference CancelFlowQ 994–1061. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQAxisSignedVelocityTargets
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

open NativeQChartFlowODETargets CancelBufferCone

/-- SAME canonical q axial rate is strictly negative in the chosen signed
coordinate on the zero-positive-coordinate axis above the actual lo₂ level.
No Good, Boundaryless, nonzero or desired sign premise is an input. -/
def nativeQAxisSignedVelocityTarget [T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalFullCancelConsts D F hp hq ε),
    let k := canonicalFieldParameters D F hp hq hg hε hchart hlt C
    ∀ y : Fin 5→ℝ, morseNorm 5 y^2<3*ε →
      posPart (D.chart q hq).hk y=0 →
      k.middle.lo₂≤g ((D.chart q hq).χ y) →
      k.middle.σ*NativeQChartFlowODETargets.qAxialRate k y<0

#check @nativeQAxisSignedVelocityTarget
#print nativeQAxisSignedVelocityTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeQAxisSignedVelocityTargets
