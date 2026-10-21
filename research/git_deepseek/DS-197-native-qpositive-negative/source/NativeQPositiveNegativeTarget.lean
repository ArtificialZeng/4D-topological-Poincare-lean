import NativeQPositiveCoefficient

/-! SPECIFICATION ONLY: strict strengthening of the unchanged native DS189
raw target on the SAME original W/C/field parameters. No strict-sign proof,
axiom or placeholder is supplied. The scalar/core proof belongs to DS197.
Primary proof-port reference: CancelFlowQ.lean:406–463; the reference's
Boundaryless API is not imported or instantiated on native fiveModel. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveNegativeTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets CanonicalCancelConsts NativeCancelOutsideTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

open NativeQPositiveCoefficientTargets

/-- OPEN strict-sign target. The only change from the existing DS189 raw
consumer is `coefficient ≠ 0` strengthened to `coefficient < 0`. All original
raw hypotheses, the actual oriented tube, axes and coefficient are retained. -/
def nativeQPositiveNegativeTarget [_instT2 : T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q)
    (C : CanonicalFullCancelConsts D F hp hq ε),
    let k := canonicalFieldParameters D F hp hq hg hε hchart hlt C
    ∀ y : Fin 5→ℝ, morseNorm 5 y^2<3*ε →
    (D.chart q hq).χ y∈k.middle.orientedTube →
    qPositiveCoefficient k.middle y<0


#check @nativeQPositiveNegativeTarget
#print nativeQPositiveNegativeTarget
#check @NativeQPositiveCoefficientTargets.coefficient_core_ne_zero
#check @NativeQPositiveCoefficientTargets.qPositiveCoefficient_ne_zero_of_actual
#check @NativeQPositiveCoefficientTargets.nativeQPositiveCoefficientTarget_proof
end Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveNegativeTargets
