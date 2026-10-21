import NativeCancelHdB
import NativeCancelNormalizedCone

/-! OPEN exact successor of actual hdB and normalized cone control.
This packages the literal reference CancelConsts obligations on the SAME
actual raw AxisData. It does not construct canonical AxisData from goodPair.
The producer target has an explicit Hausdorff binder, retained by Lean.
-/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeFullCancelConstsTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets NativeLevelTransitionTargets NativeCancelHdBTargets
open CancelAxisTube
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}

private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Literal numeric, actual whole oriented p-ball hdB and normalized strict
hcone obligations. Neither successful geometric conclusion is an input to
the producer specified below. -/
structure NativeFullCancelConsts {crit : Finset (CappedCylinder (U:Set P))}
    {D : GradientLikeStrip fiveModel g a b crit} {F : RelativeGradientFlow D}
    {p q : CappedCylinder (U:Set P)} {hp : p∈crit} {hq : q∈crit}
    (B : AxisData D F hp hq) (σ ε : ℝ) where
  δ : ℝ
  δ' : ℝ
  τ : ℝ
  hδ : 0<δ
  hδ' : 0<δ'
  hτ : 0<τ
  hδδ' : 2*δ<δ'
  hδ'ε : δ'^2<ε
  hτ1 : τ^2≤1/4
  hδsq : 4*δ^2<ε
  hdB : ∀ y : Fin 5→ℝ, morseNorm 5 y^2<3*ε →
    (D.chart p hp).χ y∈B.orientedTube σ →
    0<‖nativeTransverseZeta F hq (g q-B.ν) ((D.chart p hp).χ y)‖ →
    ‖nativeTransverseZeta F hq (g q-B.ν) ((D.chart p hp).χ y)‖<δ' →
    axialDefectDifferential B.axis y (pChartZ F hp hq (g q-B.ν) B.ν y)<0
  hcone : ∀ y : Fin 5→ℝ, B.ρA≤morseNorm 5 y → morseNorm 5 y≤B.ρB →
    B.perpSq y<(τ^2+2*δ^2/B.ρA^2)*morseNorm 5 y^2 → 0<B.axial y →
    (D.chart p hp).χ y∈B.orientedTube σ ∧
      ‖nativeTransverseZeta F hq (g q-B.ν) ((D.chart p hp).χ y)‖<δ'

/-- The real full-constants producer. The explicit instance binder must stay:
section variables not present in a Prop's body are otherwise discarded.
Two elementary upper-level bounds are explicit because AxisData's heights
field only bounds the p-annulus, and does not state either bound for c₂. -/
def nativeFullCancelConstsTarget [_instT2 : T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D),
    ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g →
    ∀ (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
      (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
      (B : AxisData D F hp hq) (σ ε : ℝ),
    (σ=1 ∨ σ=-1) → 0<σ*B.qUq B.u₀ →
    0<ε → 2*B.γ<3*ε → 3*ε<D.rm p hp^2 →
    g p+(D.chart p hp).r₀^2/2<B.lo →
    (g ⁻¹' Ioo B.lo B.hi⊆F.regularFlowDomain (g q-B.ν)) →
    g q-B.ν∈Ioo a b → g q-B.ν<B.hi →
    Nonempty (NativeFullCancelConsts B σ ε)

#check @nativeFullCancelConstsTarget
#check @NativeFullCancelConsts
end Poincare4D.NativeRelativeCriticalSwap.NativeFullCancelConstsTargets
