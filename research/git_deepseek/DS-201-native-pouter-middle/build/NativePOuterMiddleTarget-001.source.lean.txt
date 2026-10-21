import NativePAxialAnnulusGeometry
import NativeMiddleCarrierCharacterization

/-! DS201: actual outer-p-sphere to the SAME middle lower face.
Specification only. All height/carrier conclusions are outputs; no Good,
Phi, chosen rhoS, successful tube or entry certificate is an input. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativePOuterMiddleTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Literal pointwise raw target. The temporal barrier/first-contact
consumer is a different author task and is not assumed or repeated here. -/
def nativePOuterMiddleTarget [_instT2 : T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε),
    let k := GoodCancelConsts.parameters C K hg hε hchart hlt
    ∀ y : Fin 5→ℝ, morseNorm 5 y=C.data.ρB →
      CancelModel.axialDefect C.e₁ y≤K.τ^2/4 →
      g ((D.chart p hp).χ y)=k.middle.lo₂ ∧
      (D.chart p hp).χ y∈k.middle.carrier∩g ⁻¹' Icc k.middle.lo₂ k.middle.hi₁

#check @nativePOuterMiddleTarget
#print nativePOuterMiddleTarget
#check @PAxialAnnulusGeometry.annulus_geometry
#check @LevelTransition.index_zero_level
#check @NativeMiddleCarrierCharacterization.mem_carrier_iff_of_mem_orientedTube
#check @CancellationBufferTargets.nativeCancellationBuffers
end Poincare4D.NativeRelativeCriticalSwap.NativePOuterMiddleTargets
