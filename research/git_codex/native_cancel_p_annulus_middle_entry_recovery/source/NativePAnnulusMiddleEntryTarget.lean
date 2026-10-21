import NativePBallMiddleNextTarget

/-! Same actual data/radius target. The final middle-entry target remains the
unchanged imported NativePBallMiddleNextTargets.nativePAxialAnnulusReachMiddleTarget.
The outer-face checkpoint records the time/barrier portion only. A conditional
proof of this checkpoint is not a proof of the raw final terminal. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PAnnulusMiddleEntryTargets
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

def nativePAnnulusOuterFaceTarget [_instT2 : T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (_G : NativeGood C K hg hε hchart hlt)
    (ρs : ℝ) (_hAs : C.data.ρA≤ρs) (_hsB : ρs<C.data.ρB)
    (_hcut : ∀ y : Fin 5→ℝ, morseNorm 5 y≤ρs →
      9/10≤CancelModel.ψp C.data.ρA C.data.ρB y)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))),
    let k := GoodCancelConsts.parameters C K hg hε hchart hlt
    (∀ z, IsMIntegralCurve (fun t=>Φ t z) k.field) →
    ∀ x∈NativePFirstAxialEntryTargets.pAxialAnnulus C K ρs,
      ∃ t : ℝ, 0≤t ∧
        Φ t x∈NativePFirstAxialEntryTargets.pAxialAnnulus C K ρs ∧
        morseNorm 5 ((D.chart p hp).χ.symm (Φ t x))=C.data.ρB ∧
        ∀ s∈Icc 0 t, Φ s x∈NativePFirstAxialEntryTargets.pAxialAnnulus C K ρs

#check @nativePAnnulusOuterFaceTarget
#print nativePAnnulusOuterFaceTarget
#check @NativePBallMiddleNextTargets.nativePAxialAnnulusReachMiddleTarget
end Poincare4D.NativeRelativeCriticalSwap.PAnnulusMiddleEntryTargets
