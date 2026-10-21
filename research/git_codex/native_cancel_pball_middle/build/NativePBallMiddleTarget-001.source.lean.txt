import NativePBallMiddleNextTarget

/-! LEAD-001 frozen raw target. Native port of reference CancelFlow.lean:2127–2160
on the original capped W. The literal closed p-ball is the existing native
definition on the original p chart. The radius and its controls are internal;
actual middle membership, lo₂ height, and the whole closed stay segment are
conclusions for any supplied Flow of the same actual field. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativePBallMiddleTargets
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

/-- Whole original closed p-ball to the actual middle, without additional
radius, cutoff, finite-exit, successful-entry, or stay hypotheses. -/
def nativePClosedBallReachMiddleTarget [_instT2 : T2Space P] : Prop :=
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
    (Φ : Flow ℝ (CappedCylinder (U:Set P))),
    let k := GoodCancelConsts.parameters C K hg hε hchart hlt
    (∀ z, IsMIntegralCurve (fun t=>Φ t z) k.field) →
    ∀ x∈NativePFirstAxialEntryTargets.pClosedBall C,
      ∃ t : ℝ, 0≤t ∧
        Φ t x∈k.middle.carrier∩g ⁻¹' Icc k.middle.lo₂ k.middle.hi₁ ∧
        g (Φ t x)=k.middle.lo₂ ∧
        ∀ s∈Icc 0 t, Φ s x∈NativePFirstAxialEntryTargets.pClosedBall C

#check @nativePClosedBallReachMiddleTarget
#print nativePClosedBallReachMiddleTarget
end Poincare4D.NativeRelativeCriticalSwap.NativePBallMiddleTargets
