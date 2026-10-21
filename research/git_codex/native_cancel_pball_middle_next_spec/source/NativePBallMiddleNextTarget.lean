import NativePFirstAxialEntry
import NativePAxialAnnulusExitTarget
import NativeMiddleCarrierCharacterization

/-! Specification ONLY: the missing actual outer-face/barrier connection,
reference CancelFlow2025--2105. Finite annulus exit does not itself supply
this entry or its whole stay segment. No exit/stay/entry premise is added. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativePBallMiddleNextTargets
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

/-- The first-entry and annulus-exit domains are literally the same set.
This acceptance identity adds no dynamical theorem. -/
theorem annulus_domain_defeq [T2Space P]
    {p q : CappedCylinder (U:Set P)}
    {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
    {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
    {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))} {ε : ℝ}
    (C : CanonicalBufferCone D F hp hq ε) (K : NativeFullCancelConsts C.data C.σ ε) (ρs : ℝ) :
    NativePFirstAxialEntryTargets.pAxialAnnulus C K ρs=
      NativePAxialAnnulusExitTargets.pAxialAnnulus C K ρs := rfl

/-- Same actual raw D/F/C/K/G/Phi and the already-chosen rhoS/cut control.
The actual middle carrier and lo2 entry, and the WHOLE preceding annulus
segment, are conclusions. No successful annulus exit is a raw premise. -/
def nativePAxialAnnulusReachMiddleTarget [_instT2 : T2Space P] : Prop :=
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
        Φ t x∈k.middle.carrier∩g ⁻¹' Icc k.middle.lo₂ k.middle.hi₁ ∧
        g (Φ t x)=k.middle.lo₂ ∧
        ∀ s∈Icc 0 t, Φ s x∈NativePFirstAxialEntryTargets.pAxialAnnulus C K ρs

#check @nativePAxialAnnulusReachMiddleTarget
#print nativePAxialAnnulusReachMiddleTarget
#check @annulus_domain_defeq
#check @PFirstAxialEntry.nativePFirstAxialEntryTarget_holds
#check @PAxialAnnulusGeometry.inner_sphere_dot_positive
#check @PNormalizedDefect.nativePNormalizedDefectTarget_holds
#check @NativeMiddleCarrierCharacterization.mem_carrier_iff_of_mem_orientedTube
#check @PFirstAxialEntry.morseNormSq_rate
#check @PFirstAxialEntry.exists_first_time
#check @NativeCancelFlowLaws.exists_canonical_field_flow
end Poincare4D.NativeRelativeCriticalSwap.NativePBallMiddleNextTargets
