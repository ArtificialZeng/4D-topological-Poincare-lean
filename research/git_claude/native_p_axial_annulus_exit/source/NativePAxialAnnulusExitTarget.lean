import NativePAxialAnnulusGeometry
import NativePNormalizedDefect
import NativePInnerAngularExitFinal

/-! Exact next consumer, reference CancelFlow1960--1987.
Specification ONLY. The actual selected rhoS is never replaced; its cutoff
bound is the existing same-witness output of p-inner-angular exit. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativePAxialAnnulusExitTargets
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

section ActualRegion
variable [T2Space P] {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
  {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))} {ε : ℝ}

def pAxialAnnulusCoordinates (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε) (ρs : ℝ) : Set (Fin 5→ℝ) :=
  {y | ρs≤morseNorm 5 y ∧ morseNorm 5 y≤C.data.ρB ∧
    CancelModel.axialDefect C.e₁ y≤K.τ^2/4}

/-- The literal image of the actual closed small-defect coordinate annulus. -/
def pAxialAnnulus (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε) (ρs : ℝ) : Set (CappedCylinder (U:Set P)) :=
  (D.chart p hp).χ '' pAxialAnnulusCoordinates C K ρs
end ActualRegion

/-- All compactness, actual chart/flow derivatives, zero-rate-to-positive-axis
and finite exit must be proved. No such success certificate is an input.
The radius/cutoff is a fixed legitimate witness from the existing producer. -/
def nativePAxialAnnulusExitTarget [_instT2 : T2Space P] : Prop :=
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
    ∀ x∈pAxialAnnulus C K ρs,
      ∃ t : ℝ, 0≤t ∧ Φ t x∉pAxialAnnulus C K ρs

#check @nativePAxialAnnulusExitTarget
#print nativePAxialAnnulusExitTarget
#check @PAxialAnnulusGeometry.nativePAxialAnnulusGeometryTarget_holds
#check @PNormalizedDefect.nativePNormalizedDefectTarget_holds
#check @PAxisPositiveVelocity.axial_velocity_positive_of_axis
#check @PInnerAngularExit.nativePInnerAngularExitWithControlsTarget_holds
#check @PInnerAngularExit.rhoB_sq_lt_three
#check @PChartFlowRates.coordinate_rate
#check @FlowCompactLyapunov.exists_exit_of_lyapunov_pair
end Poincare4D.NativeRelativeCriticalSwap.NativePAxialAnnulusExitTargets
