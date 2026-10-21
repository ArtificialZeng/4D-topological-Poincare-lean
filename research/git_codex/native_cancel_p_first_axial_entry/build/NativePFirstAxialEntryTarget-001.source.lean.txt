import NativePInnerAngularExitFinal
import NativePOuterSphereInward

/-! Exact same-S first axial-annulus entry with the full prior closed-ball
stay segment. Reference CancelFlow1834--1889. This module fixes the target;
it does not assume successful first hit, stay or inwardness certificates. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativePFirstAxialEntryTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
open NativePInnerAngularExitTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

section Regions
variable [T2Space P] {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
  {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))} {ε : ℝ}

def pClosedBall (C : CanonicalBufferCone D F hp hq ε) : Set (CappedCylinder (U:Set P)) :=
  (D.chart p hp).χ '' {y | morseNorm 5 y≤C.data.ρB}

def pAxialAnnulus (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε) (ρs : ℝ) : Set (CappedCylinder (U:Set P)) :=
  (D.chart p hp).χ '' {y | ρs≤morseNorm 5 y ∧ morseNorm 5 y≤C.data.ρB ∧
    CancelModel.axialDefect C.e₁ y≤K.τ^2/4}
end Regions

/-- Same original data and already produced C/K/G. Phi is arbitrary with
its true same-field integral curves. Radius and complete entry/stay segment
are outputs; the original cutoff and angular-weight controls are retained. -/
def nativePFirstAxialEntryTarget [_instT2 : T2Space P] : Prop :=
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
    ∃ ρs : ℝ, C.data.ρA≤ρs ∧ ρs<C.data.ρB ∧
      (∀ y : Fin 5→ℝ, morseNorm 5 y≤ρs →
        9/10≤CancelModel.ψp C.data.ρA C.data.ρB y) ∧
      (∀ y∈pInnerAngularCoordinates C K ρs,
        PAngularControlTargets.pReversalWeight k y≤1/10) ∧
      ∀ x∈pInnerAngularRegion C K ρs,
        ∃ t : ℝ, 0≤t ∧ Φ t x∈pAxialAnnulus C K ρs ∧
          ∀ s∈Icc 0 t, Φ s x∈pClosedBall C

#check @nativePFirstAxialEntryTarget
#print nativePFirstAxialEntryTarget
end Poincare4D.NativeRelativeCriticalSwap.NativePFirstAxialEntryTargets
