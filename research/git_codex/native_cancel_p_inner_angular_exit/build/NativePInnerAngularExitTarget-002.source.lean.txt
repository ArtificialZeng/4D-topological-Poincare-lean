import NativePAxisPositiveVelocity
import NativePRadialSignTarget

/-! Exact actual same-S inner-angular finite-exit target. The final raw
target has no radial-sign certificate premise; its conditional core is
kept separately explicit until the actual sign producer is supplied. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativePInnerAngularExitTargets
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

section Regions
variable [T2Space P] {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
  {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))} {ε : ℝ}

def pInnerAngularCoordinates (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε) (ρs : ℝ) : Set (Fin 5→ℝ) :=
  {y | morseNorm 5 y≤ρs ∨
    (ρs≤morseNorm 5 y ∧ morseNorm 5 y≤C.data.ρB ∧
      K.τ^2/4≤CancelModel.axialDefect C.e₁ y)}

/-- Literal reference CancelFlow1423--1425 on the original p chart. -/
def pInnerAngularRegion (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε) (ρs : ℝ) : Set (CappedCylinder (U:Set P)) :=
  (D.chart p hp).χ '' pInnerAngularCoordinates C K ρs
end Regions

/-- Same original W/D/F/C/K and already-produced Good. Phi is any genuine
Flow of THIS actual field. All compactness and derivative facts, the radius,
and finite exit are outputs; no H/sign/exit/Boundaryless input is added. -/
def nativePInnerAngularExitTarget [_instT2 : T2Space P] : Prop :=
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
      ∀ x∈pInnerAngularRegion C K ρs,
        ∃ t : ℝ, 0≤t ∧ Φ t x∉pInnerAngularRegion C K ρs

#check @nativePInnerAngularExitTarget
#print nativePInnerAngularExitTarget
end Poincare4D.NativeRelativeCriticalSwap.NativePInnerAngularExitTargets
