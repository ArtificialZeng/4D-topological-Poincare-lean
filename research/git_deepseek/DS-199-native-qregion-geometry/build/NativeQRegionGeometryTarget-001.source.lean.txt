import NativeGoodCancelConstsTarget

/-! DS199 specification only. Literal native qRegion geometry corresponding
to stable435 CancelFlowQ 870–949; no truth proof or replacement certificate. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQRegionGeometryTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeCancelOutsideTargets
open NativeFullCancelConstsTargets NativeLevelTransitionTargets NativeCancelHdBTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance


open GoodCancelConsts
section SameData
variable [T2Space P] {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
  {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))} {ε : ℝ}

/-- Literal reference qCoordinateRegion on SAME C/K/k. Its transverse width
is the final Good νMax, not the middle reference level C.data.ν. -/
def qCoordinateRegion (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) : Set (Fin 5→ℝ) :=
  let k := GoodCancelConsts.parameters C K hg hε hchart hlt
  {y | -(2*K.δ)≤C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y ∧
    CancelModel.uq (D.chart q hq).hk C.data.hkq y^2≤k.uB^2+‖posPart (D.chart q hq).hk y‖^2 ∧
    ‖posPart (D.chart q hq).hk y‖≤GoodCancelConsts.νMax C K hg hε hchart hlt}

/-- Actual original-W qRegion, not a substitute coordinate manifold. -/
def qRegion (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) : Set (CappedCylinder (U:Set P)) :=
  (D.chart q hq).χ '' qCoordinateRegion C K hg hε hchart hlt

/-- Required actual geometric outputs. These are conclusions of the OPEN
producer; no compactness, height-band or q-ball certificate is input. -/
structure NativeQRegionGeometry (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) : Prop where
  νMax_sq : (GoodCancelConsts.νMax C K hg hε hchart hlt)^2 =
    (GoodCancelConsts.νm C K)^2+
      K.τ^2*(GoodCancelConsts.parameters C K hg hε hchart hlt).uB^2+2*K.δ^2
  uB_sq_add_two_νMax_sq_lt :
    (GoodCancelConsts.parameters C K hg hε hchart hlt).uB^2+
      2*(GoodCancelConsts.νMax C K hg hε hchart hlt)^2<3*ε
  norm_sq_lt : ∀ y∈qCoordinateRegion C K hg hε hchart hlt, morseNorm 5 y^2<3*ε
  isCompact_coordinateRegion : IsCompact (qCoordinateRegion C K hg hε hchart hlt)
  isCompact_region : IsCompact (qRegion C K hg hε hchart hlt)
  axis_hi₁ : ∀ y∈qCoordinateRegion C K hg hε hchart hlt,
    posPart (D.chart q hq).hk y=0 →
      (GoodCancelConsts.parameters C K hg hε hchart hlt).middle.hi₁≤g ((D.chart q hq).χ y)
end SameData

/-- OPEN original-W geometry producer. SAME canonical C/K and the actual
already produced full NativeGood G are fixed. G.hδq must be consumed to
produce the strict width bound; no desired geometric conclusion is input. -/
def nativeQRegionGeometryTarget [T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (_G : GoodCancelConsts.NativeGood C K hg hε hchart hlt),
    NativeQRegionGeometry C K hg hε hchart hlt

#check @qCoordinateRegion
#check @qRegion
#check @NativeQRegionGeometry
#check @NativeQRegionGeometry.νMax_sq
#check @NativeQRegionGeometry.uB_sq_add_two_νMax_sq_lt
#check @NativeQRegionGeometry.norm_sq_lt
#check @NativeQRegionGeometry.isCompact_coordinateRegion
#check @NativeQRegionGeometry.isCompact_region
#check @NativeQRegionGeometry.axis_hi₁
#check @nativeQRegionGeometryTarget
#print nativeQRegionGeometryTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeQRegionGeometryTargets
