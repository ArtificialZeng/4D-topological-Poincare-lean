import NativeQPositiveFaceFinal
import NativePFirstAxialEntryTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottomTargets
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


open GoodCancelConsts NativeQRegionGeometryTargets NativeQPositiveFaceTargets
section SameData
variable [T2Space P] {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
  {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))} {ε : ℝ}
/-- Literal CancelFlowQ 879–881. -/
def qNegativeCoordinateRegion (C : CanonicalBufferCone D F hp hq ε) (K : NativeFullCancelConsts C.data C.σ ε)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) : Set (Fin 5→ℝ) :=
  {y | -(2*K.δ)≤C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y ∧
    C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y≤0 ∧
    ‖posPart (D.chart q hq).hk y‖≤GoodCancelConsts.νMax C K hg hε hchart hlt}

def qNegativeRegion (C : CanonicalBufferCone D F hp hq ε) (K : NativeFullCancelConsts C.data C.σ ε)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) : Set (CappedCylinder (U:Set P)) :=
  (D.chart q hq).χ '' qNegativeCoordinateRegion C K hg hε hchart hlt

/-- Literal CancelFlowQ2 49–50. -/
def qNonpositiveChartRegion (C : CanonicalBufferCone D F hp hq ε) : Set (CappedCylinder (U:Set P)) :=
  (D.chart q hq).χ '' {y | morseNorm 5 y^2≤3*ε ∧ C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y≤0}

/-- Literal CancelFlowQ2 67–70. -/
def qAxisCoordinates (C : CanonicalBufferCone D F hp hq ε) (K : NativeFullCancelConsts C.data C.σ ε)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) : Set (Fin 5→ℝ) :=
  {y | posPart (D.chart q hq).hk y=0 ∧ 0≤C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y ∧
    CancelModel.uq (D.chart q hq).hk C.data.hkq y^2≤(GoodCancelConsts.parameters C K hg hε hchart hlt).uB^2}

def qAxis (C : CanonicalBufferCone D F hp hq ε) (K : NativeFullCancelConsts C.data C.σ ε)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) : Set (CappedCylinder (U:Set P)) :=
  (D.chart q hq).χ '' qAxisCoordinates C K hg hε hchart hlt

/-- Exact original-q remainder consumers; all dynamical premises below are
local hypotheses of the stated implications, not success certificates supplied
to the raw producer. No extra global exit/barrier/bottom hypothesis exists. -/
structure QSideBottomConclusions (C : CanonicalBufferCone D F hp hq ε) (K : NativeFullCancelConsts C.data C.σ ε)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))) : Prop where
  face_bottom : ∀ y∈qCoordinateRegion C K hg hε hchart hlt,
    C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y=-(2*K.δ) →
    ∃ T : ℝ, 0≤T ∧ g (Φ T ((D.chart q hq).χ y))≤a
  negative_until : ∀ x∈qNegativeRegion C K hg hε hchart hlt, ∀ t : ℝ,
    (∀ s∈Icc 0 t, Φ s x∉NativeQRegionFaceTargets.qLowerExitRegion C K) →
    ∀ s∈Icc 0 t, Φ s x∈qNegativeRegion C K hg hε hchart hlt
  negative_exit : ∀ x∈qNegativeRegion C K hg hε hchart hlt,
    ∃ t : ℝ, 0≤t ∧ Φ t x∉qNegativeRegion C K hg hε hchart hlt
  negative_face : ∀ x∈qNegativeRegion C K hg hε hchart hlt,
    ∃ t : ℝ, 0≤t ∧ Φ t x∈qNegativeRegion C K hg hε hchart hlt ∧
      C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm (Φ t x))=-(2*K.δ)
  negative_bottom : ∀ x∈qNegativeRegion C K hg hε hchart hlt,
    ∃ T : ℝ, 0≤T ∧ g (Φ T x)≤a
  region_face_bottom : ∀ x∈qRegion C K hg hε hchart hlt,
    C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm x)=-(2*K.δ) →
    ∃ T : ℝ, 0≤T ∧ g (Φ T x)≤a
  q_negative : q∈qNegativeRegion C K hg hε hchart hlt
  axis_until : ∀ x∈qAxis C K hg hε hchart hlt, ∀ t : ℝ,
    (∀ s∈Icc 0 t, Φ s x∉qNonpositiveChartRegion C) →
    ∀ s∈Icc 0 t, Φ s x∈qAxis C K hg hε hchart hlt
  axis_reach_q : ∀ x∈qAxis C K hg hε hchart hlt,
    ∃ t : ℝ, 0≤t ∧ Φ t x=q
  axis_bottom : ∀ x∈qAxis C K hg hε hchart hlt,
    ∃ T : ℝ, 0≤T ∧ g (Φ T x)≤a
  positive_axis : ∀ x∈qPositiveRegion C K hg hε hchart hlt,
    posPart (D.chart q hq).hk ((D.chart q hq).χ.symm x)=0 → x∈qAxis C K hg hε hchart hlt
  positive_negative : ∀ x∈qPositiveRegion C K hg hε hchart hlt,
    C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm x)=0 →
      x∈qNegativeRegion C K hg hε hchart hlt
end SameData

def nativeQSideBottomTarget [T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (_G : NativeGood C K hg hε hchart hlt)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))),
    let k := GoodCancelConsts.parameters C K hg hε hchart hlt
    (∀ z, IsMIntegralCurve (fun t=>Φ t z) k.field) →
    QSideBottomConclusions C K hg hε hchart hlt Φ

def nativeSupportCasesTarget [T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (_G : NativeGood C K hg hε hchart hlt)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))),
    let k := GoodCancelConsts.parameters C K hg hε hchart hlt
    (∀ z, IsMIntegralCurve (fun t=>Φ t z) k.field) →
    ∀ x∈k.carrier, x∈NativePFirstAxialEntryTargets.pClosedBall C ∨
      x∈k.middle.carrier∩g ⁻¹' Icc k.middle.lo₂ k.middle.hi₁ ∨
      x∈qRegion C K hg hε hchart hlt

#print nativeQSideBottomTarget
#print nativeSupportCasesTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottomTargets
