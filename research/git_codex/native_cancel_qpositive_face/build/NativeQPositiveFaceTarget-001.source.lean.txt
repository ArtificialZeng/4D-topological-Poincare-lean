import NativeQRegionFirstFace
import NativeMiddleCarrierCharacterization

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveFaceTargets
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


open GoodCancelConsts NativeQRegionGeometryTargets
section SameData
variable [T2Space P] {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
  {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))} {ε : ℝ}

/-- Literal CancelFlowQ 28. -/
def qNormProductSq (C : CanonicalBufferCone D F hp hq ε) (y : Fin 5→ℝ) : ℝ :=
  ‖negPart (D.chart q hq).hk y‖^2*‖posPart (D.chart q hq).hk y‖^2

/-- Literal CancelGood 53. -/
def qNormProductBound (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε) : ℝ := K.δ'^2*(2*C.data.ν+K.δ'^2)

/-- Literal CancelFlowQ 874–877, on the same q chart and final νMax. -/
def qPositiveCoordinateRegion (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) : Set (Fin 5→ℝ) :=
  let k := GoodCancelConsts.parameters C K hg hε hchart hlt
  {y | 0≤C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y ∧
    CancelModel.uq (D.chart q hq).hk C.data.hkq y^2≤k.uB^2+‖posPart (D.chart q hq).hk y‖^2 ∧
    ‖posPart (D.chart q hq).hk y‖≤GoodCancelConsts.νMax C K hg hε hchart hlt ∧
    qNormProductSq C y≤qNormProductBound C K}

/-- Literal CancelFlowQ 885; actual original capped W. -/
def qPositiveRegion (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) : Set (CappedCylinder (U:Set P)) :=
  (D.chart q hq).χ '' qPositiveCoordinateRegion C K hg hε hchart hlt
end SameData

/-- Raw reference CancelFlowQ2 213–247. SAME C/K/G and GIVEN same-field Φ.
The middle is exactly the p-side carrier ∩ closed [lo₂,hi₁] slab.
No face, stay, tube, sign, product monotonicity or entry certificate is an input. -/
def nativeQPositiveFaceTarget [T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (_G : GoodCancelConsts.NativeGood C K hg hε hchart hlt),
    let k := GoodCancelConsts.parameters C K hg hε hchart hlt
    ∀ Φ : Flow ℝ (CappedCylinder (U:Set P)),
      (∀ z, IsMIntegralCurve (fun t=>Φ t z) k.field) →
      ∀ x∈qPositiveRegion C K hg hε hchart hlt,
        ∃ t : ℝ, 0≤t ∧
          (∀ s∈Icc 0 t, Φ s x∈NativeQRegionGeometryTargets.qRegion C K hg hε hchart hlt) ∧
          (C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm (Φ t x))=-(2*K.δ) ∨
            (g (Φ t x)=k.middle.hi₁ ∧
              Φ t x∈k.middle.carrier∩g ⁻¹' Icc k.middle.lo₂ k.middle.hi₁ ∧
              Φ t x∈qPositiveRegion C K hg hε hchart hlt ∧
              qNormProductSq C ((D.chart q hq).χ.symm (Φ t x))≤
                qNormProductSq C ((D.chart q hq).χ.symm x)))

#check @nativeQPositiveFaceTarget
#print nativeQPositiveFaceTarget
end Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveFaceTargets
