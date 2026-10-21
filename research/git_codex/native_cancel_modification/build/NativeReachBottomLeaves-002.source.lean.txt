import NativeCancelModificationTarget
import NativePBallMiddleTarget
import NativeQPositiveFaceTarget
import NativeQRegionFaceTarget

/-! Frozen statement-only native obligations for reference CancelFlowExit.
These are Props, not claims of truth. All use the original W/C/K/G and the
GIVEN same-field flow. No successful trajectory certificate is a raw input. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeReachBottomLeaves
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
  (C : CanonicalBufferCone D F hp hq ε)
  (K : NativeFullCancelConsts C.data C.σ ε)
  (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hε : 0<ε)
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
  (hlt : g p+2*ε<g q)

/-- Reference closed annulus, same original p chart. -/
def pClosedAnnulus (ρs : ℝ) : Set (CappedCylinder (U:Set P)) :=
  (D.chart p hp).χ '' {y | ρs≤morseNorm 5 y ∧ morseNorm 5 y≤C.data.ρB}
/-- Literal q negative coordinate region (CancelFlowQ:879); not a new model. -/
def qNegativeRegion : Set (CappedCylinder (U:Set P)) :=
  (D.chart q hq).χ '' {y | -(2*K.δ)≤C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y ∧
    C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y≤ 0 ∧
    ‖posPart (D.chart q hq).hk y‖≤GoodCancelConsts.νMax C K hg hε hchart hlt}
def qNonpositiveChartRegion : Set (CappedCylinder (U:Set P)) :=
  (D.chart q hq).χ '' {y | morseNorm 5 y^2≤ 3*ε ∧
    C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y≤ 0}
def middle : Set (CappedCylinder (U:Set P)) :=
  let k := GoodCancelConsts.parameters C K hg hε hchart hlt
  k.middle.carrier ∩ g ⁻¹' Icc k.middle.lo₂ k.middle.hi₁
def crossing (ρs : ℝ) : Set (CappedCylinder (U:Set P)) :=
  pClosedAnnulus C ρs ∪ middle C K hg hε hchart hlt ∪
    NativeQPositiveFaceTargets.qPositiveRegion C K hg hε hchart hlt
def crossingExit (ρs : ℝ) : Set (CappedCylinder (U:Set P)) :=
  (D.chart p hp).χ '' {y | morseNorm 5 y=ρs} ∪
    (NativeQPositiveFaceTargets.qPositiveRegion C K hg hε hchart hlt ∩ qNonpositiveChartRegion C)
/-- Pure numerical controls from the existing internal radius producer.
No exit/entry/stay assertion is contained in this predicate. -/
def radiusControls (ρs : ℝ) : Prop :=
  C.data.ρA≤ρs ∧ ρs<C.data.ρB ∧
    (∀ y : Fin 5→ℝ, morseNorm 5 y≤ρs → 9/10≤CancelModel.ψp C.data.ρA C.data.ρB y) ∧
    (∀ y∈NativePInnerAngularExitTargets.pInnerAngularCoordinates C K ρs,
      PAngularControlTargets.pReversalWeight (GoodCancelConsts.parameters C K hg hε hchart hlt) y≤ 1/10)
end Regions


/-- CancelFlow: exists_hit_perturbationSupportRegion_or_bottom. OPEN statement, not a proved geometric leaf. -/
def nativeHitCarrierOrBottom [T2Space P] : Prop :=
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
    ∀ x, g x∈Icc a b → ∃ t : ℝ, 0≤ t ∧
      (Φ t x∈k.carrier ∨ g (Φ t x)≤a) ∧
      ∀ s∈Ico 0 t, Φ s x∉k.carrier ∧ a<g (Φ s x)

/-- CancelFlowQ2: mem_perturbationSupportRegion_cases. OPEN statement, not a proved geometric leaf. -/
def nativeCarrierCover [T2Space P] : Prop :=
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
    k.carrier⊆NativePFirstAxialEntryTargets.pClosedBall C∪middle C K hg hε hchart hlt∪NativeQRegionGeometryTargets.qRegion C K hg hε hchart hlt

/-- CancelFlowQ2: exists_f_le_a'_of_mem_qNegativeRegion. OPEN statement, not a proved geometric leaf. -/
def nativeQNegativeBottom [T2Space P] : Prop :=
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
    ∀ x∈qNegativeRegion C K hg hε hchart hlt, ∃ T : ℝ, 0≤ T ∧ g (Φ T x)≤a

/-- CancelFlowQ2: exists_f_le_a'_of_mem_qRegion_face. OPEN statement, not a proved geometric leaf. -/
def nativeSignedQFaceBottom [T2Space P] : Prop :=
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
    ∀ x∈NativeQRegionGeometryTargets.qRegion C K hg hε hchart hlt, C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm x)=-(2*K.δ) →
      ∃ T : ℝ, 0≤ T ∧ g (Φ T x)≤a

/-- CancelFlowExit:971-983. OPEN statement, not a proved geometric leaf. -/
def nativeCrossingLocal [T2Space P] : Prop :=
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
    ∀ ρs : ℝ, radiusControls C K hg hε hchart hlt ρs →
    ∀ z∈crossing C K hg hε hchart hlt ρs, z∉crossingExit C K hg hε hchart hlt ρs →
      ∃ e : ℝ, 0<e ∧ ∀ u∈Icc 0 e, Φ u z∈crossing C K hg hε hchart hlt ρs

/-- CancelFlowExit:733. OPEN statement, not a proved geometric leaf. -/
def nativeCrossingFiniteExit [T2Space P] : Prop :=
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
    ∀ ρs : ℝ, radiusControls C K hg hε hchart hlt ρs →
    ∀ x∈crossing C K hg hε hchart hlt ρs, ∃ t : ℝ, 0≤ t ∧ Φ t x∉crossing C K hg hε hchart hlt ρs

/-- CancelFlowExit:985-1001. OPEN statement, not a proved geometric leaf. -/
def nativeCrossingFirstExit [T2Space P] : Prop :=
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
    ∀ ρs : ℝ, radiusControls C K hg hε hchart hlt ρs →
    ∀ x∈crossing C K hg hε hchart hlt ρs, ∃ t : ℝ, 0≤ t ∧ Φ t x∈crossingExit C K hg hε hchart hlt ρs ∧
      ∀ s∈Icc 0 t, Φ s x∈crossing C K hg hε hchart hlt ρs

/-- CancelFlowExit:1009-1058. OPEN statement, not a proved geometric leaf. -/
def nativeAxialMiddleBottom [T2Space P] : Prop :=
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
    ∀ ρs : ℝ, radiusControls C K hg hε hchart hlt ρs →
    ∀ x∈NativePFirstAxialEntryTargets.pAxialAnnulus C K ρs, x∈middle C K hg hε hchart hlt → g x=k.middle.lo₂ →
      ∃ T : ℝ, 0≤ T ∧ g (Φ T x)≤a

/-- CancelFlowExit:1060-1064. OPEN statement, not a proved geometric leaf. -/
def nativePClosedBallBottom [T2Space P] : Prop :=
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
    ∀ x∈NativePFirstAxialEntryTargets.pClosedBall C, ∃ T : ℝ, 0≤ T ∧ g (Φ T x)≤a

/-- CancelFlowExit:1066-1078. OPEN statement, not a proved geometric leaf. -/
def nativeCrossingBottom [T2Space P] : Prop :=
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
    ∀ ρs : ℝ, radiusControls C K hg hε hchart hlt ρs →
    ∀ x∈crossing C K hg hε hchart hlt ρs, ∃ T : ℝ, 0≤ T ∧ g (Φ T x)≤a

/-- CancelFlowExit:1124-1172. OPEN statement, not a proved geometric leaf. -/
def nativeHiFaceLargeProductReturn [T2Space P] : Prop :=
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
    ∀ x∈NativeQRegionGeometryTargets.qRegion C K hg hε hchart hlt, g x=k.middle.hi₁ →
      NativeQPositiveFaceTargets.qNormProductBound C K<
        NativeQPositiveFaceTargets.qNormProductSq C ((D.chart q hq).χ.symm x) →
      ∃ t : ℝ, 0≤ t ∧ (g (Φ t x)≤a ∨ Φ t x∈NativePFirstAxialEntryTargets.pClosedBall C∪middle C K hg hε hchart hlt)

/-- CancelFlowExit:1087-1172. OPEN statement, not a proved geometric leaf. -/
def nativeQRegionBottom [T2Space P] : Prop :=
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
    ∀ x∈NativeQRegionGeometryTargets.qRegion C K hg hε hchart hlt, ∃ T : ℝ, 0≤ T ∧ g (Φ T x)≤a

/-- CancelFlowExit:1174-1180. OPEN statement, not a proved geometric leaf. -/
def nativeCarrierBottom [T2Space P] : Prop :=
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
    ∀ x∈k.carrier, ∃ T : ℝ, 0≤ T ∧ g (Φ T x)≤a

/-- CancelFlowExit:1003-1007. OPEN statement, not a proved geometric leaf. -/
def nativeQPositiveNonpositiveBottom [T2Space P] : Prop :=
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
    ∀ x∈NativeQPositiveFaceTargets.qPositiveRegion C K hg hε hchart hlt, x∈qNonpositiveChartRegion C →
      ∃ T : ℝ, 0≤ T ∧ g (Φ T x)≤a

/-- CancelFlow:2127-2160, retained same-radius axial endpoint. OPEN statement, not a proved geometric leaf. -/
def nativePClosedBallAxialMiddle [T2Space P] : Prop :=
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
    ∃ ρs : ℝ, radiusControls C K hg hε hchart hlt ρs ∧
      ∀ x∈NativePFirstAxialEntryTargets.pClosedBall C, ∃ t : ℝ, 0≤ t ∧ Φ t x∈NativePFirstAxialEntryTargets.pAxialAnnulus C K ρs ∧
        Φ t x∈middle C K hg hε hchart hlt ∧ g (Φ t x)=k.middle.lo₂

/-- CancelFlowExit:1105-1114. OPEN statement, not a proved geometric leaf. -/
def nativeHiFaceSmallProductMiddle [T2Space P] : Prop :=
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
    ∀ x∈NativeQRegionGeometryTargets.qRegion C K hg hε hchart hlt, g x=k.middle.hi₁ →
      NativeQPositiveFaceTargets.qNormProductSq C ((D.chart q hq).χ.symm x)≤
        NativeQPositiveFaceTargets.qNormProductBound C K → x∈middle C K hg hε hchart hlt

end Poincare4D.NativeRelativeCriticalSwap.NativeReachBottomLeaves
