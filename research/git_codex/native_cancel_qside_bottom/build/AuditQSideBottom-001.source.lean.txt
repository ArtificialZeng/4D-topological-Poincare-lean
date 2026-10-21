import NativeQSideBottomFinal
import Lean

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottomAudit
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


open GoodCancelConsts NativeQRegionGeometryTargets NativeQPositiveFaceTargets NativeQSideBottomTargets

theorem exact_raw_face_bottom [T2Space P] :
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
    ∀ y∈qCoordinateRegion C K hg hε hchart hlt,
    C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y=-(2*K.δ) →
    ∃ T : ℝ, 0≤T ∧ g (Φ T ((D.chart q hq).χ y))≤a := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve
  exact (NativeQSideBottomFinal.nativeQSideBottomTarget_holds D F hg hp hq hε hchart hlt C K G Φ hcurve).face_bottom

theorem exact_raw_negative_until [T2Space P] :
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
    ∀ x∈qNegativeRegion C K hg hε hchart hlt, ∀ t : ℝ,
    (∀ s∈Icc 0 t, Φ s x∉NativeQRegionFaceTargets.qLowerExitRegion C K) →
    ∀ s∈Icc 0 t, Φ s x∈qNegativeRegion C K hg hε hchart hlt := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve
  exact (NativeQSideBottomFinal.nativeQSideBottomTarget_holds D F hg hp hq hε hchart hlt C K G Φ hcurve).negative_until

theorem exact_raw_negative_exit [T2Space P] :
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
    ∀ x∈qNegativeRegion C K hg hε hchart hlt,
    ∃ t : ℝ, 0≤t ∧ Φ t x∉qNegativeRegion C K hg hε hchart hlt := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve
  exact (NativeQSideBottomFinal.nativeQSideBottomTarget_holds D F hg hp hq hε hchart hlt C K G Φ hcurve).negative_exit

theorem exact_raw_negative_face [T2Space P] :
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
    ∀ x∈qNegativeRegion C K hg hε hchart hlt,
    ∃ t : ℝ, 0≤t ∧ Φ t x∈qNegativeRegion C K hg hε hchart hlt ∧
      C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm (Φ t x))=-(2*K.δ) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve
  exact (NativeQSideBottomFinal.nativeQSideBottomTarget_holds D F hg hp hq hε hchart hlt C K G Φ hcurve).negative_face

theorem exact_raw_negative_bottom [T2Space P] :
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
    ∀ x∈qNegativeRegion C K hg hε hchart hlt,
    ∃ T : ℝ, 0≤T ∧ g (Φ T x)≤a := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve
  exact (NativeQSideBottomFinal.nativeQSideBottomTarget_holds D F hg hp hq hε hchart hlt C K G Φ hcurve).negative_bottom

theorem exact_raw_region_face_bottom [T2Space P] :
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
    ∀ x∈qRegion C K hg hε hchart hlt,
    C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm x)=-(2*K.δ) →
    ∃ T : ℝ, 0≤T ∧ g (Φ T x)≤a := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve
  exact (NativeQSideBottomFinal.nativeQSideBottomTarget_holds D F hg hp hq hε hchart hlt C K G Φ hcurve).region_face_bottom

theorem exact_raw_q_negative [T2Space P] :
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
    q∈qNegativeRegion C K hg hε hchart hlt := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve
  exact (NativeQSideBottomFinal.nativeQSideBottomTarget_holds D F hg hp hq hε hchart hlt C K G Φ hcurve).q_negative

theorem exact_raw_axis_until [T2Space P] :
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
    ∀ x∈qAxis C K hg hε hchart hlt, ∀ t : ℝ,
    (∀ s∈Icc 0 t, Φ s x∉qNonpositiveChartRegion C) →
    ∀ s∈Icc 0 t, Φ s x∈qAxis C K hg hε hchart hlt := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve
  exact (NativeQSideBottomFinal.nativeQSideBottomTarget_holds D F hg hp hq hε hchart hlt C K G Φ hcurve).axis_until

theorem exact_raw_axis_reach_q [T2Space P] :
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
    ∀ x∈qAxis C K hg hε hchart hlt,
    ∃ t : ℝ, 0≤t ∧ Φ t x=q := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve
  exact (NativeQSideBottomFinal.nativeQSideBottomTarget_holds D F hg hp hq hε hchart hlt C K G Φ hcurve).axis_reach_q

theorem exact_raw_axis_bottom [T2Space P] :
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
    ∀ x∈qAxis C K hg hε hchart hlt,
    ∃ T : ℝ, 0≤T ∧ g (Φ T x)≤a := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve
  exact (NativeQSideBottomFinal.nativeQSideBottomTarget_holds D F hg hp hq hε hchart hlt C K G Φ hcurve).axis_bottom

theorem exact_raw_positive_axis [T2Space P] :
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
    ∀ x∈qPositiveRegion C K hg hε hchart hlt,
    posPart (D.chart q hq).hk ((D.chart q hq).χ.symm x)=0 → x∈qAxis C K hg hε hchart hlt := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve
  exact (NativeQSideBottomFinal.nativeQSideBottomTarget_holds D F hg hp hq hε hchart hlt C K G Φ hcurve).positive_axis

theorem exact_raw_positive_negative [T2Space P] :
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
    ∀ x∈qPositiveRegion C K hg hε hchart hlt,
    C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm x)=0 →
      x∈qNegativeRegion C K hg hε hchart hlt := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve
  exact (NativeQSideBottomFinal.nativeQSideBottomTarget_holds D F hg hp hq hε hchart hlt C K G Φ hcurve).positive_negative

theorem exact_raw_support_cases [T2Space P]
    (Hhigh : NativeTubeHighQPositiveTargets.nativeTubeHighQPositiveTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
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
      x∈qRegion C K hg hε hchart hlt :=
  NativeQSideBottomCore.nativeSupportCasesTarget_of_tubeHigh Hhigh

end Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottomAudit

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`NativeQSideBottomTarget, `NativeQSideGeometry,
    `NativeQSideOutside, `NativeQSideFaceBottom, `NativeQSideDynamics, `NativeQSideBarriers,
    `NativeQSideConclusions, `NativeQSideSupport, `NativeQSideBottomCore, `NativeQSideBottomFinal]
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n,ci) in env.constants.toList do
    let modName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => `AuditQSideBottom
    let auditOwn := n.toString.startsWith "Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottomAudit." ||
      n.toString.startsWith "_private.AuditQSideBottom."
    if owned.contains modName || auditOwn then
      if ci.isAxiom then throwError "Owned axiom: {n}"
      if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unsafe/partial/implementedBy: {n}"
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
      liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
      counts := counts.insert modName (counts.getD modName 0+1)
      count := count+1
  for m in owned do
    let n := counts.getD m 0
    if n==0 then throwError "No audited declarations: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{n}"
  for (n,m) in #[
    (`Poincare4D.NativeRelativeCriticalSwap.NativeQRegionGeometryTargets.qRegion,`NativeQRegionGeometryTarget),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveFaceTargets.qPositiveRegion,`NativeQPositiveFaceTarget),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottomTargets.nativeQSideBottomTarget,`NativeQSideBottomTarget),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottomTargets.nativeSupportCasesTarget,`NativeQSideBottomTarget),
    (`Poincare4D.NativeRelativeCriticalSwap.NativeTubeHighQPositiveTargets.nativeTubeHighQPositiveTarget,`NativeTubeHighQPositiveTarget)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration: {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Original declaration replaced: {n}"
  if env.header.moduleNames.contains `NativeQChartFlowODE || env.header.moduleNames.contains `NativeQRegionGeometry then
    throwError "Forbidden failed historical supplier imported"
  for n in #[`Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottomAudit.exact_raw_face_bottom,`Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottomAudit.exact_raw_negative_until,`Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottomAudit.exact_raw_negative_exit,`Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottomAudit.exact_raw_negative_face,`Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottomAudit.exact_raw_negative_bottom,`Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottomAudit.exact_raw_region_face_bottom,`Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottomAudit.exact_raw_q_negative,`Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottomAudit.exact_raw_axis_until,`Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottomAudit.exact_raw_axis_reach_q,`Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottomAudit.exact_raw_axis_bottom,`Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottomAudit.exact_raw_positive_axis,`Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottomAudit.exact_raw_positive_negative,`Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottomAudit.exact_raw_support_cases] do
    unless (env.find? n).isSome do throwError "Missing exact raw consumer: {n}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "LEAD008_QSIDE_BOTTOM_ALL_OWNED_STD3_SAFETY_PASS"
  liftIO <| IO.println "LEAD008_QSIDE_BOTTOM_ALL12_EXACT_RAW_CONSUMERS_PASS"
  liftIO <| IO.println "LEAD008_SUPPORT_CASES_CONDITIONAL_DS203_EXACT_RAW_CONSUMER_PASS"
