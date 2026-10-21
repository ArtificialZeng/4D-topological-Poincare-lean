import NativeCancelCompleteFlow
import Mathlib.Dynamics.Flow

/-! A genuine global smooth flow for the literal same cancellation field on
its original capped manifold with boundary. Existing native complete-family
and joint smoothness producers are instantiated, rather than reproved. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelFlowLaws
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeFlow NativeBoundaryFlow RegularLevelSmoothTransport BoundaryCompatibleSeed
open CanonicalCancelConsts CancelBufferCone NativeCancelOutsideTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Actual existing native complete-family and joint smoothness packages
produce a fiveModel flow for the literal same S. The hypotheses concern only
smoothness, support and agreement with the given old field on physical ends. -/
theorem exists_five_flow_of_end_agreement {crit : Finset (CappedCylinder (U:Set P))}
    {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
    (S : (x:CappedCylinder (U:Set P))→TangentSpace fiveModel x)
    (hs : ContMDiff fiveModel fiveModel.tangent ∞
      (fun x => (⟨x,S x⟩ : TangentBundle fiveModel (CappedCylinder (U:Set P)))))
    (hc : IsCompact (tsupport S))
    (hend : ∀x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)), S x=D.V x) :
    ∃Φ : Flow ℝ (CappedCylinder (U:Set P)),
      (∀x, IsMIntegralCurve (fun t => Φ t x) S) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod fiveModel) fiveModel ∞
        (fun z:ℝ×CappedCylinder (U:Set P) => Φ z.1 z.2) ∧
      (∀x t, (Φ t x∈range (bottom (U:Set P)) ↔ x∈range (bottom (U:Set P))) ∧
        (Φ t x∈range (top (U:Set P)) ↔ x∈range (top (U:Set P)))) := by
  have htan : TangentToEnds U (toNativeField S) := by
    intro x hx
    change NormedSpace.fromTangentSpace _
      (mfderiv nativeModel 𝓘(ℝ,ℝ) (height U) x
        (mfderiv fiveModel nativeModel (modelChange U).symm x (S x)))=0
    rw [hend x hx]
    exact NativeCancelCompleteFlow.old_field_tangent F x hx
  have hnc := toNativeField_compact S hc
  have hfamily := exists_capped_complete_solution_family U (toNativeField S)
    (toNativeField_smooth S hs) htan hnc
  obtain ⟨Ψ,hzero,hcurve,hadd,hsm,hends,_⟩ :=
    exists_smooth_native_complete_family U (toNativeField S) hnc hfamily
  have hsm5 := jointFlow_smooth_five_of_native Ψ hsm
  let Φ : Flow ℝ (CappedCylinder (U:Set P)) :=
    { toFun := fun t x => Ψ x t
      cont' := hsm5.continuous
      map_add' := fun t s x => hadd x s t
      map_zero' := hzero }
  refine ⟨Φ,fun x => integralCurve_five_of_native S (Ψ x) (hcurve x),hsm5,?_⟩
  intro x t
  exact ⟨(hends x t).1,(hends x t).2.1⟩

/-- Literal same C and canonical field: a global jointly C∞ flow, with
both original physical ends invariant. No desired-flow certificate is input. -/
theorem exists_canonical_field_flow {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalFullCancelConsts D F hp hq ε) :
    let k := canonicalFieldParameters D F hp hq hg hε hchart hlt C
    ∃Φ : Flow ℝ (CappedCylinder (U:Set P)),
      (∀x, IsMIntegralCurve (fun t => Φ t x) k.field) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod fiveModel) fiveModel ∞
        (fun z:ℝ×CappedCylinder (U:Set P) => Φ z.1 z.2) ∧
      (∀x t, (Φ t x∈range (bottom (U:Set P)) ↔ x∈range (bottom (U:Set P))) ∧
        (Φ t x∈range (top (U:Set P)) ↔ x∈range (top (U:Set P)))) ∧
      (∀t, ∃e : CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P),
        (∀x, e x=Φ t x) ∧ (∀x, e.symm x=Φ (-t) x)) := by
  let k := canonicalFieldParameters D F hp hq hg hε hchart hlt C
  have buf := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
  have hη : 0<bufferEta D hp hq ε := buf.eta_pos
  have hac : a≤k.middle.c₁-k.middle.η/2 := by
    change a≤g p+C.cone.data.γ-bufferEta D hp hq ε/2
    rw [C.cone.gamma_eq]
    have H : a<g p+lowerEps D hp ε-bufferEta D hp hq ε := buf.strip_left
    linarith
  have hdb : k.middle.c₂+k.middle.η/2≤b := by
    change g q-C.cone.data.ν+bufferEta D hp hq ε/2≤b
    rw [C.cone.nu_eq]
    have H : g q-upperEps D hq ε+bufferEta D hp hq ε<b := buf.strip_right
    linarith
  have hslab := NativeCompactGradientSlab.isCompact_heightSlab D hg hac hdb
  obtain ⟨Φ,hcurve,hsm,hends⟩ := exists_five_flow_of_end_agreement F k.field k.contMDiff_field
    (k.isCompact_tsupport_field hslab) (fun x hx => k.field_eq_old_on_ends hx)
  exact ⟨Φ,hcurve,hsm,hends,fun t => ⟨Φ.toHomeomorph t,fun _ => rfl,fun _ => rfl⟩⟩
end Poincare4D.NativeRelativeCriticalSwap.NativeCancelFlowLaws
