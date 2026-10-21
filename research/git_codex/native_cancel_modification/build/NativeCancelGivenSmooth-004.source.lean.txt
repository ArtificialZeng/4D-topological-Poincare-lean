import NativeCancelModificationTarget
import NativeCancelSmoothTransfer

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelGivenSmooth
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


/-- Smoothness of the GIVEN original same-field flow by native uniqueness. -/
theorem nativeGivenFlowSmooth [T2Space P] :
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
    ∀ t : ℝ, ContMDiff fiveModel fiveModel ∞ (Φ t) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hcurve t
  let CC : CanonicalFullCancelConsts D F hp hq ε := ⟨C,K⟩
  obtain ⟨Ψ,hΨ,hsm,_,_⟩ := NativeCancelFlowLaws.exists_canonical_field_flow D F hp hq hg hε hchart hlt CC
  have hv : ContMDiff fiveModel fiveModel.tangent 1
      (fun x=>(⟨x,k.field x⟩ : TangentBundle fiveModel (CappedCylinder (U:Set P)))) :=
    k.contMDiff_field.of_le (by simp : (1:ℕ∞ω)≤∞)
  have hΨ' : ∀ x, IsMIntegralCurve (fun t=>Ψ t x) k.field := hΨ
  exact NativeCancelSmoothTransfer.contMDiff_time k.field hv Φ Ψ hcurve hΨ' hsm t
end Poincare4D.NativeRelativeCriticalSwap.NativeCancelGivenSmooth
