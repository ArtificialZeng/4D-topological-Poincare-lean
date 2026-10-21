import NativeCancelBufferCone
import NativeFullCancelConsts

/-! Full cancellation constants on the original native good pair. The actual
axis, arm, sign, hdB and strict normalized hcone are all outputs. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CanonicalCancelConsts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets CancelAxisTube CancelBufferCone
open NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {p q : CappedCylinder (U:Set P)}
  (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
  (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))

/-- The canonical data and all literal reference CancelConsts obligations,
on the same original D/F, arm, axis, scales and orientation. -/
structure CanonicalFullCancelConsts (ε : ℝ) where
  cone : CanonicalBufferCone D F hp hq ε
  consts : NativeFullCancelConsts cone.data cone.σ ε

/-- Original quantitative good-pair inputs produce the canonical data and
full constants internally. No AxisData, flow entry, orientation, hdB or
successful cone is assumed. -/
theorem exists_canonical_full_cancel_consts
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ}
    (hε : 0<ε) (hgood : F.nativeGoodPairAt ε p q hp hq)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) : Nonempty (CanonicalFullCancelConsts D F hp hq ε) := by
  obtain ⟨C⟩ := exists_canonical_buffer_cone D F hp hq hg hε hgood hchart hlt
  have buf := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
  dsimp only at buf
  have hγ : lowerEps D hp ε<ε := buf.eps_left.2.1
  have hη : 0<bufferEta D hp hq ε := buf.eta_pos
  have hc : g p+lowerEps D hp ε<g q-upperEps D hq ε := buf.c_lt
  have hsl : a<g p+lowerEps D hp ε-bufferEta D hp hq ε := buf.strip_left
  have hsr : g q-upperEps D hq ε+bufferEta D hp hq ε<b := buf.strip_right
  have h2γ : 2*C.data.γ<3*ε := by rw [C.gamma_eq];linarith
  have h3ε : 3*ε<D.rm p hp^2 := by linarith [(hchart p hp).2]
  have hlo : g p+(D.chart p hp).r₀^2/2<C.data.lo := by
    rw [C.lo_eq]
    exact buf.level_left
  have hreg : g ⁻¹' Ioo C.data.lo C.data.hi⊆F.regularFlowDomain (g q-C.data.ν) := by
    rw [C.lo_eq,C.hi_eq,C.nu_eq]
    intro x hx
    exact buf.tube_flow_domain ⟨hx.1.le,hx.2.le⟩
  have hc₂ab : g q-C.data.ν∈Ioo a b := by
    rw [C.nu_eq]
    constructor <;> linarith
  have hc₂hi : g q-C.data.ν<C.data.hi := by
    rw [C.nu_eq,C.hi_eq]
    linarith
  obtain ⟨K⟩ := FullCancelConsts.nativeFullCancelConstsTarget_holds D F hg hp hq
    C.data C.σ ε C.sigma_cases C.sigma_forward hε h2γ h3ε hlo hreg hc₂ab hc₂hi
  exact ⟨{ cone := C, consts := K }⟩

end Poincare4D.NativeRelativeCriticalSwap.CanonicalCancelConsts
