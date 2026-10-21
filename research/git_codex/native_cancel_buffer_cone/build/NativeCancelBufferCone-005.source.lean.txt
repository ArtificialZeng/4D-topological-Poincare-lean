import NativeCancelNormalizedCone
import NativeCancellationBufferEntry
import NativeCancelSupport

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CancelBufferCone
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets CancelAxisTube CancelNormalizedCone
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

def lowerEps (ε : ℝ) : ℝ := ((D.chart p hp).r₀^2/2+ε)/2

def upperEps (ε : ℝ) : ℝ := ((D.chart q hq).r₀^2/2+ε)/2

def bufferEta (ε : ℝ) : ℝ :=
  min (lowerEps D hp ε-(D.chart p hp).r₀^2/2)
    (upperEps D hq ε-(D.chart q hq).r₀^2/2)/2

def rhoA (ε : ℝ) : ℝ := Real.sqrt (2*lowerEps D hp ε-bufferEta D hp hq ε/2)
def rhoB (ε : ℝ) : ℝ := Real.sqrt (2*lowerEps D hp ε+bufferEta D hp hq ε/2)

/-- Output data are constructed, never an input. The annuli are the actual
DS185 straddling radii, not DS184's third-radius intermediate buffers. -/
structure CanonicalBufferCone (ε : ℝ) where
  data : AxisData D F hp hq
  nu_eq : data.ν=upperEps D hq ε
  gamma_eq : data.γ=lowerEps D hp ε
  rhoA_eq : data.ρA=rhoA D hp hq ε
  rhoB_eq : data.ρB=rhoB D hp hq ε
  lo_eq : data.lo=g p+lowerEps D hp ε-bufferEta D hp hq ε
  hi_eq : data.hi=g q-upperEps D hq ε+bufferEta D hp hq ε
  arm_index : Fin 2
  arm_eq : data.u₀=NativeBridgeArmGeometry.armPt (D.chart q hq) data.hkq (upperEps D hq ε) arm_index
  e₁ : Fin 5→ℝ
  e₁_eq : e₁=data.axis
  e₁_unit : morseNorm 5 e₁=1
  σ : ℝ
  sigma_eq : σ=(if arm_index=0 then 1 else -1)
  sigma_cases : σ=1 ∨ σ=-1
  sigma_forward : 0<σ*data.qUq data.u₀
  cone_consts : ∀ δPrime : ℝ, 0<δPrime → Nonempty (NativeCancelConeConsts data σ δPrime ε)

/-- Canonical actual producer. Every axis, arm, flow-entry, orientation and
successful cone is produced internally from the original D/F good pair. -/
theorem exists_canonical_buffer_cone
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ}
    (hε : 0<ε) (hgood : F.nativeGoodPairAt ε p q hp hq)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) : Nonempty (CanonicalBufferCone D F hp hq ε) := by
  let eps1 := lowerEps D hp ε
  let eps2 := upperEps D hq ε
  let c1 := g p+eps1
  let c2 := g q-eps2
  let eta := bufferEta D hp hq ε
  let A := rhoA D hp hq ε
  let B := rhoB D hp hq ε
  have H := CancellationBufferEntry.exists_native_buffer_level_entry D F hg hp hq hε hgood hchart hlt
  dsimp only at H
  obtain ⟨buf,heps1,heps2,hlevels,hc1,hc2,hreg,hkp,hkq,i,y₀,
    hu_mem,hu_pure,hu_sq,hy_mem,hy_sq,hentry,hrest⟩ := H
  have heps2' : 0<eps2 := heps2
  have hclt : c1<c2 := buf.c_lt
  let u₀ := NativeBridgeArmGeometry.armPt (D.chart q hq) hkq eps2 i
  have S := NativeCancelSupportTargets.nativeCancelSupportTarget_proof
    (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) (p:=p) (q:=q)
  unfold NativeCancelSupportTargets.nativeCancelSupportTarget at S
  specialize S D F hg hp hq hkp hkq hε hchart hlt
  dsimp only at S
  obtain ⟨_,_,_,_,_,hlo12,hlo21,hhi12,hannp,hannq,hAsq,hBsq,hrestS⟩ := S
  have hη : 0<eta := buf.eta_pos
  have hApos : 0<A := hannp.1
  have hleft : (D.chart p hp).r₀<A := hannp.2.1
  have hB_rm : B<D.rm p hp := hannp.2.2.2.2.1
  have hAsq' : A^2=2*(c1-eta/4-g p) := hAsq
  have hBsq' : B^2=2*(c1+eta/4-g p) := hBsq
  have hheight_low : g p+A^2/2=c1-eta/4 := by linarith
  have hheight_high : g p+B^2/2=c1+eta/4 := by linarith
  have hsub : Icc (g p+A^2/2) (g p+B^2/2)⊆Icc (c1-eta) (c2+eta) := by
    intro t ht
    rw [hheight_low,hheight_high] at ht
    constructor <;> linarith [ht.1,ht.2,hclt]
  have hbase : A≤Real.sqrt (2*eps1) ∧ Real.sqrt (2*eps1)≤B := by
    constructor
    · exact Real.sqrt_le_sqrt (by change 2*eps1-eta/2≤2*eps1;linarith)
    · exact Real.sqrt_le_sqrt (by change 2*eps1≤2*eps1+eta/2;linarith)
  let C : AxisData D F hp hq := {
    hkp := hkp, hkq := hkq, ν := eps2, γ := eps1, ρA := A, ρB := B,
    lo := c1-eta, hi := c2+eta, u₀ := u₀, y₀ := y₀,
    hν := heps2, hγ := heps1, levels := buf.c_lt,
    u_mem := hu_mem, u_pure := hu_pure, u_sq := hu_sq,
    y_mem := hy_mem, y_sq := hy_sq, entry := hentry,
    left := hleft, base_bounds := hbase, right := hB_rm,
    heights := by
      intro t ht
      have ht' := hsub ht
      exact ⟨buf.strip_left.trans_le ht'.1,ht'.2.trans_lt buf.strip_right⟩,
    avoids := by
      intro x hx r hr
      exact buf.avoid_closed_ball x (hsub hx) r hr,
    regular := by
      intro x hx
      exact buf.tube_flow_domain (hsub hx),
    lo_bound := by rw [hheight_low];linarith,
    hi_bound := by rw [hheight_high];linarith [hclt] }
  let σ : ℝ := if i=0 then 1 else -1
  have hσ : σ=1 ∨ σ=-1 := by dsimp [σ];split_ifs <;> simp
  have hσu : 0<σ*C.qUq C.u₀ := by
    change 0<σ*(negPart (D.chart q hq).hk u₀ ⟨0,by omega⟩)
    dsimp only [u₀,NativeBridgeArmGeometry.armPt]
    rw [ModelField.negPart_recombine]
    by_cases hi : i=0
    · simp [σ,hi,PiLp.smul_apply]
      exact heps2'
    · simp [σ,hi,PiLp.smul_apply]
      exact heps2'
  refine ⟨{
    data := C
    nu_eq := rfl
    gamma_eq := rfl
    rhoA_eq := rfl
    rhoB_eq := rfl
    lo_eq := rfl
    hi_eq := rfl
    arm_index := i
    arm_eq := rfl
    e₁ := C.axis
    e₁_eq := rfl
    e₁_unit := C.axis_norm
    σ := σ
    sigma_eq := rfl
    sigma_cases := hσ
    sigma_forward := hσu
    cone_consts := fun δPrime hδPrime =>
      exists_nativeCancelConeConsts C hg hσ hσu hδPrime hε }⟩

end Poincare4D.NativeRelativeCriticalSwap.CancelBufferCone
