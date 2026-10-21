import NativeTubeHighQPositiveTarget
import NativeQPositiveFaceCore
import NativeQChartZ
import NativeMiddleCarrierCharacterization

/-! DS-203 (assigned by Claude, leader): the actual closed middle flow tube
above the hi₁ level lies in the literal q positive region.
Reference stable435 Cancellation/Flow/CancelFlowQ2.lean:644–706.
Pointwise specification only. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeTubeHighQPositiveRecovery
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

open GoodCancelConsts NativeQPositiveFaceTargets NativeTransverseFieldTargets

/-- The actual closed middle flow tube, above the hi₁ level, lies in the
literal q positive region. -/
theorem nativeTubeHighQPositiveTarget_holds [T2Space P] :
    NativeTubeHighQPositiveTargets.nativeTubeHighQPositiveTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hp hq hg ε hε hchart hlt C K G
  dsimp only
  intro x hx hhi_le
  let k := GoodCancelConsts.parameters C K hg hε hchart hlt
  let c := k.middle
  -- carrier membership and the DS-191 height/normal characterization
  have hxO : x ∈ c.orientedTube := c.carrier_subset_orientedTube hg hx
  have hfζ := (NativeMiddleCarrierCharacterization.mem_carrier_iff_of_mem_orientedTube
    D F hq c hg x hxO).1 hx
  have hfI : g x ∈ Icc (c.c₁-c.η/2) (c.c₂+c.η/2) := hfζ.1
  have hζ : ‖c.ζ x‖≤c.δ' := hfζ.2
  -- the actual tube witness at the c₂ level
  obtain ⟨w, hw, hwx⟩ := hx.2
  have hw1 : morseNorm 5 w^2 ≤ 2*K.δ'^2 + 2*C.data.ν := hw.1
  have hw2 : 0 ≤ C.σ * CancelModel.uq (D.chart q hq).hk C.data.hkq w := hw.2
  have hwrm : morseNorm 5 w < D.rm q hq :=
    lt_of_pow_lt_pow_left₀ 2 (D.rm_pos q hq).le (hw1.trans_lt c.hwidth)
  have hwsrc : w ∈ (D.chart q hq).χ.source :=
    (D.chart q hq).hsrc w (hwrm.le.trans (D.hrm q hq).2)
  -- numerical buffers
  have hbuf := CancellationBufferTargets.nativeCancellationBuffers
    D F hg hp hq hε hchart hlt
  have hηpos : 0 < bufferEta D hp hq ε := hbuf.eta_pos
  have hη_le : bufferEta D hp hq ε ≤ (ε - (D.chart q hq).r₀^2/2)/4 := by
    have hmin : bufferEta D hp hq ε ≤ (upperEps D hq ε - (D.chart q hq).r₀^2/2)/2 := by
      unfold bufferEta
      exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have he : (upperEps D hq ε - (D.chart q hq).r₀^2/2)/2 =
        (ε - (D.chart q hq).r₀^2/2)/4 := by unfold upperEps; ring
    rwa [he] at hmin
  have hνeq : 2*C.data.ν = (D.chart q hq).r₀^2/2 + ε := by
    rw [C.nu_eq]; unfold upperEps; ring
  have hδ'2 : 2*K.δ'^2 ≤ ε/4 := by linarith [G.hδ'8]
  have hterm : 2*K.δ'^2 + 2*C.data.ν + c.η < 3*ε := by
    have h6 := (hchart q hq).1
    have hηsame : c.η = bufferEta D hp hq ε := rfl
    nlinarith [hδ'2, hνeq, hη_le, h6, hηsame]
  -- time and its a-priori bound
  let t : ℝ := c.c₂ - g x
  have htabs : |t| ≤ c.η/2 := by
    rw [abs_le]
    constructor
    · dsimp only [t]; linarith [hfI.2]
    · have hhi' : c.c₂ - c.η/4 ≤ g x := hhi_le
      dsimp only [t]; linarith [hhi',c.hη]
  have hB_lt : morseNorm 5 w^2 + 2*|t| < 3*ε := by
    nlinarith [hw1, htabs, hterm]
  have hBabs : morseNorm 5 w^2 + 2*|t| < D.rm q hq^2 := by
    have h8 := (hchart q hq).2
    linarith [hB_lt, h8, hε]
  -- the whole actual flow segment stays in the closed model ball
  have hsegS : ∀ s ∈ uIcc 0 t, F.flow s ((D.chart q hq).χ w) ∈
      (D.chart q hq).χ '' {y : Fin 5→ℝ | morseNorm 5 y^2 ≤ morseNorm 5 w^2 + 2*|t|} := by
    rcases le_or_gt 0 t with ht0 | ht0
    · have hB' : morseNorm 5 w^2 + 2*t < D.rm q hq^2 := by
        rwa [abs_of_nonneg ht0] at hBabs
      rw [abs_of_nonneg ht0]
      simpa only [uIcc_of_le ht0] using NativeQChartZTargets.flow_mem_qChartBall_of_nonneg
        (F:=F) (hq:=hq) hg hwrm ht0 hB'
    · have hB' : morseNorm 5 w^2 - 2*t < D.rm q hq^2 := by
        rw [abs_of_neg ht0] at hBabs; linarith
      rw [abs_of_neg ht0]
      simpa only [uIcc_of_ge ht0.le,sub_eq_add_neg,mul_neg] using NativeQChartZTargets.flow_mem_qChartBall_of_nonpos
        (F:=F) (hq:=hq) hg hwrm ht0.le hB'
  have hSsub : {y : Fin 5→ℝ | morseNorm 5 y^2 ≤ morseNorm 5 w^2 + 2*|t|} ⊆
      {y : Fin 5→ℝ | morseNorm 5 y < D.rm q hq} := by
    intro y hy
    exact lt_of_pow_lt_pow_left₀ 2 (D.rm_pos q hq).le (hy.trans_lt hBabs)
  have hsegBall : ∀ s ∈ uIcc 0 t,
      F.flow s ((D.chart q hq).χ w) ∈ NativeQChartZTargets.qChartBall D q hq := by
    intro s hs
    exact image_mono hSsub (hsegS s hs)
  -- endpoint: the actual q chart coordinate z of x
  obtain ⟨z, hzB, hχz⟩ := hsegS t right_mem_uIcc
  have hzrm : morseNorm 5 z < D.rm q hq :=
    lt_of_pow_lt_pow_left₀ 2 (D.rm_pos q hq).le (hzB.trans_lt hBabs)
  have hzsrc : z ∈ (D.chart q hq).χ.source :=
    (D.chart q hq).hsrc z (hzrm.le.trans (D.hrm q hq).2)
  have hzR : morseNorm 5 z ≤ (D.chart q hq).R := hzrm.le.trans (D.hrm q hq).2
  have hz3ε : morseNorm 5 z^2 < 3*ε := hzB.trans_lt hB_lt
  -- height identity of the actual Morse normal form at q
  have hheight : ∀ y : Fin 5 → ℝ, morseNorm 5 y≤(D.chart q hq).R →
      g ((D.chart q hq).χ y)=g q-CancelModel.uq (D.chart q hq).hk C.data.hkq y^2/2+
        ‖posPart (D.chart q hq).hk y‖^2/2 := by
    intro y hyR
    rw [(D.chart q hq).hnorm y hyR,morseNormalForm_split,
      CancelModel.norm_negPart_sq (D.chart q hq).hk C.data.hkq]
    ring
  -- flow back: the endpoint is reached from the c₂-level witness
  have hxreg : x ∈ F.regularFlowDomain c.c₂ :=
    c.hreg ⟨by linarith [c.hη, hfI.1], by linarith [c.hη, hfI.2]⟩
  have hc₂Icc : c.c₂ ∈ Icc a b := ⟨c.hc₂ab.1.le, c.hc₂ab.2.le⟩
  have hgχw : g ((D.chart q hq).χ w) = c.c₂ := by
    rw [hwx]
    change g (F.π c.c₂ x) = c.c₂
    exact F.f_π hg hc₂Icc hxreg
  have hflowx : F.flow t ((D.chart q hq).χ w) = x := by
    dsimp only [t]
    rw [hwx]
    change F.flow (c.c₂-g x) (F.flow (g x-c.c₂) x)=x
    rw [F.add,show g x-c.c₂+(c.c₂-g x)=0 by ring,F.flow_zero]
  have hχzx : (D.chart q hq).χ z = x := by rw [hχz, hflowx]
  -- Reuse the established old-flow orientation transport, rather than
  -- duplicate its IVT proof. The segment is derived from raw chart geometry.
  have hη_lt_eps : c.η < ε/2 := by
    have hηsame : c.η=bufferEta D hp hq ε := rfl
    rw [hηsame]
    nlinarith [hη_le, hε, sq_nonneg (D.chart q hq).r₀]
  have hνη : c.η/2<c.ν := by
    change c.η/2<C.data.ν
    nlinarith [hη_lt_eps,hνeq,sq_nonneg (D.chart q hq).r₀,hε]
  have hgx_lt : g x<g q := by
    have hlevel : c.c₂=g q-c.ν := c.hc₂
    linarith [hfI.2,hνη]
  have hc₂_lt : c.c₂<g q := by rw [c.hc₂]; linarith [c.hν]
  have hstay : ∀ s∈uIcc 0 (g x-c.c₂),
      F.flow s x∈NativeQChartZTargets.qChartBall D q hq := by
    have H := NativeQPositiveFaceCore.chart_segment_stay D F hp hq hg hε hchart hlt C K G
      hz3ε (by rw [hχzx]; exact hxO.1.1)
    simpa only [hχzx] using H
  have hσ0 : C.σ≠0 := by rcases C.sigma_cases with h|h <;> rw [h] <;> norm_num
  have hsign : 0≤C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq z := by
    have H := (NativeQAxisGeometry.orientation_projection_iff F (hq:=hq) hg C.data.hkq hσ0
      hc₂Icc hxreg hgx_lt hc₂_lt hstay).2 hxO.2
    rw [←hχzx,(D.chart q hq).χ.left_inv hzsrc] at H
    exact H.le
  -- (ii) the uq² upper bound from the hi₁ level inequality
  have hUBsq : k.uB^2=2*C.data.ν+bufferEta D hp hq ε/2 := by
    have hηpos' : 0<bufferEta D hp hq ε := hbuf.eta_pos
    have hUB : k.uB=Real.sqrt (2*C.data.ν+bufferEta D hp hq ε/2) := by
      rw [C.nu_eq]
      rfl
    rw [hUB,Real.sq_sqrt (by linarith [C.data.hν] : 0≤2*C.data.ν+bufferEta D hp hq ε/2)]
  have hhi_eq : k.middle.hi₁=g q-C.data.ν-bufferEta D hp hq ε/4 := rfl
  have hiff : ∀ y : Fin 5 → ℝ, morseNorm 5 y≤(D.chart q hq).R →
      (k.middle.hi₁≤g ((D.chart q hq).χ y) ↔
        CancelModel.uq (D.chart q hq).hk C.data.hkq y^2≤k.uB^2+‖posPart (D.chart q hq).hk y‖^2) := by
    intro y hyR
    rw [hheight y hyR,hhi_eq,hUBsq]
    constructor <;> intro h <;> linarith
  have hii : CancelModel.uq (D.chart q hq).hk C.data.hkq z^2≤
      k.uB^2+‖posPart (D.chart q hq).hk z‖^2 := by
    refine (hiff z hzR).1 ?_
    rwa [hχzx]
  -- (iv) the actual ζ product bound
  have hζ' : ‖c.ζ x‖≤K.δ' := hζ
  have hqnorm : qNormProductSq C z =
      ‖c.ζ x‖^2*(2*C.data.ν+‖c.ζ x‖^2) := by
    have h := NativeQPositiveFaceCore.qNormProductSq_eq_ζ D F hp hq hg hε hchart hlt C K G
      (y:=z) hz3ε (by rw [hχzx]; exact hxO)
    rw [hχzx] at h
    exact h.symm
  have hiv : qNormProductSq C z≤qNormProductBound C K := by
    rw [hqnorm,qNormProductBound]
    have hζ2 : ‖c.ζ x‖^2≤K.δ'^2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) hζ' 2
      simpa using h
    have hsum : 2*C.data.ν+‖c.ζ x‖^2≤2*C.data.ν+K.δ'^2 := by linarith
    exact mul_le_mul hζ2 hsum
      (by linarith [C.data.hν, sq_nonneg ‖c.ζ x‖]) (sq_nonneg K.δ')
  -- (iii) the positive-part bound through the literal νm and νMax
  have hden : 0 < 2*C.data.ν-bufferEta D hp hq ε := by
    nlinarith [hνeq, hη_le, hε]
  have huq_lower : 2*C.data.ν-bufferEta D hp hq ε ≤
      CancelModel.uq (D.chart q hq).hk C.data.hkq z^2 := by
    have hh := hheight z hzR
    rw [hχzx] at hh
    have hηsame : c.η = bufferEta D hp hq ε := rfl
    have hνsame : c.ν = C.data.ν := rfl
    nlinarith [hh, hfI.2, c.hc₂, hηsame, hνsame,
      sq_nonneg ‖posPart (D.chart q hq).hk z‖]
  have hprod : (2*C.data.ν-bufferEta D hp hq ε)*‖posPart (D.chart q hq).hk z‖^2≤
      qNormProductSq C z := by
    rw [qNormProductSq,CancelModel.norm_negPart_sq (D.chart q hq).hk C.data.hkq]
    exact mul_le_mul_of_nonneg_right huq_lower (sq_nonneg _)
  have hp2 : ‖posPart (D.chart q hq).hk z‖^2≤
      K.δ'^2*(2*C.data.ν+K.δ'^2)/(2*C.data.ν-bufferEta D hp hq ε) := by
    rw [le_div_iff₀ hden]
    calc ‖posPart (D.chart q hq).hk z‖^2*(2*C.data.ν-bufferEta D hp hq ε)
        = (2*C.data.ν-bufferEta D hp hq ε)*‖posPart (D.chart q hq).hk z‖^2 := mul_comm _ _
      _ ≤ qNormProductSq C z := hprod
      _ ≤ qNormProductBound C K := hiv
      _ = K.δ'^2*(2*C.data.ν+K.δ'^2) := rfl
  have hp_le_νm : ‖posPart (D.chart q hq).hk z‖≤νm C K := by
    have hnonneg : 0≤K.δ'^2*(2*C.data.ν+K.δ'^2)/(2*C.data.ν-bufferEta D hp hq ε) :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [C.data.hν, sq_nonneg K.δ'])) hden.le
    have hsq : ‖posPart (D.chart q hq).hk z‖^2≤(νm C K)^2 := by
      rw [νm,Real.sq_sqrt hnonneg]
      exact hp2
    have h := Real.sqrt_le_sqrt hsq
    have hνmdef : νm C K =
        Real.sqrt (K.δ'^2*(2*C.data.ν+K.δ'^2)/(2*C.data.ν-bufferEta D hp hq ε)) := rfl
    rw [hνmdef] at h ⊢
    rwa [Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (Real.sqrt_nonneg _)] at h
  have hνm_le_νMax : νm C K≤νMax C K hg hε hchart hlt := by
    have hsq : νm C K = Real.sqrt ((νm C K)^2) :=
      (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
    rw [hsq,νMax]
    apply Real.sqrt_le_sqrt
    have h1 : 0≤K.τ^2*(parameters C K hg hε hchart hlt).uB^2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have h2 : 0≤2*K.δ^2 := by nlinarith [sq_nonneg K.δ]
    linarith
  exact ⟨z,⟨hsign,hii,hp_le_νm.trans hνm_le_νMax,hiv⟩,hχzx⟩

#print axioms nativeTubeHighQPositiveTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.NativeTubeHighQPositiveRecovery
