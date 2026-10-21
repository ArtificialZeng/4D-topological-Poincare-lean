import NativeQHiFaceSignTarget

/-! DS202: pointwise q hi₁-face sign on the ORIGINAL W with the SAME C/K/G.
Reference CancelFlowQ2 171–197 (`two_δ_lt_uB` and the uB-sign half of
`hi₁_face`). No tube, flow, height or sign certificate is an input: the literal
q coordinate region supplies `σ·uq ≥ -2δ`, the geometry recovery supplies the
`morseNorm² < 3ε` chart-radius bound, and the actual Morse normal form supplies
the height identity on the hi₁ level. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQHiFaceSign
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

/-- The exact frozen raw consumer `nativeQHiFaceSignTarget` on the original W:
the literal `2δ < uB` scalar inequality and the pointwise `uB ≤ σ·uq` sign on
the actual hi₁ level of the literal q coordinate region. -/
theorem nativeQHiFaceSignTarget_proof [T2Space P] :
    NativeQHiFaceSignTargets.nativeQHiFaceSignTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hp hq hg ε hε hchart hlt C K G
  dsimp only
  let k := GoodCancelConsts.parameters C K hg hε hchart hlt
  have geo : NativeQRegionGeometry C K hg hε hchart hlt :=
    NativeQRegionGeometryRecovery.nativeQRegionGeometryTarget_proof D F hp hq hg hε hchart hlt C K G
  -- chart radius control
  have hRle : ∀ y : Fin 5 → ℝ, morseNorm 5 y^2<3*ε → morseNorm 5 y≤(D.chart q hq).R :=
    fun y hy => (k.norm_lt_rm_of_sq_lt_three_ε hq hy).le.trans (D.hrm q hq).2
  -- actual Morse normal form at q and the literal hi₁ / uB scalars
  have hUBsq : k.uB^2=2*C.data.ν+bufferEta D hp hq ε/2 := by
    have buf := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
    have hη : 0<bufferEta D hp hq ε := buf.eta_pos
    have hUB : k.uB=Real.sqrt (2*C.data.ν+bufferEta D hp hq ε/2) := by
      rw [C.nu_eq]
      rfl
    rw [hUB,Real.sq_sqrt (by linarith [C.data.hν] : 0≤2*C.data.ν+bufferEta D hp hq ε/2)]
  have hheight : ∀ y : Fin 5 → ℝ, morseNorm 5 y≤(D.chart q hq).R →
      g ((D.chart q hq).χ y)=g q-CancelModel.uq (D.chart q hq).hk C.data.hkq y^2/2+
        ‖posPart (D.chart q hq).hk y‖^2/2 := by
    intro y hyR
    rw [(D.chart q hq).hnorm y hyR,morseNormalForm_split,
      CancelModel.norm_negPart_sq (D.chart q hq).hk C.data.hkq]
    ring
  have hhi : k.middle.hi₁=g q-C.data.ν-bufferEta D hp hq ε/4 := rfl
  -- uB is a genuine square root, hence nonnegative (and positive)
  have hbuf := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
  have hη : 0<bufferEta D hp hq ε := hbuf.eta_pos
  have hUBpos : 0<k.uB := by
    have hUB : k.uB=Real.sqrt (2*C.data.ν+bufferEta D hp hq ε/2) := by
      rw [C.nu_eq]; rfl
    rw [hUB]
    exact Real.sqrt_pos.2 (by linarith [C.data.hν])
  -- `k.uB^2 > ε`, and then the literal scalar inequality `2δ < uB`
  have hεlt : ε<k.uB^2 := by
    rw [hUBsq,C.nu_eq]
    unfold upperEps
    linarith [sq_nonneg (D.chart q hq).r₀]
  have hδsq' : (2*K.δ)^2<k.uB^2 := by
    have h : (2*K.δ)^2=4*K.δ^2 := by ring
    rw [h]
    linarith [K.hδsq,hεlt]
  have h2δ_nonneg : 0≤2*K.δ := by linarith [K.hδ]
  have h2δltUB : 2*K.δ<k.uB :=
    (pow_lt_pow_iff_left₀ h2δ_nonneg hUBpos.le two_ne_zero).1 hδsq'
  refine ⟨h2δltUB,?_⟩
  -- pointwise sign on the literal q coordinate region and the actual hi₁ level
  intro y hy hgy
  have hyR : morseNorm 5 y≤(D.chart q hq).R := hRle y (geo.norm_sq_lt y hy)
  have hkey : CancelModel.uq (D.chart q hq).hk C.data.hkq y^2 =
      k.uB^2+‖posPart (D.chart q hq).hk y‖^2 := by
    rw [hheight y hyR,hhi] at hgy
    rw [hUBsq]
    linarith
  have huq : k.uB^2≤CancelModel.uq (D.chart q hq).hk C.data.hkq y^2 := by
    rw [hkey]
    linarith [sq_nonneg ‖posPart (D.chart q hq).hk y‖]
  have hσ2 : C.σ^2=1 := by
    rcases C.sigma_cases with h|h <;> rw [h] <;> norm_num
  have hmul : (C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y)^2 =
      CancelModel.uq (D.chart q hq).hk C.data.hkq y^2 := by
    rw [mul_pow,hσ2,one_mul]
  have hsq : k.uB^2≤(C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y)^2 := by
    rw [hmul]
    exact huq
  -- `σ·uq ≥ -2δ > -uB` and `(σ·uq)^2 ≥ uB^2` force `σ·uq ≥ uB`
  by_contra hcon
  push Not at hcon
  have hfac : 0≤(C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y-k.uB)*
      (C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y+k.uB) := by
    have hEq : (C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y-k.uB)*
        (C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y+k.uB) =
        (C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y)^2-k.uB^2 := by ring
    rw [hEq]
    linarith
  have hsum : 0<C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y+k.uB := by
    linarith [hy.1,h2δltUB]
  have hdiff : C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y-k.uB<0 := by linarith
  have hprod : (C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y-k.uB)*
      (C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y+k.uB)<0 :=
    mul_neg_of_neg_of_pos hdiff hsum
  linarith
end Poincare4D.NativeRelativeCriticalSwap.NativeQHiFaceSign
