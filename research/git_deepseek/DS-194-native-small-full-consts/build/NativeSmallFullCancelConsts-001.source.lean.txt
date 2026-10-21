import NativeSmallFullCancelConstsTarget
import NativeFullCancelConsts

/-!
# DS194: arbitrarily small actual FULL cancellation constants

The genuine missing producer before good width selection. From the SAME raw
physical-boundary data, the SAME supplied `CanonicalBufferCone C`, and the
original raw inequalities, this produces for every `R > 0` a literal
`NativeFullCancelConsts C.data C.σ ε` whose `δ'` is below `R`.

Route (no desired hdB/cone/Good is an input):

1. The actual DS184 buffers on the same raw `D`/`F` give the canonical
   specialization inequalities used by `NativeCanonicalCancelConsts`
   (`2γ < 3ε`, the lower level, the open band regularity, and the upper
   level facts).
2. The existing actual `CancelHdB.native_cancel_hdB` on `C.data` produces a
   positive `δ₀` and the whole oriented-p-ball differential inequality.
3. For the arbitrary ceiling `R > 0` choose
   `δ' = min (δ₀/2) (min (√ε/2) (R/2))`.
4. The existing `CancelNormalizedCone.exists_nativeCancelConeConsts` at
   exactly this `δ'` produces a NEW actual strict normalized cone, so
   `hcone`'s `ζ < δ'` conclusion is genuinely at the selected width.
5. Assemble the literal full record on exactly `C.data` and `C.σ`.

Not done here: Good, the whole modified-field escape, the cancellation
field, DET, a product, or CH standardness.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeSmallFullCancelConstsTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CancelBufferCone NativeFullCancelConstsTargets
open NativeTransverseFieldTargets CancelAxisTube
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- **Arbitrarily small actual full cancellation constants** on the SAME
supplied canonical cone. No successful full-constant, cone, hdB or Good object
is assumed: both geometric conclusions are produced at the chosen width. -/
theorem nativeSmallFullCancelConstsTarget_proof [T2Space P] :
    nativeSmallFullCancelConstsTarget (P := P) (U := U) (g := g) (a := a) (b := b) := by
  unfold nativeSmallFullCancelConstsTarget
  intro p q D F hg hp hq ε hε hchart hlt C R hR
  -- 1. the raw canonical specialization, retaining the supplied C
  have buf := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
  dsimp only at buf
  have hγ : lowerEps D hp ε < ε := buf.eps_left.2.1
  have hη : 0 < bufferEta D hp hq ε := buf.eta_pos
  have hc : g p + lowerEps D hp ε < g q - upperEps D hq ε := buf.c_lt
  have hsl : a < g p + lowerEps D hp ε - bufferEta D hp hq ε := buf.strip_left
  have hsr : g q - upperEps D hq ε + bufferEta D hp hq ε < b := buf.strip_right
  have h2γ : 2 * C.data.γ < 3 * ε := by rw [C.gamma_eq]; linarith
  have h3ε : 3 * ε < D.rm p hp ^ 2 := by linarith [(hchart p hp).2]
  have hlo : g p + (D.chart p hp).r₀ ^ 2 / 2 < C.data.lo := by
    rw [C.lo_eq]
    exact buf.level_left
  have hreg : g ⁻¹' Ioo C.data.lo C.data.hi ⊆ F.regularFlowDomain (g q - C.data.ν) := by
    rw [C.lo_eq, C.hi_eq, C.nu_eq]
    intro x hx
    exact buf.tube_flow_domain ⟨hx.1.le, hx.2.le⟩
  have hc₂ab : g q - C.data.ν ∈ Ioo a b := by
    rw [C.nu_eq]
    constructor <;> linarith
  have hc₂hi : g q - C.data.ν < C.data.hi := by
    rw [C.nu_eq, C.hi_eq]
    linarith
  -- 2. the raw p-annulus levels for the actual hdB
  have hρA := C.data.rhoA_pos
  have hsq : Real.sqrt (2 * C.data.γ) ^ 2 = 2 * C.data.γ := Real.sq_sqrt (by linarith [C.data.hγ])
  have hA2 : C.data.ρA ^ 2 ≤ 2 * C.data.γ := by
    have := pow_le_pow_left₀ hρA.le C.data.base_bounds.1 2
    rwa [hsq] at this
  have hB2 : 2 * C.data.γ ≤ C.data.ρB ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) C.data.base_bounds.2 2
    rwa [hsq] at this
  have hc₁mem : g p + C.data.γ ∈ Icc (g p + C.data.ρA ^ 2 / 2) (g p + C.data.ρB ^ 2 / 2) :=
    ⟨by linarith, by linarith⟩
  have hc₁ab : g p + C.data.γ ∈ Ioo a b := C.data.heights hc₁mem
  have hloc₁ : C.data.lo < g p + C.data.γ := by linarith [C.data.lo_bound]
  have hord : C.data.lo < g p + C.data.γ ∧ g p + C.data.γ < g q - C.data.ν ∧
      g q - C.data.ν < C.data.hi := ⟨hloc₁, C.data.levels, hc₂hi⟩
  -- 3. the actual whole oriented p-ball hdB
  obtain ⟨δ₀, hδ₀, hdB⟩ := CancelHdB.native_cancel_hdB F hp hq hg C.data.hkp C.data.hkq hε
    C.data.hν C.data.hγ h2γ h3ε hlo rfl rfl hord hc₁ab hc₂ab hreg C.data.u_mem C.data.u_pure
    C.data.u_sq C.data.y_mem C.data.y_sq C.data.entry (σ := C.σ) C.sigma_forward
  -- 4. the arbitrary external ceiling R
  set δ' : ℝ := min (δ₀ / 2) (min (Real.sqrt ε / 2) (R / 2)) with hδ'def
  have hδ'pos : 0 < δ' := lt_min (by linarith) (lt_min (by positivity) (by linarith))
  have hδ'δ₀ : δ' < δ₀ := (min_le_left _ _).trans_lt (by linarith)
  have hδ'R : δ' < R :=
    (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hδ'ε : δ' ^ 2 < ε := by
    have h1 : δ' ≤ Real.sqrt ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have h2 := pow_le_pow_left₀ hδ'pos.le h1 2
    have hs := Real.sq_sqrt hε.le
    nlinarith
  -- 5. a NEW actual strict normalized cone at exactly this width
  obtain ⟨K⟩ := CancelNormalizedCone.exists_nativeCancelConeConsts C.data hg C.sigma_cases
    C.sigma_forward hδ'pos hε
  -- 6. assemble the literal full record on the SAME C.data and C.σ
  refine ⟨{ δ := K.δ
            δ' := δ'
            τ := K.τ
            hδ := K.hδ
            hδ' := hδ'pos
            hτ := K.hτ
            hδδ' := K.hδδPrime
            hδ'ε := hδ'ε
            hτ1 := K.hτ1
            hδsq := K.hδsq
            hdB := fun y hy hx hζ0 hζδ => hdB y hy hx.1 hx.2 hζ0 (hζδ.trans hδ'δ₀)
            hcone := K.hcone }, hδ'R⟩

end Poincare4D.NativeRelativeCriticalSwap.NativeSmallFullCancelConstsTargets
