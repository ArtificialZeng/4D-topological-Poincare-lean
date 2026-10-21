import NativeSheetNeighborhoodTarget

/-!
# DS192 — actual original-flow sheet neighborhood (raw cone sheet input)

This file proves EXACTLY
`Poincare4D.NativeRelativeCriticalSwap.NativeSheetNeighborhoodTargets.nativeSheetNeighborhoodTarget`
with terminal theorem `nativeSheetNeighborhoodTarget_proof`.

The inputs are the SAME original `W`/`g`/`D`/`F`, the same `hp`/`hq`, `ε > 0`,
the raw chart inequalities `r₀² < 2ε` and `8ε < rm²`, the raw level gap
`g p + 2ε < g q`, and the already produced `C : CanonicalBufferCone D F hp hq ε`.
No `FullCancelConsts`, `Good`, desired radius, continuity, positive-axis,
capture or `S`-nonzero hypothesis is used or assumed.

The three conclusions are the literal reference `exists_r₁`:
`‖v‖² < ε`, the actual flowed sheet lies in the ORIGINAL `p`-chart image of
`N² < 3ε`, and the actual transition axial component is positive.

Sources (consumed, not re-proved):
* `LevelTransition.native_level_transition` (CL native level transition,
  reference `CancelField.lean:2016-2501`): produces the actual `Y`, `H`,
  `Y 0 = y₀`, `r₀ > 0`, joint smoothness, the `rm`-ball/level facts.
* `AxisData` (`NativeCancelAxisTube`): the canonical `C.data` entry, radius,
  purity, square, axis normalization, and `y_norm_pos`.
* `CancellationBufferTargets.nativeCancellationBuffers` (DS184): the actual
  regular flow band `tube_flow_domain` and strip bounds on the SAME raw data.
* `NativeCancelHdB.lean:414-445` (CL): the proof-local finite-sum axial
  positivity and the `axialL` continuity/open-`Ioi` radius argument. Only that
  scalar continuity step is ported here, with attribution.

Not proved here: `hLσ`, `FullConsts → Good`, modified-field escape,
cancellation. No `FullCancelConsts` import or hypothesis is used.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeSheetNeighborhoodTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CancelAxisTube CancelBufferCone LevelTransition NativeLevelTransitionTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- The canonical buffer gap is strictly positive from the raw chart-radius
input `r₀² < 2ε` alone. This is the scalar specialization of the same fact
already produced by DS184's `nativeCancellationBuffers`; it is rederived here
only to fix the strict level order without importing any full-constant input. -/
theorem bufferEta_pos {p q : CappedCylinder (U:Set P)}
    {D : GradientLikeStrip fiveModel g a b {p,q}}
    {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
    {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))}
    {ε : ℝ} (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2) :
    0 < bufferEta D hp hq ε := by
  have hA : 0 < lowerEps D hp ε - (D.chart p hp).r₀^2/2 := by
    dsimp only [lowerEps]
    linarith [(hchart p hp).1]
  have hB : 0 < upperEps D hq ε - (D.chart q hq).r₀^2/2 := by
    dsimp only [upperEps]
    linarith [(hchart q hq).1]
  dsimp only [bufferEta]
  linarith [lt_min hA hB]

/-- **DS192 original-flow sheet neighborhood.** From only the original
`W/g/D/F`, `ε`, the raw radius/gap inequalities and the already produced
canonical buffer cone, the literal three-part reference neighborhood exists.
The radius is produced, not assumed; the sheet and axial component are the
actual `flowedTransitionSheet` and `pChartTransition`, and the chart image is
the ORIGINAL `(D.chart p hp).χ '' {N² < 3ε}`. -/
theorem nativeSheetNeighborhoodTarget_proof [T2Space P] :
    nativeSheetNeighborhoodTarget (U := U) (g := g) (a := a) (b := b) := by
  intro p q D F hg hp hq ε hε hchart hlt C
  -- The actual buffer regular band and strip bounds on the SAME raw data.
  have buf := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
  have heta : 0 < bufferEta D hp hq ε := bufferEta_pos hchart
  have hsl : a < g p + lowerEps D hp ε - bufferEta D hp hq ε := buf.strip_left
  have hsr : g q - upperEps D hq ε + bufferEta D hp hq ε < b := buf.strip_right
  have hhib : C.data.hi < b := by
    rw [C.hi_eq]
    exact hsr
  -- Strict level order of the canonical data.
  have hc12 : g p + C.data.γ < g q - C.data.ν := C.data.levels
  have hlo : C.data.lo < g p + C.data.γ := by
    rw [C.lo_eq, C.gamma_eq]
    linarith [heta]
  have hhi : g q - C.data.ν < C.data.hi := by
    rw [C.hi_eq, C.nu_eq]
    linarith [heta]
  have hord : C.data.lo < g p + C.data.γ ∧
      g p + C.data.γ < g q - C.data.ν ∧ g q - C.data.ν < C.data.hi :=
    ⟨hlo, hc12, hhi⟩
  -- The levels lie in the strip and in the flow domain (actual DS184 band).
  have hc1ab : g p + C.data.γ ∈ Ioo a b := by
    constructor
    · rw [C.gamma_eq]
      linarith [hsl, heta]
    · linarith [hc12, hhi, hhib]
  have hc2ab : g q - C.data.ν ∈ Ioo a b := by
    constructor
    · linarith [hc1ab.1, hc12]
    · linarith [hhi, hhib]
  have hreg : g ⁻¹' Ioo C.data.lo C.data.hi ⊆ F.regularFlowDomain (g q - C.data.ν) := by
    intro x hx
    have hx' : g x ∈ Ioo (g p + lowerEps D hp ε - bufferEta D hp hq ε)
        (g q - upperEps D hq ε + bufferEta D hp hq ε) := by
      simpa only [Set.mem_preimage, C.lo_eq, C.hi_eq] using hx
    rw [C.nu_eq]
    exact buf.tube_flow_domain ⟨hx'.1.le, hx'.2.le⟩
  -- CP1: instantiate the EXISTING actual level transition with C.data.u₀/y₀
  -- and the actual C.data.entry at c₁ = g p + γ, c₂ = g q - ν.
  obtain ⟨hY0, _he₁, _hT0, r₀, hr₀, hYsm, _hTsm, hpt, _hinj, _haxial,
      _hDTinj, _δL, _hδL, _hδLr, _hposI⟩ :=
    LevelTransition.native_level_transition hq F hp hg C.data.hkp C.data.hν C.data.hγ
      rfl rfl hord hc1ab hc2ab hreg C.data.u_mem C.data.u_pure C.data.u_sq
      C.data.y_mem C.data.y_sq C.data.entry
  -- CP2: 2γ < 3ε from C.gamma_eq and the raw r₀² < 2ε.
  have h2γ : 2 * C.data.γ < 3 * ε := by
    rw [C.gamma_eq]
    dsimp only [lowerEps]
    linarith [(hchart p hp).1]
  -- CP2: on the transition radius the actual flowed sheet enters the ORIGINAL
  -- p-chart image of N² < 3ε. The witness p-coordinate is exactly Y v, and
  -- the chart right inverse identifies χ (Y v) with the actual flowed sheet.
  have hmem : ∀ v : EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)), ‖v‖<r₀ →
      flowedTransitionSheet F hq (g p + C.data.γ) (g q - C.data.ν) C.data.ν C.data.u₀ v ∈
        (D.chart p hp).χ '' {y | morseNorm 5 y^2<3*ε} := by
    intro v hv
    obtain ⟨_hsheet, hHp, hYsq, _hQ, _hζ, _hZ⟩ := hpt v hv
    refine ⟨pChartTransition F hp hq (g p + C.data.γ) (g q - C.data.ν)
      C.data.ν C.data.u₀ v, ?_, ?_⟩
    · show morseNorm 5 (pChartTransition F hp hq (g p + C.data.γ) (g q - C.data.ν)
        C.data.ν C.data.u₀ v) ^ 2 < 3 * ε
      rw [hYsq]
      exact h2γ
    · exact (D.chart p hp).symm_image_eq (D.modelBall_subset_image_ball p hp hHp)
  -- CP3: the actual axial component at 0 is N(y₀) > 0, via the finite-sum
  -- identity and C.e₁_eq / C.data.axis / C.data.y_norm_pos.
  have hax0 : 0 < ∑ i, pChartTransition F hp hq (g p + C.data.γ) (g q - C.data.ν)
      C.data.ν C.data.u₀ 0 i * C.e₁ i := by
    rw [hY0, C.e₁_eq, AxisData.axis]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hs : ∑ i, C.data.y₀ i * ((morseNorm 5 C.data.y₀)⁻¹ * C.data.y₀ i) =
        (morseNorm 5 C.data.y₀)⁻¹ * ∑ i, C.data.y₀ i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs, ← LevelTransitionCone.morseNorm_sq_eq_sum]
    have h2 : (morseNorm 5 C.data.y₀)⁻¹ * morseNorm 5 C.data.y₀ ^ 2 =
        morseNorm 5 C.data.y₀ := by
      have hypos := C.data.y_norm_pos
      rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hypos.ne', one_mul]
    rw [h2]
    exact C.data.y_norm_pos
  have hYcont0 : ContinuousAt (pChartTransition F hp hq (g p + C.data.γ)
      (g q - C.data.ν) C.data.ν C.data.u₀) 0 :=
    hYsm.continuousOn.continuousAt (Metric.ball_mem_nhds 0 hr₀)
  have haxc : ContinuousAt (fun v => ∑ i, pChartTransition F hp hq (g p + C.data.γ)
      (g q - C.data.ν) C.data.ν C.data.u₀ v i * C.e₁ i) 0 := by
    have hfun : (fun v => ∑ i, pChartTransition F hp hq (g p + C.data.γ)
          (g q - C.data.ν) C.data.ν C.data.u₀ v i * C.e₁ i) =
        fun v => LevelTransition.axialL C.e₁ (pChartTransition F hp hq (g p + C.data.γ)
          (g q - C.data.ν) C.data.ν C.data.u₀ v) := by
      funext v
      rw [LevelTransition.axialL_apply, LevelTransition.transitionAxial_eq_sum]
    rw [hfun]
    exact (LevelTransition.axialL C.e₁).continuous.continuousAt.comp hYcont0
  obtain ⟨rax, hrax, hballax⟩ :=
    Metric.mem_nhds_iff.1 (haxc.preimage_mem_nhds (isOpen_Ioi.mem_nhds hax0))
  -- The produced radius: the transition radius, the positive-axis radius and
  -- a genuine norm² < ε radius, intersected.
  refine ⟨min r₀ (min rax (Real.sqrt ε)), ?_, ?_⟩
  · exact lt_min hr₀ (lt_min hrax (Real.sqrt_pos.2 hε))
  · intro v hv
    have hvr : ‖v‖ < r₀ := hv.trans_le (min_le_left _ _)
    have hvrax : ‖v‖ < rax := (hv.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    have hvε : ‖v‖ < Real.sqrt ε := (hv.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    refine ⟨?_, hmem v hvr, ?_⟩
    · have hsq : ‖v‖^2 < ε := by
        have h1 : 0 ≤ ‖v‖ := norm_nonneg v
        have h2 : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
        have h3 : (Real.sqrt ε)^2 = ε := Real.sq_sqrt hε.le
        have h4 : 0 < (Real.sqrt ε - ‖v‖) * (Real.sqrt ε + ‖v‖) :=
          mul_pos (sub_pos.2 hvε) (add_pos_of_pos_of_nonneg h2 h1)
        nlinarith
      exact hsq
    · have hvball : v ∈ Metric.ball 0 rax := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hvrax
      have hs := hballax hvball
      rw [transitionAxial_eq_sum]
      exact hs

end Poincare4D.NativeRelativeCriticalSwap.NativeSheetNeighborhoodTargets
