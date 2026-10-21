import NativeSheetDefectSignTarget
import NativeLevelTransition

/-!
# DS195 — actual selected-sheet axial-defect sign radius

This file proves EXACTLY
`Poincare4D.NativeRelativeCriticalSwap.NativeSheetDefectSignTargets.nativeSheetDefectSignTarget`
with terminal theorem `nativeSheetDefectSignTarget_proof`.

The inputs are the SAME original physical-boundary `W`/`g`/`D`/`F`, the SAME
`hp`/`hq`, `ε > 0`, the original raw chart inequalities `r₀² < 2ε` and
`8ε < rm²`, the raw level gap `g p + 2ε < g q`, and the SAME already produced
`C : CanonicalBufferCone D F hp hq ε`.  No `FullCancelConsts`, no `Good`, no
desired sign radius, no desired sign inequality, no `hreg`, and no successful
capture certificate is an input.

The actual map is
`Y = pChartTransition F hp hq (g p + C.data.γ) (g q - C.data.ν) C.data.ν C.data.u₀`
and the actual target calls
`pChartZ F hp hq (g q - C.data.ν) C.data.ν (Y v)`.

Reused public suppliers (not re-proved here):
* `CancellationBufferTargets.nativeCancellationBuffers` (DS184): the actual
  regular flow band and strip bounds on the SAME raw data.
* `CancelHdB.native_cancel_hdB` (public whole oriented p-ball hdB): it provides
  the genuine positive `δ` and the literal `axialDefectDifferential` sign for
  every actual `p`-coordinate `y` in the oriented tube with the selected sign.
  Its proof-local `hlevel` is NOT unfolded or reproduced.
* `LevelTransition.native_level_transition` (public actual level transition):
  it provides `rT > 0` together with the actual sheet radius, `p`-ball
  membership, `N (Y v)² = 2γ`, and `ζ (H v) = v` facts.
* `LevelTransition.H_mem_tube`, `π_H`, and `negPart_sheet`: the actual tube
  membership, the forward selected-sheet coordinate identity, and the literal
  scalar orientation of the negative sheet coordinate.
* `CanonicalBufferCone`/`AxisData`: the same original `C.data`, `C.σ`, axis,
  arm, orientation and flow entry.  The target's `C.e₁` is rewritten by the
  actual `C.e₁_eq` to definitionally the same normalized original axis
  `transitionAxis C.data.y₀` used by the public hdB.

Not done here: `FullCancelConsts`, `Good`, the modified-field escape,
cancellation, DET/product/CH standardness.
-/

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeSheetDefectSignTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CancelBufferCone CancelAxisTube LevelTransition NativeLevelTransitionTargets
open NativeTransverseFieldTargets NativeCancelHdBTargets CancellationBufferTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- **DS195 actual selected-sheet axial-defect sign radius.**  From only the
original raw data and the already produced canonical cone `C`, a genuine
positive radius is produced such that the literal `axialDefectDifferential` of
the actual `Y v` against the actual `pChartZ (Y v)` is strictly negative for
every nonzero actual transverse `v` inside that radius. -/
theorem nativeSheetDefectSignTarget_proof [T2Space P] :
    nativeSheetDefectSignTarget (P := P) (U := U) (g := g) (a := a) (b := b) := by
  unfold nativeSheetDefectSignTarget
  intro p q D F hg hp hq ε hε hchart hlt C
  -- 1. Actual raw cancellation buffers on the SAME D/F, keeping THIS C fixed.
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
  -- 2. The raw p-annulus levels for the actual hdB (AxisData, no new premise).
  have hρA := C.data.rhoA_pos
  have hsq : Real.sqrt (2 * C.data.γ) ^ 2 = 2 * C.data.γ :=
    Real.sq_sqrt (by linarith [C.data.hγ])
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
  -- 3. The public actual whole oriented p-ball hdB on exactly this C.data.
  obtain ⟨δ, hδ, hdB⟩ := CancelHdB.native_cancel_hdB F hp hq hg C.data.hkp C.data.hkq hε
    C.data.hν C.data.hγ h2γ h3ε hlo rfl rfl hord hc₁ab hc₂ab hreg C.data.u_mem C.data.u_pure
    C.data.u_sq C.data.y_mem C.data.y_sq C.data.entry (σ := C.σ) C.sigma_forward
  -- 4. The public actual level transition with the SAME raw band and entry.
  obtain ⟨_, _, _, rT, hrT, _, _, hpt, _, _, _, _, _, _, _⟩ :=
    LevelTransition.native_level_transition hq F hp hg C.data.hkp C.data.hν C.data.hγ
      rfl rfl hord hc₁ab hc₂ab hreg C.data.u_mem C.data.u_pure C.data.u_sq
      C.data.y_mem C.data.y_sq C.data.entry
  -- 5. The produced actual radius: the transition radius and the hdB radius.
  refine ⟨min rT δ, lt_min hrT hδ, ?_⟩
  intro v hv0 hvr
  have hvT : ‖v‖ < rT := hvr.trans_le (min_le_left _ _)
  have hvδ : ‖v‖ < δ := hvr.trans_le (min_le_right _ _)
  obtain ⟨hsheet, hHp, hYsq, _, hζ, _⟩ := hpt v hvT
  -- 6. The genuine p-chart inverse identifies the actual p-chart point with H v.
  have hχY : (D.chart p hp).χ (pChartTransition F hp hq (g p + C.data.γ) (g q - C.data.ν)
      C.data.ν C.data.u₀ v) =
      flowedTransitionSheet F hq (g p + C.data.γ) (g q - C.data.ν) C.data.ν C.data.u₀ v :=
    (D.chart p hp).symm_image_eq (D.modelBall_subset_image_ball p hp hHp)
  -- 7. Actual tube membership of the flowed sheet from H_mem_tube.
  have hytube : (D.chart p hp).χ (pChartTransition F hp hq (g p + C.data.γ) (g q - C.data.ν)
      C.data.ν C.data.u₀ v) ∈ nativeTransverseTube F hq C.data.lo C.data.hi (g q - C.data.ν) := by
    rw [hχY]
    exact LevelTransition.H_mem_tube hq F hg C.data.hν rfl hord hc₁ab hc₂ab hreg
      C.data.u_pure C.data.u_sq hsheet
  -- 8. Forward selected-sheet coordinate identity (π_H and the q-chart inverse).
  have hxy : nativeTransverseCoordinates F hq (g q - C.data.ν)
      ((D.chart p hp).χ (pChartTransition F hp hq (g p + C.data.γ) (g q - C.data.ν)
        C.data.ν C.data.u₀ v)) =
      transitionSheet hq C.data.ν C.data.u₀ v := by
    rw [hχY]
    unfold nativeTransverseCoordinates
    rw [LevelTransition.π_H hq F hg C.data.hν rfl hord hc₁ab hc₂ab hreg
      C.data.u_pure C.data.u_sq hsheet,
      (D.chart q hq).χ.left_inv ((D.chart q hq).hsrc _ (hsheet.le.trans (D.hrm q hq).2))]
  -- 9. The literal selected orientation is computed, not assumed.
  have hσ : 0 < C.σ * negativeCoordinate (D.chart q hq).hk C.data.hkq
      (nativeTransverseCoordinates F hq (g q - C.data.ν)
        ((D.chart p hp).χ (pChartTransition F hp hq (g p + C.data.γ) (g q - C.data.ν)
          C.data.ν C.data.u₀ v))) := by
    rw [hxy]
    have hcoord : negativeCoordinate (D.chart q hq).hk C.data.hkq
        (transitionSheet hq C.data.ν C.data.u₀ v) =
        (Real.sqrt (2 * C.data.ν + ‖v‖ ^ 2) / Real.sqrt (2 * C.data.ν)) *
          negativeCoordinate (D.chart q hq).hk C.data.hkq C.data.u₀ := by
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin (D.chart q hq).k) =>
          z ⟨0, by rw [C.data.hkq]; omega⟩)
        (LevelTransition.negPart_sheet hq C.data.ν C.data.u₀ v)
      simpa [negativeCoordinate, PiLp.smul_apply, smul_eq_mul] using h0
    have hα : 0 < Real.sqrt (2 * C.data.ν + ‖v‖ ^ 2) / Real.sqrt (2 * C.data.ν) :=
      div_pos (Real.sqrt_pos.2 (by linarith [C.data.hν, sq_nonneg ‖v‖]))
        (Real.sqrt_pos.2 (by linarith [C.data.hν]))
    have hσu : 0 < C.σ * negativeCoordinate (D.chart q hq).hk C.data.hkq C.data.u₀ := by
      simpa [AxisData.qUq, negativeCoordinate] using C.sigma_forward
    rw [hcoord]
    have hprod : 0 < (Real.sqrt (2 * C.data.ν + ‖v‖ ^ 2) / Real.sqrt (2 * C.data.ν)) *
        (C.σ * negativeCoordinate (D.chart q hq).hk C.data.hkq C.data.u₀) :=
      mul_pos hα hσu
    rwa [show C.σ * ((Real.sqrt (2 * C.data.ν + ‖v‖ ^ 2) / Real.sqrt (2 * C.data.ν)) *
        negativeCoordinate (D.chart q hq).hk C.data.hkq C.data.u₀) =
        (Real.sqrt (2 * C.data.ν + ‖v‖ ^ 2) / Real.sqrt (2 * C.data.ν)) *
          (C.σ * negativeCoordinate (D.chart q hq).hk C.data.hkq C.data.u₀) by ring]
  -- 10. Actual ζ supplies strict positivity and the chosen radius bound.
  have hζY : nativeTransverseZeta F hq (g q - C.data.ν)
      ((D.chart p hp).χ (pChartTransition F hp hq (g p + C.data.γ) (g q - C.data.ν)
        C.data.ν C.data.u₀ v)) = v := by
    rw [hχY]
    exact hζ
  have hζpos : 0 < ‖nativeTransverseZeta F hq (g q - C.data.ν)
      ((D.chart p hp).χ (pChartTransition F hp hq (g p + C.data.γ) (g q - C.data.ν)
        C.data.ν C.data.u₀ v))‖ := by
    rw [hζY]
    exact norm_pos_iff.2 hv0
  have hζlt : ‖nativeTransverseZeta F hq (g q - C.data.ν)
      ((D.chart p hp).χ (pChartTransition F hp hq (g p + C.data.γ) (g q - C.data.ν)
        C.data.ν C.data.u₀ v))‖ < δ := by
    rw [hζY]
    exact hvδ
  -- 11. Apply the PUBLIC hdB to the actual Y v with all premises produced above.
  have hrm : morseNorm 5 (pChartTransition F hp hq (g p + C.data.γ) (g q - C.data.ν)
      C.data.ν C.data.u₀ v) ^ 2 < 3 * ε := by
    rw [hYsq]
    exact h2γ
  have hres := hdB (pChartTransition F hp hq (g p + C.data.γ) (g q - C.data.ν)
    C.data.ν C.data.u₀ v) hrm hytube hσ hζpos hζlt
  -- 12. C.e₁ is definitionally the same normalized original axis.
  have he₁ : C.e₁ = transitionAxis C.data.y₀ := by
    rw [C.e₁_eq]
    rfl
  rwa [he₁]

end Poincare4D.NativeRelativeCriticalSwap.NativeSheetDefectSignTargets
