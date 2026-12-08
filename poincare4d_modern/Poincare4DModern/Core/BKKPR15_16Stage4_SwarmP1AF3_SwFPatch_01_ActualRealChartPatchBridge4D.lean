/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFPatch_01A2_RealWallKobsClear4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFPatch_01A3_LocalThinAndClamp4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFPatch_01B1c_TwoWallFingerMap4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02A_ActualTwoFlankSourceCollars4D

/-!
# Path Alpha `V3B` Actual Real-Chart 2-Wall Finger Patch Bridge (`SwFPatch_01`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFPatch_01_ActualRealChartPatchBridge4D`)

Compact modular final-mile bridge uniting `SwFPatch_01A1/01A2/01A3`, `SwFPatch_01B1c`,
`Sub24Seal_06`, `SwCaseAAlt_05`, and `CdxSolUltra_02A`:

Given ANY `C : SmoothCap4D b` agreeing on an interior ball `ball c₀ r_s ⊂ OpenD2` (and `v : ClosedD2`)
with a pre-wall affine saucer in `SwCaseAAlt_05.swCaseAAltRealWallChart Qv l θ θ₀ e`
(for ANY corner `l`, ANY offset `|θ| ≤ 1/2`, `0 < |e| ≤ 1/8`, ANY `0 < ε_v ≤ 2 * δ` — ZERO
`hεv_small` assumption on the caller!), **`swFPatch_preWallSaucer_to_twoRealWallPatches_and_flanks`**
replaces `C` **100% source-locally inside `ball c₀ r_s`** (verbatim self-hit safe!) by `C' : SmoothCap4D b`
delivering ALL 8 endgame guarantees simultaneously:
1. verbatim exterior agreement `C'.disc.framing p = C.disc.framing p` for all `p.1 ∉ ball c₀ r_s`,
2. full `Z_avoid` clearance inside `ball c₀ r_s × ClosedD2`,
3. complete crossing deletion against `{r_u ≤ 1 ∧ w = 0 ∧ n₁ = 0}` inside `ball c₀ r_s`,
4. admissible `|θ_±| ≤ 3/4, 0 < |e_p| ≤ 1/4` and disjoint `P_± ⊂ ball c₀ r_s`,
5. **LITERAL POINTWISE `SwCaseAAlt_05` L535 / `SwRootWire_05` `hPatch_realChart`** on `P_+` & `P_-`,
6. **convex 1D wall-segment footprints** (`Convex ℝ`, automatic `hExit` via `SwRootWire_05`),
7. **full-`ClosedD2` `hOutside_full`** outside `P_+ ∪ P_-` on all of `ball c₀ r_s`,
8. **TWO mutually disjoint regular flank exit collars `A₀, A₁`** off `P_± ∪ v6StepDKbB Qv ∪ Z_avoid`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section RealWall2PatchBridge

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Step A: Builds the source-locally replaced cap `C'` inside `ball c₀ r_s`, establishing exact
inner/outer evaluations, exterior agreement (1), `Z_avoid` clearance (2), and crossing deletion (3). -/
private lemma swFPatch_preWall_buildCap
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {L : Set M} {b : FramedDiskBoundary M L} (C : SmoothCap4D b)
    (l : Qv.Q.S.κ) {θ θ₀ e s₀ δ a_w a_n σ₀ ε_v c_thin : ℝ}
    (hθ34 : |θ| ≤ 3 / 4) (he0 : e ≠ 0) (he4 : |e| ≤ 1 / 4)
    (hs0 : 0 < s₀) (hs4 : s₀ ≤ 1 / 4) (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (haw0 : 0 < a_w) (haw1 : a_w < 1) (han0 : 0 < a_n) (hans : a_n < s₀)
    (hσ : σ₀ = 1 ∨ σ₀ = -1) (hεv0 : 0 < ε_v) (hεv_pre : ε_v ≤ 2 * δ)
    (hct0 : 0 < c_thin) (hct_half : c_thin ≤ 1 / 2)
    {c₀ : Euc 2} {r_s : ℝ} (hrs0 : 0 < r_s) (hBall_open : Metric.closedBall c₀ r_s ⊆ OpenD2)
    (hSaucer : ∀ u ∈ Metric.ball c₀ r_s, ∀ v : ClosedD2,
      C.disc.extMap (euc2ProdToEuc4 (u, v.1)) =
        swCaseAAltRealWallChart Qv l θ θ₀ e
          (WithLp.toLp 2 ![1 - 4 * δ + ε_v * v.1 1, a_w * ((u - c₀) 0 / r_s),
            σ₀ * ε_v * v.1 0, a_n * ((u - c₀) 1 / r_s)]))
    {Z_avoid : Set M} (hL_sub : L ⊆ Z_avoid) (hBdy_sub : Set.range b.map ⊆ Z_avoid)
    (hBox_clear : ∀ z : Euc4,
      1 - 6 * δ ≤ z 0 → z 0 ≤ 1 + 3 * δ → |z 1| < 2 → |z 2| ≤ ε_v → |z 3| ≤ 3 * s₀ →
        swCaseAAltRealWallChart Qv l θ θ₀ e z ∉ Z_avoid)
    {S_f : Euc4 → Euc4} (hSf_cd : ContDiff ℝ ∞ S_f)
    (hSf_bij : ∀ ξ : ClosedD2, ∀ v : ClosedD2, Function.Bijective (fderiv ℝ S_f (handleToEuc4 (ξ, v))))
    (hSf_bdy : ∀ (ξ v : Euc 2), (3 / 4 : ℝ) ≤ ‖ξ‖ → ‖v‖ ≤ 5 / 4 →
      S_f (euc2ProdToEuc4 (ξ, v)) =
        WithLp.toLp 2 ![1 - 4 * δ + (c_thin * ε_v) * v 1, ((7 / 8 : ℝ) * a_w) * ξ 0,
          σ₀ * (c_thin * ε_v) * v 0, ((7 / 8 : ℝ) * a_n) * ξ 1])
    (hSf_box : ∀ ξ : ClosedD2, ∀ v : Euc 2, ‖v‖ ≤ 5 / 4 →
      1 - 5 * δ ≤ S_f (euc2ProdToEuc4 (ξ.1, v)) 0 ∧
      S_f (euc2ProdToEuc4 (ξ.1, v)) 0 ≤ 1 + 3 * δ ∧
      |S_f (euc2ProdToEuc4 (ξ.1, v)) 1| < 2 ∧
      |S_f (euc2ProdToEuc4 (ξ.1, v)) 2| ≤ (c_thin * ε_v) * ‖v‖ ∧
      |S_f (euc2ProdToEuc4 (ξ.1, v)) 3| ≤ 3 * s₀)
    (hSf_nohit : ∀ ξ : ClosedD2,
      ¬ (S_f (euc2ProdToEuc4 (ξ.1, 0)) 0 ≤ 1 ∧
         S_f (euc2ProdToEuc4 (ξ.1, 0)) 1 = 0 ∧
         S_f (euc2ProdToEuc4 (ξ.1, 0)) 3 = 0)) :
    let r_in := (7 / 8 : ℝ) * r_s
    let r_fix := (15 / 16 : ℝ) * r_s
    ∃ C' : SmoothCap4D b,
      (∀ (u : Euc 2) (v : ClosedD2), u ∈ Metric.ball c₀ r_in →
        C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) =
          swCaseAAltRealWallChart Qv l θ θ₀ e (S_f (euc2ProdToEuc4 (r_in⁻¹ • (u - c₀), v.1)))) ∧
      (∀ (u : Euc 2) (v : ClosedD2), u ∉ Metric.ball c₀ r_in →
        ∃ ρ_u : ℝ, c_thin ≤ ρ_u ∧ ρ_u ≤ 1 ∧ (r_fix ≤ ‖u - c₀‖ → ρ_u = 1) ∧
          C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) = C.disc.extMap (euc2ProdToEuc4 (u, ρ_u • v.1))) ∧
      (∀ p : StandardHandle, (p.1 : Euc 2) ∉ Metric.ball c₀ r_s → C'.disc.framing p = C.disc.framing p) ∧
      (∀ p : StandardHandle, (p.1 : Euc 2) ∈ Metric.ball c₀ r_s → C'.disc.framing p ∉ Z_avoid) ∧
      (∀ u : ClosedD2, u.1 ∈ Metric.ball c₀ r_s →
        ∀ z ∈ sub24Seal06WallBox, z 0 ≤ 1 → z 1 = 0 → z 3 = 0 →
          C'.disc.core u ≠ swCaseAAltRealWallChart Qv l θ θ₀ e z) := by
  intro r_in r_fix
  have hrin0 : 0 < r_in := by dsimp only [r_in]; positivity
  have hrin_fix : r_in < r_fix := by dsimp only [r_in, r_fix]; linarith
  have hrfix_s : r_fix < r_s := by dsimp only [r_fix]; linarith
  have hct1 : c_thin ≤ 1 := hct_half.trans (by norm_num)
  have hσ_abs : |σ₀| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨hFw_cd, hFw_bij, hFw_inj, _, _⟩ :=
    sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner_pw l hθ34 he0 he4
  have hBall_fix_open : Metric.closedBall c₀ r_fix ⊆ OpenD2 :=
    (Metric.closedBall_subset_closedBall hrfix_s.le).trans hBall_open
  have hBall_in_open : Metric.closedBall c₀ r_in ⊆ OpenD2 :=
    (Metric.closedBall_subset_closedBall hrin_fix.le).trans hBall_fix_open
  let C_thin : SmoothCap4D b := swFPatchLocalThinCap C hct0 hct1 hrin0 hrin_fix hBall_fix_open
  let C_clamp : SmoothCap4D b := swFPatchClampCap C_thin
  let clampR : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (r_in⁻¹ • (euc4FstCLM z - c₀), swFPatchClampV (euc4SndCLM z))
  let G_loc : Euc4 → M := fun z => swCaseAAltRealWallChart Qv l θ θ₀ e (S_f (clampR z))
  have hclR_cd : ContDiff ℝ ∞ clampR :=
    euc2ProdToEuc4CLM.contDiff.comp
      (((euc4FstCLM.contDiff.sub contDiff_const).const_smul r_in⁻¹).prodMk
        (swFPatchClampV_contDiff.comp euc4SndCLM.contDiff))
  have hSf_box_mem : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ Metric.ball c₀ r_in →
      S_f (clampR z) ∈ sub24Seal06WallBox := fun z hz => by
    have hξ_norm : ‖r_in⁻¹ • (euc4FstCLM z - c₀)‖ < 1 := by
      have hu : ‖euc4FstCLM z - c₀‖ < r_in := by
        change ‖(euc4ToEuc2Prod z).1 - c₀‖ < r_in; simpa [Metric.mem_ball, dist_eq_norm] using hz
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hrin0).le, inv_mul_lt_iff₀ hrin0, mul_one]; exact hu
    let ξD : ClosedD2 := ⟨r_in⁻¹ • (euc4FstCLM z - c₀), mem_closedBall_zero_iff.mpr hξ_norm.le⟩
    obtain ⟨h0lo, h0hi, h1lt, h2le, h3le⟩ := hSf_box ξD (swFPatchClampV (euc4SndCLM z)) (swFPatchClampV_norm_le _)
    have h2 : |S_f (clampR z) 2| ≤ (c_thin * ε_v) * (5 / 4) := h2le.trans (mul_le_mul_of_nonneg_left (swFPatchClampV_norm_le _) (by positivity))
    exact ⟨by linarith, by linarith, h1lt, by nlinarith, by linarith⟩
  have hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_loc
      {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ Metric.ball c₀ r_in} :=
    hFw_cd.comp (hSf_cd.comp hclR_cd).contMDiff.contMDiffOn fun z hz => hSf_box_mem z hz
  have hG_bij : ∀ p : StandardHandle, (p.1 : Euc 2) ∈ Metric.ball c₀ r_in →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (G_loc (handleToEuc4 p)) ∘ G_loc) (handleToEuc4 p)) := fun p hp => by
    let z := handleToEuc4 p
    have hz_in : (euc4ToEuc2Prod z).1 ∈ Metric.ball c₀ r_in := by
      simpa [z, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp
    have hclR_eq : clampR =ᶠ[𝓝 z] swFPatchRescaleBall c₀ r_in := by
      let U : Set Euc4 := {w : Euc4 | ‖euc4SndCLM w‖ ^ 2 < 17 / 16}
      have hzU : z ∈ U := by
        change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).2‖ ^ 2 < 17 / 16
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have h1 : ‖(p.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
        nlinarith [norm_nonneg (p.2 : Euc 2)]
      exact Filter.eventually_of_mem
        ((isOpen_lt ((euc4SndCLM.continuous.norm).pow 2) continuous_const).mem_nhds hzU) fun w hw => by
          dsimp only [clampR, swFPatchRescaleBall]; rw [swFPatchClampV_eq_self (le_of_lt hw)]
    have hGloc_eq : G_loc =ᶠ[𝓝 z] fun w =>
        swCaseAAltRealWallChart Qv l θ θ₀ e (S_f (swFPatchRescaleBall c₀ r_in w)) :=
      hclR_eq.fun_comp (swCaseAAltRealWallChart Qv l θ θ₀ e ∘ S_f)
    rw [hGloc_eq.self_of_nhds, (hGloc_eq.fun_comp (chartAt Euc4 _)).fderiv_eq]
    have hBox_z : S_f (swFPatchRescaleBall c₀ r_in z) ∈ sub24Seal06WallBox := by
      rw [← hclR_eq.self_of_nhds]; exact hSf_box_mem z hz_in
    have hD_Fw : DifferentiableAt ℝ
        (chartAt Euc4 (swCaseAAltRealWallChart Qv l θ θ₀ e (S_f (swFPatchRescaleBall c₀ r_in z))) ∘
          swCaseAAltRealWallChart Qv l θ θ₀ e) (S_f (swFPatchRescaleBall c₀ r_in z)) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (hFw_cd.contMDiffAt (sub24Seal06WallBox_isOpen.mem_nhds hBox_z)))).differentiableAt (by simp)
    have hD_Sf := hSf_cd.differentiable (by simp) (swFPatchRescaleBall c₀ r_in z)
    have hD_R := (swFPatchRescaleBall_contDiff c₀ r_in).differentiable (by simp) z
    change Function.Bijective
      (fderiv ℝ ((chartAt Euc4 (swCaseAAltRealWallChart Qv l θ θ₀ e (S_f (swFPatchRescaleBall c₀ r_in z))) ∘
        swCaseAAltRealWallChart Qv l θ θ₀ e) ∘ (S_f ∘ swFPatchRescaleBall c₀ r_in)) z)
    rw [fderiv_comp z hD_Fw (hD_Sf.comp z hD_R), fderiv_comp z hD_Sf hD_R]
    have hξ_norm : ‖r_in⁻¹ • (p.1.1 - c₀)‖ < 1 := by
      have hu : ‖p.1.1 - c₀‖ < r_in := by simpa [Metric.mem_ball, dist_eq_norm] using hp
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hrin0).le, inv_mul_lt_iff₀ hrin0, mul_one]; exact hu
    let ξD : ClosedD2 := ⟨r_in⁻¹ • (p.1.1 - c₀), mem_closedBall_zero_iff.mpr hξ_norm.le⟩
    have hRz : swFPatchRescaleBall c₀ r_in z = handleToEuc4 (ξD, p.2) := by
      simp [swFPatchRescaleBall, z, handleToEuc4, ξD, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
    exact (hFw_bij _ hBox_z).comp ((hRz ▸ hSf_bij ξD p.2).comp (swFPatchRescaleBall_bij_fderiv c₀ hrin0.ne' z))
  have hG_ann : ∀ z : Euc4, (3 / 4 : ℝ) * r_in < ‖(euc4ToEuc2Prod z).1 - c₀‖ →
      ‖(euc4ToEuc2Prod z).1 - c₀‖ < r_in → G_loc z = C_clamp.disc.extMap z := fun z hlo hhi => by
    let u := euc4FstCLM z
    let v_cl := swFPatchClampV (euc4SndCLM z)
    have hu_lt : ‖u - c₀‖ < r_in := hhi
    have hu_in : u ∈ Metric.ball c₀ r_s := by
      rw [Metric.mem_ball, dist_eq_norm]; exact hu_lt.trans (hrin_fix.trans hrfix_s)
    have hξ_ge : (3 / 4 : ℝ) ≤ ‖r_in⁻¹ • (u - c₀)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hrin0).le, le_inv_mul_iff₀ hrin0, mul_comm]; exact hlo.le
    have hρ_eq : c_thin + (1 - c_thin) *
        Real.smoothTransition ((‖u - c₀‖ ^ 2 - r_in ^ 2) / (r_fix ^ 2 - r_in ^ 2)) = c_thin := by
      have hden : 0 < r_fix ^ 2 - r_in ^ 2 := by nlinarith
      have hle : (‖u - c₀‖ ^ 2 - r_in ^ 2) / (r_fix ^ 2 - r_in ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (u - c₀)]) hden.le
      rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero, add_zero]
    let v_sc : ClosedD2 := ⟨c_thin • v_cl, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hct0.le]
      nlinarith [swFPatchClampV_norm_le (euc4SndCLM z)]⟩
    have hCclamp_eq : C_clamp.disc.extMap z = C.disc.extMap (euc2ProdToEuc4 (u, v_sc.1)) := by
      change C.disc.extMap (swFPatchLocalRadScale c₀ c_thin r_in r_fix (euc2ProdToEuc4 (u, v_cl))) = _
      simp [swFPatchLocalRadScale, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, hρ_eq, v_sc]
    rw [hCclamp_eq, hSaucer u hu_in v_sc]
    dsimp only [G_loc, clampR]
    change swCaseAAltRealWallChart Qv l θ θ₀ e (S_f (euc2ProdToEuc4 (r_in⁻¹ • (u - c₀), v_cl))) = _
    rw [hSf_bdy (r_in⁻¹ • (u - c₀)) v_cl hξ_ge (swFPatchClampV_norm_le _)]
    congr 1; ext i; fin_cases i
    · change 1 - 4 * δ + c_thin * ε_v * v_cl 1 = 1 - 4 * δ + ε_v * (c_thin * v_cl 1); ring
    · change 7 / 8 * a_w * (r_in⁻¹ * (u - c₀) 0) = a_w * ((u - c₀) 0 / r_s)
      dsimp only [r_in]; field_simp [hrs0.ne']
    · change σ₀ * (c_thin * ε_v) * v_cl 0 = σ₀ * ε_v * (c_thin * v_cl 0); ring
    · change 7 / 8 * a_n * (r_in⁻¹ * (u - c₀) 1) = a_n * ((u - c₀) 1 / r_s)
      dsimp only [r_in]; field_simp [hrs0.ne']
  have hG_Z : ∀ p : StandardHandle, (p.1 : Euc 2) ∈ Metric.ball c₀ r_in →
      G_loc (handleToEuc4 p) ∉ Z_avoid := fun p hp => by
    have hξ_norm : ‖r_in⁻¹ • (p.1.1 - c₀)‖ < 1 := by
      have hu : ‖p.1.1 - c₀‖ < r_in := by simpa [Metric.mem_ball, dist_eq_norm] using hp
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hrin0).le, inv_mul_lt_iff₀ hrin0, mul_one]; exact hu
    let ξD : ClosedD2 := ⟨r_in⁻¹ • (p.1.1 - c₀), mem_closedBall_zero_iff.mpr hξ_norm.le⟩
    have hv1 : ‖p.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
    have hcl_eq : clampR (handleToEuc4 p) = euc2ProdToEuc4 (ξD.1, p.2.1) := by
      dsimp only [clampR, handleToEuc4, ξD]
      change euc2ProdToEuc4 (r_in⁻¹ • ((euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 - c₀),
        swFPatchClampV (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4,
        swFPatchClampV_eq_self (by nlinarith [norm_nonneg p.2.1])]
    dsimp only [G_loc]; rw [hcl_eq]
    obtain ⟨h0lo, h0hi, h1lt, h2le, h3le⟩ := hSf_box ξD p.2.1 (hv1.trans (by norm_num))
    have h2 : |S_f (euc2ProdToEuc4 (ξD.1, p.2.1)) 2| ≤ c_thin * ε_v :=
      h2le.trans (mul_le_of_le_one_right (by positivity) hv1)
    exact hBox_clear _ (by linarith) h0hi h1lt (by nlinarith) h3le
  let C' : SmoothCap4D b :=
    swFPatch_cap_local_replace_map C_clamp (by linarith : (3 / 4 : ℝ) * r_in < r_in) hBall_in_open
      G_loc hG_cd hG_bij hG_ann (fun p hp hL => hG_Z p hp (hL_sub hL))
      (fun p hp hb => hG_Z p hp (hBdy_sub hb))
  have hC'_in : ∀ (u : Euc 2) (v : ClosedD2), u ∈ Metric.ball c₀ r_in →
      C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) =
        swCaseAAltRealWallChart Qv l θ θ₀ e (S_f (euc2ProdToEuc4 (r_in⁻¹ • (u - c₀), v.1))) := fun u v hu => by
    rw [swFPatch_cap_local_replace_map_in C_clamp (by linarith : (3 / 4 : ℝ) * r_in < r_in)
      hBall_in_open G_loc hG_cd hG_bij hG_ann (fun p hp hL => hG_Z p hp (hL_sub hL))
      (fun p hp hb => hG_Z p hp (hBdy_sub hb))
      (z := euc2ProdToEuc4 (u, v.1)) (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu)]
    dsimp only [G_loc, clampR]
    change swCaseAAltRealWallChart Qv l θ θ₀ e
      (S_f (euc2ProdToEuc4 (r_in⁻¹ • ((euc4ToEuc2Prod (euc2ProdToEuc4 (u, v.1))).1 - c₀),
        swFPatchClampV (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v.1))).2))) = _
    have hv1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,
      swFPatchClampV_eq_self (by nlinarith [norm_nonneg v.1])]
  have hC'_out_in : ∀ (u : Euc 2) (v : ClosedD2), u ∉ Metric.ball c₀ r_in →
      ∃ ρ_u : ℝ, c_thin ≤ ρ_u ∧ ρ_u ≤ 1 ∧ (r_fix ≤ ‖u - c₀‖ → ρ_u = 1) ∧
        C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) = C.disc.extMap (euc2ProdToEuc4 (u, ρ_u • v.1)) := by
    intro u v hu
    have h1 := swFPatch_cap_local_replace_map_out C_clamp (by linarith : (3 / 4 : ℝ) * r_in < r_in)
      hBall_in_open G_loc hG_cd hG_bij hG_ann (fun p hp hL => hG_Z p hp (hL_sub hL))
      (fun p hp hb => hG_Z p hp (hBdy_sub hb))
      (z := euc2ProdToEuc4 (u, v.1)) (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu)
    let ρ_u := c_thin + (1 - c_thin) *
      Real.smoothTransition ((‖u - c₀‖ ^ 2 - r_in ^ 2) / (r_fix ^ 2 - r_in ^ 2))
    have h0 := Real.smoothTransition.nonneg ((‖u - c₀‖ ^ 2 - r_in ^ 2) / (r_fix ^ 2 - r_in ^ 2))
    have h1t := Real.smoothTransition.le_one ((‖u - c₀‖ ^ 2 - r_in ^ 2) / (r_fix ^ 2 - r_in ^ 2))
    refine ⟨ρ_u, by nlinarith, by nlinarith, fun hfix => ?_, ?_⟩
    · have hden : 0 < r_fix ^ 2 - r_in ^ 2 := by nlinarith
      have hge : 1 ≤ (‖u - c₀‖ ^ 2 - r_in ^ 2) / (r_fix ^ 2 - r_in ^ 2) :=
        (one_le_div hden).mpr (by nlinarith [norm_nonneg (u - c₀)])
      dsimp only [ρ_u]; rw [Real.smoothTransition.one_of_one_le hge]; ring
    · rw [h1]
      have hv1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
      change C.disc.extMap (swFPatchLocalRadScale c₀ c_thin r_in r_fix
        (euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (u, v.1))).1,
          swFPatchClampV (euc4ToEuc2Prod (euc2ProdToEuc4 (u, v.1))).2))) = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4,
        swFPatchClampV_eq_self (by nlinarith [norm_nonneg v.1])]
      simp [swFPatchLocalRadScale, euc4FstCLM, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, ρ_u]
  refine ⟨C', hC'_in, hC'_out_in, ?_, ?_, ?_⟩
  · intro p hp
    have hout_in : (p.1 : Euc 2) ∉ Metric.ball c₀ r_in := fun h =>
      hp (Metric.ball_subset_ball (hrin_fix.le.trans hrfix_s.le) h)
    have hge_fix : r_fix ≤ ‖(p.1 : Euc 2) - c₀‖ := by
      have hge_s : r_s ≤ ‖(p.1 : Euc 2) - c₀‖ := by simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hp
      linarith
    obtain ⟨ρ_u, _, _, hρ1, hEq⟩ := hC'_out_in p.1.1 p.2 hout_in
    rw [← C'.disc.extMap_eq p, show handleToEuc4 p = euc2ProdToEuc4 (p.1.1, p.2.1) from rfl,
      hEq, hρ1 hge_fix, one_smul, ← show handleToEuc4 p = euc2ProdToEuc4 (p.1.1, p.2.1) from rfl,
      C.disc.extMap_eq p]
  · intro p hp
    rw [← C'.disc.extMap_eq p]
    by_cases hin : (p.1 : Euc 2) ∈ Metric.ball c₀ r_in
    · rw [swFPatch_cap_local_replace_map_in C_clamp (by linarith : (3 / 4 : ℝ) * r_in < r_in)
        hBall_in_open G_loc hG_cd hG_bij hG_ann (fun q hq hL => hG_Z q hq (hL_sub hL))
        (fun q hq hb => hG_Z q hq (hBdy_sub hb))
        (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hin)]
      exact hG_Z p hin
    · obtain ⟨ρ_u, hρlo, hρhi, _, hEq⟩ := hC'_out_in p.1.1 p.2 hin
      rw [show handleToEuc4 p = euc2ProdToEuc4 (p.1.1, p.2.1) from rfl, hEq]
      let v' : ClosedD2 := ⟨ρ_u • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hct0.le.trans hρlo)]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]⟩
      rw [hSaucer p.1.1 hp v']
      have hu_lt : ‖p.1.1 - c₀‖ < r_s := by simpa [Metric.mem_ball, dist_eq_norm] using hp
      have hu0 : |(p.1.1 - c₀) 0 / r_s| < 1 := by
        rw [abs_div, abs_of_pos hrs0, div_lt_one hrs0]
        exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.1 - c₀) (0 : Fin 2)).trans_lt hu_lt
      have hu1 : |(p.1.1 - c₀) 1 / r_s| < 1 := by
        rw [abs_div, abs_of_pos hrs0, div_lt_one hrs0]
        exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.1 - c₀) (1 : Fin 2)).trans_lt hu_lt
      have hv'0 : |v'.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v'.1 (0 : Fin 2)).trans
        (mem_closedBall_zero_iff.mp v'.2)
      have hv'1 : |v'.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v'.1 (1 : Fin 2)).trans
        (mem_closedBall_zero_iff.mp v'.2)
      exact hBox_clear _ (by change 1 - 6 * δ ≤ 1 - 4 * δ + ε_v * v'.1 1; nlinarith [(abs_le.mp hv'1).1])
        (by change 1 - 4 * δ + ε_v * v'.1 1 ≤ 1 + 3 * δ; nlinarith [(abs_le.mp hv'1).2])
        (by change |a_w * ((p.1.1 - c₀) 0 / r_s)| < 2; rw [abs_mul, abs_of_pos haw0]; nlinarith [abs_nonneg ((p.1.1 - c₀) 0 / r_s)])
        (by change |σ₀ * ε_v * v'.1 0| ≤ ε_v; rw [abs_mul, abs_mul, hσ_abs, one_mul, abs_of_pos hεv0]; nlinarith)
        (by change |a_n * ((p.1.1 - c₀) 1 / r_s)| ≤ 3 * s₀; rw [abs_mul, abs_of_pos han0]; nlinarith [abs_nonneg ((p.1.1 - c₀) 1 / r_s)])
  · intro u hu z hz hz0 hz1 hz3 hEq
    let v0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
    change C'.disc.framing (u, v0) = _ at hEq
    rw [← C'.disc.extMap_eq (u, v0)] at hEq
    by_cases hin : u.1 ∈ Metric.ball c₀ r_in
    · rw [show handleToEuc4 (u, v0) = euc2ProdToEuc4 (u.1, v0.1) from rfl, hC'_in u.1 v0 hin] at hEq
      have hξ_norm : ‖r_in⁻¹ • (u.1 - c₀)‖ < 1 := by
        have hlt : ‖u.1 - c₀‖ < r_in := by simpa [Metric.mem_ball, dist_eq_norm] using hin
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hrin0).le, inv_mul_lt_iff₀ hrin0, mul_one]; exact hlt
      let ξD : ClosedD2 := ⟨r_in⁻¹ • (u.1 - c₀), mem_closedBall_zero_iff.mpr hξ_norm.le⟩
      have hBox_u : S_f (euc2ProdToEuc4 (ξD.1, 0)) ∈ sub24Seal06WallBox := by
        obtain ⟨h0lo, h0hi, h1lt, h2le, h3le⟩ := hSf_box ξD 0 (by rw [norm_zero]; norm_num)
        rw [norm_zero, mul_zero] at h2le
        exact ⟨by linarith, by linarith, h1lt, by linarith, by linarith⟩
      have hz_eq := hFw_inj hBox_u hz hEq
      exact hSf_nohit ξD ⟨hz_eq ▸ hz0, hz_eq ▸ hz1, hz_eq ▸ hz3⟩
    · obtain ⟨ρ_u, _, _, _, hOut⟩ := hC'_out_in u.1 v0 hin
      rw [show handleToEuc4 (u, v0) = euc2ProdToEuc4 (u.1, v0.1) from rfl, hOut,
        show ρ_u • v0.1 = v0.1 by simp [v0], hSaucer u.1 hu v0] at hEq
      have hu_lt : ‖u.1 - c₀‖ < r_s := by simpa [Metric.mem_ball, dist_eq_norm] using hu
      have hu0 : |(u.1 - c₀) 0 / r_s| < 1 := by
        rw [abs_div, abs_of_pos hrs0, div_lt_one hrs0]
        exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u.1 - c₀) (0 : Fin 2)).trans_lt hu_lt
      have hu1 : |(u.1 - c₀) 1 / r_s| < 1 := by
        rw [abs_div, abs_of_pos hrs0, div_lt_one hrs0]
        exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u.1 - c₀) (1 : Fin 2)).trans_lt hu_lt
      have hBox_u : WithLp.toLp 2 ![1 - 4 * δ + ε_v * v0.1 1, a_w * ((u.1 - c₀) 0 / r_s),
          σ₀ * ε_v * v0.1 0, a_n * ((u.1 - c₀) 1 / r_s)] ∈ sub24Seal06WallBox :=
        ⟨by change 0 < 1 - 4 * δ + ε_v * 0; linarith, by change 1 - 4 * δ + ε_v * 0 < 3 / 2; linarith,
         by change |a_w * ((u.1 - c₀) 0 / r_s)| < 2; rw [abs_mul, abs_of_pos haw0]; nlinarith [abs_nonneg ((u.1 - c₀) 0 / r_s)],
         by change |σ₀ * ε_v * 0| < 3 / 2; norm_num,
         by change |a_n * ((u.1 - c₀) 1 / r_s)| < 3 / 2; rw [abs_mul, abs_of_pos han0]; nlinarith [abs_nonneg ((u.1 - c₀) 1 / r_s)]⟩
      have hz_eq := hFw_inj hBox_u hz hEq
      have h1z : a_w * ((u.1 - c₀) 0 / r_s) = 0 := by
        have := congrArg (fun w : Euc4 => w 1) hz_eq; simpa [hz1] using this
      have h3z : a_n * ((u.1 - c₀) 1 / r_s) = 0 := by
        have := congrArg (fun w : Euc4 => w 3) hz_eq; simpa [hz3] using this
      have hu_eq : u.1 - c₀ = 0 := by
        ext i; fin_cases i
        · exact (div_eq_zero_iff.mp ((mul_eq_zero.mp h1z).resolve_left haw0.ne')).resolve_right hrs0.ne'
        · exact (div_eq_zero_iff.mp ((mul_eq_zero.mp h3z).resolve_left han0.ne')).resolve_right hrs0.ne'
      have hge_in : r_in ≤ ‖u.1 - c₀‖ := by simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hin
      rw [hu_eq, norm_zero] at hge_in; linarith

/-- Step B: Builds the TWO mutually disjoint full-framed regular flank exit collars `A₀, A₁` inside
the `r = 1 + 2*δ` plateau strictly off `P_± ∪ v6StepDKbB Qv ∪ Z_avoid`. -/
private lemma swFPatch_preWall_twoFlanks
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {L : Set M} {b : FramedDiskBoundary M L} (C' : SmoothCap4D b)
    (l : Qv.Q.S.κ) {θ θ₀ e s₀ δ : ℝ}
    (hθ34 : |θ| ≤ 3 / 4) (he0 : e ≠ 0) (he4 : |e| ≤ 1 / 4)
    (hs0 : 0 < s₀) (hs4 : s₀ ≤ 1 / 4) (hδ0 : 0 < δ) (hδs : δ < s₀ / 64)
    {c₀ : Euc 2} {r_s : ℝ} (hrs0 : 0 < r_s) (hBall_open : Metric.closedBall c₀ r_s ⊆ OpenD2)
    {Z_avoid : Set M} (hZ_cl : IsClosed Z_avoid)
    (hZ_ball : ∀ p : StandardHandle, (p.1 : Euc 2) ∈ Metric.ball c₀ r_s → C'.disc.framing p ∉ Z_avoid)
    (hPlat_core : ∀ w : ClosedD2, w.1 ∈ Metric.ball c₀ ((7 / 8 : ℝ) * r_s) →
      let r_in := (7 / 8 : ℝ) * r_s
      let r₀ := δ / (16 * s₀)
      let ξ := r_in⁻¹ • (w.1 - c₀)
      |ξ 0| ≤ 3 * r₀ / 4 → |ξ 1| ≤ 1 / 16 →
        C'.disc.core w = swCaseAAltRealWallChart Qv l θ θ₀ e
          (WithLp.toLp 2 ![1 + 2 * δ, (3 / (2 * r₀)) * ξ 0, 0, 8 * s₀ * ξ 1])) :
    let r_in := (7 / 8 : ℝ) * r_s
    let r₀ := δ / (16 * s₀)
    let r_p := (3 * r₀ / 4) * r_in
    let c_pos : Euc 2 := c₀ + WithLp.toLp 2 ![(0 : ℝ), r_in / 8]
    let c_neg : Euc 2 := c₀ + WithLp.toLp 2 ![(0 : ℝ), -(r_in / 8)]
    ∃ (q₀ q₁ : ℝ) (A₀ A₁ : Cdx25B2RegularAnnulus M),
      0 < q₀ ∧ q₀ ≤ 1 / 2 ∧ 0 < q₁ ∧ q₁ ≤ 1 / 2 ∧
      let u_f0 : Euc 2 := c₀ + WithLp.toLp 2 ![(0 : ℝ), r_in / 32]
      let u_f1 : Euc 2 := c₀ + WithLp.toLp 2 ![(0 : ℝ), -(r_in / 32)]
      let d_f : ℝ := r_p / 4
      A₀.F = C'.disc.extMap ∘ affDisc4D u_f0 d_f ∘ scaleV4D q₀ ∧
      A₁.F = C'.disc.extMap ∘ affDisc4D u_f1 d_f ∘ scaleV4D q₁ ∧
      Disjoint (Metric.closedBall u_f0 ((3 / 2) * d_f) ∪ Metric.closedBall u_f1 ((3 / 2) * d_f))
        (Metric.closedBall c_pos r_p ∪ Metric.closedBall c_neg r_p) ∧
      Metric.closedBall u_f0 ((3 / 2) * d_f) ∪ Metric.closedBall u_f1 ((3 / 2) * d_f) ⊆ Metric.ball c₀ r_s ∧
      Disjoint (A₀.F '' cdx25B_annulus) (A₁.F '' cdx25B_annulus) ∧
      Disjoint (A₀.F '' cdx25B_annulus ∪ A₁.F '' cdx25B_annulus) (v6StepDKbB Qv ∪ Z_avoid) := by
  intro r_in r₀ r_p c_pos c_neg
  have hrin0 : 0 < r_in := by dsimp only [r_in]; positivity
  have hr₀_pos : 0 < r₀ := div_pos hδ0 (by linarith)
  have hr₀_lt : r₀ < 1 / 512 := by dsimp only [r₀]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hrp_pos : 0 < r_p := by dsimp only [r_p]; positivity
  obtain ⟨_, _, hFw_inj, _, hFw_mem⟩ :=
    sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner_pw l hθ34 he0 he4
  let u_f0 : Euc 2 := c₀ + WithLp.toLp 2 ![(0 : ℝ), r_in / 32]
  let u_f1 : Euc 2 := c₀ + WithLp.toLp 2 ![(0 : ℝ), -(r_in / 32)]
  let d_f : ℝ := r_p / 4
  have hdf0 : 0 < d_f := by dsimp only [d_f]; positivity
  have hc₀_lt1 : ‖c₀‖ + r_s < 1 := swFPatch_norm_add_lt_one_of_closedBall_sub_openD2 hrs0 hBall_open
  have huf0_n : ‖u_f0 - c₀‖ = r_in / 32 := by
    have hEq : u_f0 - c₀ = WithLp.toLp 2 ![(0 : ℝ), r_in / 32] := by dsimp only [u_f0]; simp
    rw [hEq]
    have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), r_in / 32] : Euc 2)‖ ^ 2 = (r_in / 32) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), r_in / 32] : Euc 2)]
  have huf1_n : ‖u_f1 - c₀‖ = r_in / 32 := by
    have hEq : u_f1 - c₀ = WithLp.toLp 2 ![(0 : ℝ), -(r_in / 32)] := by dsimp only [u_f1]; simp
    rw [hEq]
    have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), -(r_in / 32)] : Euc 2)‖ ^ 2 = (r_in / 32) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), -(r_in / 32)] : Euc 2)]
  have hU_lt : ‖u_f0‖ + (3 / 2) * d_f < 1 := by
    have htri : ‖u_f0‖ ≤ ‖c₀‖ + ‖u_f0 - c₀‖ := by simpa [add_sub_cancel] using norm_add_le c₀ (u_f0 - c₀)
    dsimp only [d_f, r_p, r_in] at *; nlinarith
  have hV_lt : ‖u_f1‖ + (3 / 2) * d_f < 1 := by
    have htri : ‖u_f1‖ ≤ ‖c₀‖ + ‖u_f1 - c₀‖ := by simpa [add_sub_cancel] using norm_add_le c₀ (u_f1 - c₀)
    dsimp only [d_f, r_p, r_in] at *; nlinarith
  have hBand_sub_in : Metric.closedBall u_f0 ((3 / 2) * d_f) ∪ Metric.closedBall u_f1 ((3 / 2) * d_f) ⊆
      Metric.ball c₀ r_in := by
    rintro w (hw | hw) <;> rw [Metric.mem_closedBall, dist_eq_norm] at hw <;> rw [Metric.mem_ball, dist_eq_norm]
    · have htri : ‖w - c₀‖ ≤ ‖w - u_f0‖ + ‖u_f0 - c₀‖ := by simpa [sub_add_sub_cancel] using norm_add_le (w - u_f0) (u_f0 - c₀)
      dsimp only [d_f, r_p] at hw; nlinarith
    · have htri : ‖w - c₀‖ ≤ ‖w - u_f1‖ + ‖u_f1 - c₀‖ := by simpa [sub_add_sub_cancel] using norm_add_le (w - u_f1) (u_f1 - c₀)
      dsimp only [d_f, r_p] at hw; nlinarith
  have hBand_disj_P : Disjoint (Metric.closedBall u_f0 ((3 / 2) * d_f) ∪ Metric.closedBall u_f1 ((3 / 2) * d_f))
      (Metric.closedBall c_pos r_p ∪ Metric.closedBall c_neg r_p) := by
    rw [Set.disjoint_left]
    rintro w (hw | hw) (hp | hp) <;> rw [Metric.mem_closedBall, dist_eq_norm] at hw hp
    · have h1 : |w 1 - (c₀ 1 + r_in / 32)| ≤ (3 / 2) * d_f :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (w - u_f0) (1 : Fin 2)).trans hw
      have h2 : |w 1 - (c₀ 1 + r_in / 8)| ≤ r_p :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (w - c_pos) (1 : Fin 2)).trans hp
      dsimp only [d_f, r_p] at h1 h2; nlinarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
    · have h1 : |w 1 - (c₀ 1 + r_in / 32)| ≤ (3 / 2) * d_f :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (w - u_f0) (1 : Fin 2)).trans hw
      have h2 : |w 1 - (c₀ 1 - r_in / 8)| ≤ r_p := by
        rw [show w 1 - (c₀ 1 - r_in / 8) = (w - c_neg) 1 by change _ = w 1 - (c₀ 1 + -(r_in / 8)); ring]
        exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (w - c_neg) (1 : Fin 2)).trans hp
      dsimp only [d_f, r_p] at h1 h2; nlinarith [(abs_le.mp h1).1, (abs_le.mp h2).2]
    · have h1 : |w 1 - (c₀ 1 - r_in / 32)| ≤ (3 / 2) * d_f := by
        rw [show w 1 - (c₀ 1 - r_in / 32) = (w - u_f1) 1 by change _ = w 1 - (c₀ 1 + -(r_in / 32)); ring]
        exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (w - u_f1) (1 : Fin 2)).trans hw
      have h2 : |w 1 - (c₀ 1 + r_in / 8)| ≤ r_p :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (w - c_pos) (1 : Fin 2)).trans hp
      dsimp only [d_f, r_p] at h1 h2; nlinarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
    · have h1 : |w 1 - (c₀ 1 - r_in / 32)| ≤ (3 / 2) * d_f := by
        rw [show w 1 - (c₀ 1 - r_in / 32) = (w - u_f1) 1 by change _ = w 1 - (c₀ 1 + -(r_in / 32)); ring]
        exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (w - u_f1) (1 : Fin 2)).trans hw
      have h2 : |w 1 - (c₀ 1 - r_in / 8)| ≤ r_p := by
        rw [show w 1 - (c₀ 1 - r_in / 8) = (w - c_neg) 1 by change _ = w 1 - (c₀ 1 + -(r_in / 8)); ring]
        exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (w - c_neg) (1 : Fin 2)).trans hp
      dsimp only [d_f, r_p] at h1 h2; nlinarith [(abs_le.mp h1).1, (abs_le.mp h2).2]
  have hSep : Disjoint (cdxSolUltra_sourceBand u_f0 d_f) (cdxSolUltra_sourceBand u_f1 d_f) := by
    rw [Set.disjoint_left]; intro w hw0 hw1
    have h1 : |w.1 1 - (c₀ 1 + r_in / 32)| ≤ (3 / 2) * d_f :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (w.1 - u_f0) (1 : Fin 2)).trans hw0.2
    have h2 : |w.1 1 - (c₀ 1 - r_in / 32)| ≤ (3 / 2) * d_f := by
      rw [show w.1 1 - (c₀ 1 - r_in / 32) = (w.1 - u_f1) 1 by change _ = w.1 1 - (c₀ 1 + -(r_in / 32)); ring]
      exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (w.1 - u_f1) (1 : Fin 2)).trans hw1.2
    dsimp only [d_f, r_p] at h1 h2; nlinarith [(abs_le.mp h1).1, (abs_le.mp h2).2]
  have hPlat_eval : ∀ w ∈ cdxSolUltra_sourceBand u_f0 d_f ∪ cdxSolUltra_sourceBand u_f1 d_f,
      let ξ := r_in⁻¹ • (w.1 - c₀)
      |ξ 0| ≤ 3 * r₀ / 4 ∧ |ξ 1| ≤ 1 / 16 ∧
      C'.disc.core w = swCaseAAltRealWallChart Qv l θ θ₀ e
        (WithLp.toLp 2 ![1 + 2 * δ, (3 / (2 * r₀)) * ξ 0, 0, 8 * s₀ * ξ 1]) := by
    intro w hw
    have hwin : w.1 ∈ Metric.ball c₀ r_in := hBand_sub_in (by
      rcases hw with hw | hw
      · exact Or.inl (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hw.2))
      · exact Or.inr (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hw.2)))
    have hξ0 : |(r_in⁻¹ • (w.1 - c₀)) 0| ≤ 3 * r₀ / 4 := by
      change |r_in⁻¹ * (w.1 0 - c₀ 0)| ≤ 3 * r₀ / 4
      rw [abs_mul, abs_of_pos (inv_pos.mpr hrin0), inv_mul_le_iff₀ hrin0]
      rcases hw with hw | hw
      · have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (w.1 - u_f0) (0 : Fin 2)).trans hw.2
        have h0 : |w.1 0 - c₀ 0| ≤ (3 / 2) * d_f := by simpa [u_f0] using h
        dsimp only [d_f, r_p] at h0; nlinarith
      · have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (w.1 - u_f1) (0 : Fin 2)).trans hw.2
        have h0 : |w.1 0 - c₀ 0| ≤ (3 / 2) * d_f := by simpa [u_f1] using h
        dsimp only [d_f, r_p] at h0; nlinarith
    have hξ1 : |(r_in⁻¹ • (w.1 - c₀)) 1| ≤ 1 / 16 := by
      change |r_in⁻¹ * (w.1 1 - c₀ 1)| ≤ 1 / 16
      rw [abs_mul, abs_of_pos (inv_pos.mpr hrin0), inv_mul_le_iff₀ hrin0]
      rcases hw with hw | hw
      · have h1 : |w.1 1 - (c₀ 1 + r_in / 32)| ≤ (3 / 2) * d_f :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (w.1 - u_f0) (1 : Fin 2)).trans hw.2
        dsimp only [d_f, r_p] at h1
        rw [abs_le]; constructor <;> nlinarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
      · have h1 : |w.1 1 - (c₀ 1 - r_in / 32)| ≤ (3 / 2) * d_f := by
          rw [show w.1 1 - (c₀ 1 - r_in / 32) = (w.1 - u_f1) 1 by change _ = w.1 1 - (c₀ 1 + -(r_in / 32)); ring]
          exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (w.1 - u_f1) (1 : Fin 2)).trans hw.2
        dsimp only [d_f, r_p] at h1
        rw [abs_le]; constructor <;> nlinarith [(abs_le.mp h1).1, (abs_le.mp h1).2]
    exact ⟨hξ0, hξ1, hPlat_core w hwin hξ0 hξ1⟩
  have hInj : Set.InjOn C'.disc.core (cdxSolUltra_sourceBand u_f0 d_f ∪ cdxSolUltra_sourceBand u_f1 d_f) := by
    intro w₁ hw₁ w₂ hw₂ hEq
    obtain ⟨h1x, h1y, h1c⟩ := hPlat_eval w₁ hw₁
    obtain ⟨h2x, h2y, h2c⟩ := hPlat_eval w₂ hw₂
    rw [h1c, h2c] at hEq
    have hbox (w : ClosedD2) (hx : |(r_in⁻¹ • (w.1 - c₀)) 0| ≤ 3 * r₀ / 4)
        (hy : |(r_in⁻¹ • (w.1 - c₀)) 1| ≤ 1 / 16) :
        WithLp.toLp 2 ![1 + 2 * δ, (3 / (2 * r₀)) * (r_in⁻¹ • (w.1 - c₀)) 0,
          0, 8 * s₀ * (r_in⁻¹ • (w.1 - c₀)) 1] ∈ sub24Seal06WallBox := by
      refine ⟨by change 0 < 1 + 2 * δ; linarith, by change 1 + 2 * δ < 3 / 2; linarith,
        ?_, by change |(0 : ℝ)| < 3 / 2; norm_num, ?_⟩
      · change |(3 / (2 * r₀)) * (r_in⁻¹ • (w.1 - c₀)) 0| < 2
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 / (2 * r₀))]
        have hmul := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 3 / (2 * r₀))
        have heq98 : (3 / (2 * r₀)) * (3 * r₀ / 4) = 9 / 8 := by field_simp [hr₀_pos.ne']; ring
        linarith
      · change |8 * s₀ * (r_in⁻¹ • (w.1 - c₀)) 1| < 3 / 2
        rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 8 * s₀)]; nlinarith
    have hzEq := hFw_inj (hbox w₁ h1x h1y) (hbox w₂ h2x h2y) hEq
    have h0eq : (3 / (2 * r₀)) * (r_in⁻¹ * (w₁.1 0 - c₀ 0)) =
        (3 / (2 * r₀)) * (r_in⁻¹ * (w₂.1 0 - c₀ 0)) := congrArg (fun z : Euc4 => z 1) hzEq
    have h1eq : 8 * s₀ * (r_in⁻¹ * (w₁.1 1 - c₀ 1)) =
        8 * s₀ * (r_in⁻¹ * (w₂.1 1 - c₀ 1)) := congrArg (fun z : Euc4 => z 3) hzEq
    apply Subtype.ext; ext i; fin_cases i
    · have h := mul_left_cancel₀ (inv_pos.mpr hrin0).ne'
        (mul_left_cancel₀ (by positivity : (3 / (2 * r₀) : ℝ) ≠ 0) h0eq)
      change w₁.1 0 = w₂.1 0; linarith
    · have h := mul_left_cancel₀ (inv_pos.mpr hrin0).ne'
        (mul_left_cancel₀ (by linarith : (8 * s₀ : ℝ) ≠ 0) h1eq)
      change w₁.1 1 = w₂.1 1; linarith
  have hClear : ∀ w ∈ cdxSolUltra_sourceBand u_f0 d_f ∪ cdxSolUltra_sourceBand u_f1 d_f,
      C'.disc.core w ∉ v6StepDKbB Qv ∪ Z_avoid := by
    intro w hw; rintro (hKbB | hZ)
    · obtain ⟨hx, hy, hc⟩ := hPlat_eval w hw
      rw [hc] at hKbB
      have hn_mem : (WithLp.toLp 2 ![(0 : ℝ), 8 * s₀ * (r_in⁻¹ • (w.1 - c₀)) 1] : Euc 2) ∈
          Metric.closedBall (0 : Euc 2) 1 := by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), 8 * s₀ * (r_in⁻¹ • (w.1 - c₀)) 1] : Euc 2)‖ ^ 2 =
            (8 * s₀ * (r_in⁻¹ • (w.1 - c₀)) 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
        have habs : |8 * s₀ * (r_in⁻¹ • (w.1 - c₀)) 1| ≤ 1 / 8 := by
          rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 8 * s₀)]; nlinarith
        have h2 : (8 * s₀ * (r_in⁻¹ • (w.1 - c₀)) 1) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (8 * s₀ * (r_in⁻¹ • (w.1 - c₀)) 1)]
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), 8 * s₀ * (r_in⁻¹ • (w.1 - c₀)) 1] : Euc 2)]
      let n : ClosedD2 := ⟨WithLp.toLp 2 ![(0 : ℝ), 8 * s₀ * (r_in⁻¹ • (w.1 - c₀)) 1], hn_mem⟩
      have hw_le2 : |(3 / (2 * r₀)) * (r_in⁻¹ • (w.1 - c₀)) 0| ≤ 2 := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 / (2 * r₀))]
        have hmul := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 3 / (2 * r₀))
        have heq98 : (3 / (2 * r₀)) * (3 * r₀ / 4) = 9 / 8 := by field_simp [hr₀_pos.ne']; ring
        linarith
      obtain ⟨h1eq, _⟩ := (hFw_mem (1 + 2 * δ) ((3 / (2 * r₀)) * (r_in⁻¹ • (w.1 - c₀)) 0) n
        (by linarith) (by linarith) hw_le2).mp hKbB
      linarith
    · have hws : w.1 ∈ Metric.ball c₀ r_s :=
        Metric.ball_subset_ball (by dsimp only [r_in]; linarith) (hBand_sub_in (by
          rcases hw with hw | hw
          · exact Or.inl (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hw.2))
          · exact Or.inr (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hw.2))))
      exact hZ_ball (w, ⟨0, mem_closedBall_self zero_le_one⟩) hws hZ
  obtain ⟨q₀, q₁, A₀, A₁, hq₀, hq₀', hq₁, hq₁', hF₀, hF₁, _, hDisjZ, hDisjA⟩ :=
    cdxSolUltra_twoFlank_sourceCollars C' u_f0 u_f1 hdf0 hU_lt hV_lt hSep hInj
      ((bdyV2_v6StepDKbB_isClosed Qv).union hZ_cl) hClear
  exact ⟨q₀, q₁, A₀, A₁, hq₀, hq₀', hq₁, hq₁', hF₀, hF₁, hBand_disj_P,
    hBand_sub_in.trans (Metric.ball_subset_ball (by dsimp only [r_in]; linarith)), hDisjA, hDisjZ⟩

/-- Step C: Full-`ClosedD2` `hOutside_full` on `ball c₀ r_s \ (P_+ ∪ P_-)`. -/
private lemma swFPatch_preWall_outsideWall
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {L : Set M} {b : FramedDiskBoundary M L} (C C' : SmoothCap4D b)
    (l : Qv.Q.S.κ) {θ θ₀ e s₀ δ a_w a_n σ₀ ε_v c_thin ε_eff : ℝ}
    (hθ34 : |θ| ≤ 3 / 4) (he0 : e ≠ 0) (he4 : |e| ≤ 1 / 4)
    (hs0 : 0 < s₀) (hs4 : s₀ ≤ 1 / 4) (hδ0 : 0 < δ) (hδ20 : δ ≤ 1 / 20)
    (haw0 : 0 < a_w) (haw1 : a_w < 1) (han0 : 0 < a_n) (hans : a_n < s₀)
    (hσ : σ₀ = 1 ∨ σ₀ = -1) (hεv0 : 0 < ε_v) (hεv_pre : ε_v ≤ 2 * δ)
    (hct0 : 0 < c_thin) (hεeff_δ4 : ε_eff ≤ δ / 4)
    {c₀ : Euc 2} {r_s : ℝ} (hrs0 : 0 < r_s)
    (hSaucer : ∀ u ∈ Metric.ball c₀ r_s, ∀ v : ClosedD2,
      C.disc.extMap (euc2ProdToEuc4 (u, v.1)) =
        swCaseAAltRealWallChart Qv l θ θ₀ e
          (WithLp.toLp 2 ![1 - 4 * δ + ε_v * v.1 1, a_w * ((u - c₀) 0 / r_s),
            σ₀ * ε_v * v.1 0, a_n * ((u - c₀) 1 / r_s)]))
    {S_f : Euc4 → Euc4}
    (hSf_box : ∀ ξ : ClosedD2, ∀ v : Euc 2, ‖v‖ ≤ 5 / 4 →
      1 - 5 * δ ≤ S_f (euc2ProdToEuc4 (ξ.1, v)) 0 ∧
      S_f (euc2ProdToEuc4 (ξ.1, v)) 0 ≤ 1 + 3 * δ ∧
      |S_f (euc2ProdToEuc4 (ξ.1, v)) 1| < 2 ∧
      |S_f (euc2ProdToEuc4 (ξ.1, v)) 2| ≤ ε_eff * ‖v‖ ∧
      |S_f (euc2ProdToEuc4 (ξ.1, v)) 3| ≤ 3 * s₀)
    (hSf_out : ∀ ξ : ClosedD2,
      ξ.1 ∉ Metric.closedBall (WithLp.toLp 2 ![(0 : ℝ), 1 / 8]) (3 * (δ / (16 * s₀)) / 4) →
      ξ.1 ∉ Metric.closedBall (WithLp.toLp 2 ![(0 : ℝ), -(1 / 8)]) (3 * (δ / (16 * s₀)) / 4) →
      ∀ v : ClosedD2, S_f (handleToEuc4 (ξ, v)) 0 = 1 → 1 < |S_f (handleToEuc4 (ξ, v)) 1|)
    (hC'_in : ∀ (u : Euc 2) (v : ClosedD2), u ∈ Metric.ball c₀ ((7 / 8 : ℝ) * r_s) →
      C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) =
        swCaseAAltRealWallChart Qv l θ θ₀ e (S_f (euc2ProdToEuc4 (((7 / 8 : ℝ) * r_s)⁻¹ • (u - c₀), v.1))))
    (hC'_out_in : ∀ (u : Euc 2) (v : ClosedD2), u ∉ Metric.ball c₀ ((7 / 8 : ℝ) * r_s) →
      ∃ ρ_u : ℝ, c_thin ≤ ρ_u ∧ ρ_u ≤ 1 ∧ ((15 / 16 : ℝ) * r_s ≤ ‖u - c₀‖ → ρ_u = 1) ∧
        C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) = C.disc.extMap (euc2ProdToEuc4 (u, ρ_u • v.1))) :
    let r_in := (7 / 8 : ℝ) * r_s
    let r₀ := δ / (16 * s₀)
    let r_p := (3 * r₀ / 4) * r_in
    let c_pos : Euc 2 := c₀ + WithLp.toLp 2 ![(0 : ℝ), r_in / 8]
    let c_neg : Euc 2 := c₀ + WithLp.toLp 2 ![(0 : ℝ), -(r_in / 8)]
    ∀ u ∈ Metric.ball c₀ r_s, u ∉ Metric.closedBall c_pos r_p → u ∉ Metric.closedBall c_neg r_p →
      ∀ v : ClosedD2, C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv := by
  intro r_in r₀ r_p c_pos c_neg u hu hup hun v hmem
  have hrin0 : 0 < r_in := by dsimp only [r_in]; positivity
  have hσ_abs : |σ₀| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨_, _, _, _, hFw_mem⟩ :=
    sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner_pw l hθ34 he0 he4
  by_cases hin : u ∈ Metric.ball c₀ r_in
  · rw [hC'_in u v hin] at hmem
    have hξ_norm : ‖r_in⁻¹ • (u - c₀)‖ < 1 := by
      have hlt : ‖u - c₀‖ < r_in := by simpa [Metric.mem_ball, dist_eq_norm] using hin
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hrin0).le, inv_mul_lt_iff₀ hrin0, mul_one]; exact hlt
    let ξD : ClosedD2 := ⟨r_in⁻¹ • (u - c₀), mem_closedBall_zero_iff.mpr hξ_norm.le⟩
    have hξ_np : ξD.1 ∉ Metric.closedBall (WithLp.toLp 2 ![(0 : ℝ), 1 / 8]) (3 * r₀ / 4) := fun h => hup (by
      rw [Metric.mem_closedBall, dist_eq_norm] at h ⊢
      have hsub : r_in⁻¹ • (u - c₀) - WithLp.toLp 2 ![(0 : ℝ), 1 / 8] = r_in⁻¹ • (u - c_pos) := by
        ext i; fin_cases i
        · change r_in⁻¹ * (u 0 - c₀ 0) - 0 = r_in⁻¹ * (u 0 - (c₀ 0 + 0)); ring
        · change r_in⁻¹ * (u 1 - c₀ 1) - 1 / 8 = r_in⁻¹ * (u 1 - (c₀ 1 + r_in / 8)); field_simp [hrin0.ne']; ring
      change ‖r_in⁻¹ • (u - c₀) - WithLp.toLp 2 ![(0 : ℝ), 1 / 8]‖ ≤ 3 * r₀ / 4 at h
      rw [hsub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hrin0).le, inv_mul_le_iff₀ hrin0] at h
      dsimp only [r_p]; linarith)
    have hξ_nn : ξD.1 ∉ Metric.closedBall (WithLp.toLp 2 ![(0 : ℝ), -(1 / 8)]) (3 * r₀ / 4) := fun h => hun (by
      rw [Metric.mem_closedBall, dist_eq_norm] at h ⊢
      have hsub : r_in⁻¹ • (u - c₀) - WithLp.toLp 2 ![(0 : ℝ), -(1 / 8)] = r_in⁻¹ • (u - c_neg) := by
        ext i; fin_cases i
        · change r_in⁻¹ * (u 0 - c₀ 0) - 0 = r_in⁻¹ * (u 0 - (c₀ 0 + 0)); ring
        · change r_in⁻¹ * (u 1 - c₀ 1) - -(1 / 8) = r_in⁻¹ * (u 1 - (c₀ 1 + -(r_in / 8))); field_simp [hrin0.ne']; ring
      change ‖r_in⁻¹ • (u - c₀) - WithLp.toLp 2 ![(0 : ℝ), -(1 / 8)]‖ ≤ 3 * r₀ / 4 at h
      rw [hsub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hrin0).le, inv_mul_le_iff₀ hrin0] at h
      dsimp only [r_p]; linarith)
    let z := S_f (euc2ProdToEuc4 (ξD.1, v.1))
    have hv1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    obtain ⟨h0lo, h0hi, h1lt, h2le, h3le⟩ := hSf_box ξD v.1 (hv1.trans (by norm_num))
    have hn_mem : (WithLp.toLp 2 ![z 2, z 3] : Euc 2) ∈ Metric.closedBall (0 : Euc 2) 1 := by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖(WithLp.toLp 2 ![z 2, z 3] : Euc 2)‖ ^ 2 = z 2 ^ 2 + z 3 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hz2a : |z 2| ≤ 1 / 16 := h2le.trans (by nlinarith [norm_nonneg v.1])
      have hz2 : z 2 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 2)]
      have hz3 : z 3 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 3)]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![z 2, z 3] : Euc 2)]
    let n : ClosedD2 := ⟨WithLp.toLp 2 ![z 2, z 3], hn_mem⟩
    have hzEq : z = WithLp.toLp 2 ![z 0, z 1, n.1 0, n.1 1] := by ext i; fin_cases i <;> rfl
    have hmem' : swCaseAAltRealWallChart Qv l θ θ₀ e (WithLp.toLp 2 ![z 0, z 1, n.1 0, n.1 1]) ∈ v6StepDKbB Qv := by
      rwa [← hzEq]
    obtain ⟨hz0_1, hzw⟩ := (hFw_mem (z 0) (z 1) n (by linarith) (by linarith) h1lt.le).mp hmem'
    have hgt1 : 1 < |z 1| := hSf_out ξD hξ_np hξ_nn v hz0_1
    have hsq_gt : 1 < z 1 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1)]
    nlinarith [sq_nonneg (Real.sin θ)]
  · obtain ⟨ρ_u, hρlo, hρhi, _, hOut⟩ := hC'_out_in u v hin
    rw [hOut] at hmem
    let v' : ClosedD2 := ⟨ρ_u • v.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hct0.le.trans hρlo)]
      nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1]⟩
    rw [hSaucer u hu v'] at hmem
    have hu_lt : ‖u - c₀‖ < r_s := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    have hu0 : |(u - c₀) 0 / r_s| < 1 := by
      rw [abs_div, abs_of_pos hrs0, div_lt_one hrs0]
      exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c₀) (0 : Fin 2)).trans_lt hu_lt
    have hu1 : |(u - c₀) 1 / r_s| < 1 := by
      rw [abs_div, abs_of_pos hrs0, div_lt_one hrs0]
      exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c₀) (1 : Fin 2)).trans_lt hu_lt
    have hv'0 : |v'.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v'.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp v'.2)
    have hv'1 : |v'.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v'.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp v'.2)
    have hn_mem : (WithLp.toLp 2 ![σ₀ * ε_v * v'.1 0, a_n * ((u - c₀) 1 / r_s)] : Euc 2) ∈ Metric.closedBall (0 : Euc 2) 1 := by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖(WithLp.toLp 2 ![σ₀ * ε_v * v'.1 0, a_n * ((u - c₀) 1 / r_s)] : Euc 2)‖ ^ 2 =
          (σ₀ * ε_v * v'.1 0) ^ 2 + (a_n * ((u - c₀) 1 / r_s)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      have ha : |σ₀ * ε_v * v'.1 0| ≤ 1 / 10 := by
        rw [abs_mul, abs_mul, hσ_abs, one_mul, abs_of_pos hεv0]; nlinarith
      have hb : |a_n * ((u - c₀) 1 / r_s)| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_pos han0]; nlinarith [abs_nonneg ((u - c₀) 1 / r_s)]
      have ha2 : (σ₀ * ε_v * v'.1 0) ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (σ₀ * ε_v * v'.1 0)]
      have hb2 : (a_n * ((u - c₀) 1 / r_s)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (a_n * ((u - c₀) 1 / r_s))]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![σ₀ * ε_v * v'.1 0, a_n * ((u - c₀) 1 / r_s)] : Euc 2)]
    let n : ClosedD2 := ⟨WithLp.toLp 2 ![σ₀ * ε_v * v'.1 0, a_n * ((u - c₀) 1 / r_s)], hn_mem⟩
    have hnEq : (WithLp.toLp 2 ![1 - 4 * δ + ε_v * v'.1 1, a_w * ((u - c₀) 0 / r_s),
        σ₀ * ε_v * v'.1 0, a_n * ((u - c₀) 1 / r_s)] : Euc4) =
        WithLp.toLp 2 ![1 - 4 * δ + ε_v * v'.1 1, a_w * ((u - c₀) 0 / r_s), n.1 0, n.1 1] := by
      ext i; fin_cases i <;> rfl
    rw [hnEq] at hmem
    obtain ⟨hz0_1, _⟩ := (hFw_mem (1 - 4 * δ + ε_v * v'.1 1) (a_w * ((u - c₀) 0 / r_s)) n
      (by nlinarith [(abs_le.mp hv'1).1]) (by nlinarith [(abs_le.mp hv'1).2])
      (by rw [abs_mul, abs_of_pos haw0]; nlinarith [abs_nonneg ((u - c₀) 0 / r_s)])).mp hmem
    nlinarith [(abs_le.mp hv'1).2]

/-- **Main Source-Local Real-Chart 2-Wall Finger Replacement & Dual Flank Collar Theorem
(`swFPatch_preWallSaucer_to_twoRealWallPatches_and_flanks`)**:
Replaces ANY smooth cap `C : SmoothCap4D b` **100% source-locally inside `ball c₀ r_s ⊂ OpenD2`**
where `C` carries a pre-wall affine saucer in `swCaseAAltRealWallChart Qv l θ θ₀ e` (for arbitrary
corner `l`, `|θ| ≤ 1/2`, `0 < |e| ≤ 1/8`, ANY `0 < ε_v ≤ 2 * δ` — ZERO `hεv_small` required!),
producing `(C', ε_eff)` with ALL 8 geometric & `SwCaseAAlt_05`/`SwRootWire_05` endgame guarantees
simultaneously (including 2 mutually disjoint regular flank exit collars `A₀, A₁`)! -/
theorem swFPatch_preWallSaucer_to_twoRealWallPatches_and_flanks
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {L : Set M} {b : FramedDiskBoundary M L} (C : SmoothCap4D b)
    (l : Qv.Q.S.κ) {θ θ₀ e s₀ δ a_w a_n σ₀ ε_v : ℝ}
    (hθ : |θ| ≤ 1 / 2) (he0 : e ≠ 0) (he8 : |e| ≤ 1 / 8)
    (hs0 : 0 < s₀) (hs4 : s₀ ≤ 1 / 4) (hδ0 : 0 < δ) (hδs : δ < s₀ / 64) (hδ20 : δ ≤ 1 / 20)
    (haw0 : 0 < a_w) (haw1 : a_w < 1) (han0 : 0 < a_n) (hans : a_n < s₀)
    (hσ : σ₀ = 1 ∨ σ₀ = -1) (hεv0 : 0 < ε_v) (hεv_pre : ε_v ≤ 2 * δ)
    {c₀ : Euc 2} {r_s : ℝ} (hrs0 : 0 < r_s) (hBall_open : Metric.closedBall c₀ r_s ⊆ OpenD2)
    (hSaucer : ∀ u ∈ Metric.ball c₀ r_s, ∀ v : ClosedD2,
      C.disc.extMap (euc2ProdToEuc4 (u, v.1)) =
        swCaseAAltRealWallChart Qv l θ θ₀ e
          (WithLp.toLp 2 ![1 - 4 * δ + ε_v * v.1 1, a_w * ((u - c₀) 0 / r_s),
            σ₀ * ε_v * v.1 0, a_n * ((u - c₀) 1 / r_s)]))
    {Z_avoid : Set M} (hZ_cl : IsClosed Z_avoid)
    (hL_sub : L ⊆ Z_avoid) (hBdy_sub : Set.range b.map ⊆ Z_avoid)
    (hBox_clear : ∀ z : Euc4,
      1 - 6 * δ ≤ z 0 → z 0 ≤ 1 + 3 * δ → |z 1| < 2 → |z 2| ≤ ε_v → |z 3| ≤ 3 * s₀ →
        swCaseAAltRealWallChart Qv l θ θ₀ e z ∉ Z_avoid) :
    let r_in := (7 / 8 : ℝ) * r_s
    let r₀ := δ / (16 * s₀)
    let r_p := (3 * r₀ / 4) * r_in
    let c_pos : Euc 2 := c₀ + WithLp.toLp 2 ![(0 : ℝ), r_in / 8]
    let c_neg : Euc 2 := c₀ + WithLp.toLp 2 ![(0 : ℝ), -(r_in / 8)]
    let θ_pos := θ + e * s₀
    let θ_neg := θ - e * s₀
    let sw_pos := (3 / (2 * r₀)) * (Real.cos θ_pos / Real.cos θ) / r_in
    let sw_neg := (3 / (2 * r₀)) * (Real.cos θ_neg / Real.cos θ) / r_in
    ∃ (C' : SmoothCap4D b) (ε_eff : ℝ),
      0 < ε_eff ∧ ε_eff ≤ ε_v / 2 ∧
      let e_p := e * ε_eff
      (∀ p : StandardHandle, (p.1 : Euc 2) ∉ Metric.ball c₀ r_s → C'.disc.framing p = C.disc.framing p) ∧
      (∀ p : StandardHandle, (p.1 : Euc 2) ∈ Metric.ball c₀ r_s → C'.disc.framing p ∉ Z_avoid) ∧
      (∀ u : ClosedD2, u.1 ∈ Metric.ball c₀ r_s →
        ∀ z ∈ sub24Seal06WallBox, z 0 ≤ 1 → z 1 = 0 → z 3 = 0 →
          C'.disc.core u ≠ swCaseAAltRealWallChart Qv l θ θ₀ e z) ∧
      (|θ_pos| ≤ 3 / 4 ∧ |θ_neg| ≤ 3 / 4 ∧ e_p ≠ 0 ∧ |e_p| ≤ 1 / 4 ∧
        Disjoint (Metric.closedBall c_pos r_p) (Metric.closedBall c_neg r_p) ∧
        Metric.closedBall c_pos r_p ⊆ Metric.ball c₀ r_s ∧
        Metric.closedBall c_neg r_p ⊆ Metric.ball c₀ r_s) ∧
      (∀ u ∈ Metric.closedBall c_pos r_p, ∀ v : ClosedD2,
        ∃ n : ClosedD2, n.1 = WithLp.toLp 2 ![σ₀ * v.1 0, v.1 1] ∧
          0 < 1 - (8 * s₀ / r_in) * (u 1 - c_pos 1) ∧
          1 - (8 * s₀ / r_in) * (u 1 - c_pos 1) ≤ 3 / 2 ∧
          |sw_pos * (u 0 - c_pos 0)| ≤ 2 ∧
          C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) =
            swCaseAAltRealWallChart Qv l θ_pos θ₀ e_p
              (WithLp.toLp 2 ![1 - (8 * s₀ / r_in) * (u 1 - c_pos 1),
                sw_pos * (u 0 - c_pos 0), n.1 0, n.1 1])) ∧
      (∀ u ∈ Metric.closedBall c_neg r_p, ∀ v : ClosedD2,
        ∃ n : ClosedD2, n.1 = WithLp.toLp 2 ![σ₀ * v.1 0, -(v.1 1)] ∧
          0 < 1 + (8 * s₀ / r_in) * (u 1 - c_neg 1) ∧
          1 + (8 * s₀ / r_in) * (u 1 - c_neg 1) ≤ 3 / 2 ∧
          |sw_neg * (u 0 - c_neg 0)| ≤ 2 ∧
          C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) =
            swCaseAAltRealWallChart Qv l θ_neg θ₀ e_p
              (WithLp.toLp 2 ![1 + (8 * s₀ / r_in) * (u 1 - c_neg 1),
                sw_neg * (u 0 - c_neg 0), n.1 0, n.1 1])) ∧
      (Convex ℝ {u : Euc 2 | u ∈ Metric.closedBall c_pos r_p ∧
          1 - (8 * s₀ / r_in) * (u 1 - c_pos 1) = 1 ∧ (sw_pos * (u 0 - c_pos 0)) ^ 2 + Real.sin θ_pos ^ 2 ≤ 1} ∧
       Convex ℝ {u : Euc 2 | u ∈ Metric.closedBall c_neg r_p ∧
          1 + (8 * s₀ / r_in) * (u 1 - c_neg 1) = 1 ∧ (sw_neg * (u 0 - c_neg 0)) ^ 2 + Real.sin θ_neg ^ 2 ≤ 1}) ∧
      (∀ u ∈ Metric.ball c₀ r_s, u ∉ Metric.closedBall c_pos r_p → u ∉ Metric.closedBall c_neg r_p →
        ∀ v : ClosedD2, C'.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∉ v6StepDKbB Qv) ∧
      (∃ (q₀ q₁ : ℝ) (A₀ A₁ : Cdx25B2RegularAnnulus M),
        0 < q₀ ∧ q₀ ≤ 1 / 2 ∧ 0 < q₁ ∧ q₁ ≤ 1 / 2 ∧
        let u_f0 : Euc 2 := c₀ + WithLp.toLp 2 ![(0 : ℝ), r_in / 32]
        let u_f1 : Euc 2 := c₀ + WithLp.toLp 2 ![(0 : ℝ), -(r_in / 32)]
        let d_f : ℝ := r_p / 4
        A₀.F = C'.disc.extMap ∘ affDisc4D u_f0 d_f ∘ scaleV4D q₀ ∧
        A₁.F = C'.disc.extMap ∘ affDisc4D u_f1 d_f ∘ scaleV4D q₁ ∧
        Disjoint (Metric.closedBall u_f0 ((3 / 2) * d_f) ∪ Metric.closedBall u_f1 ((3 / 2) * d_f))
          (Metric.closedBall c_pos r_p ∪ Metric.closedBall c_neg r_p) ∧
        Metric.closedBall u_f0 ((3 / 2) * d_f) ∪ Metric.closedBall u_f1 ((3 / 2) * d_f) ⊆ Metric.ball c₀ r_s ∧
        Disjoint (A₀.F '' cdx25B_annulus) (A₁.F '' cdx25B_annulus) ∧
        Disjoint (A₀.F '' cdx25B_annulus ∪ A₁.F '' cdx25B_annulus) (v6StepDKbB Qv ∪ Z_avoid)) := by
  intro r_in r₀ r_p c_pos c_neg θ_pos θ_neg sw_pos sw_neg
  have hrin0 : 0 < r_in := by dsimp only [r_in]; positivity
  have hr₀_pos : 0 < r₀ := div_pos hδ0 (by linarith)
  have hr₀_lt : r₀ < 1 / 512 := by dsimp only [r₀]; rw [div_lt_iff₀ (by linarith)]; linarith
  have hθ34 : |θ| ≤ 3 / 4 := hθ.trans (by norm_num)
  have he4 : |e| ≤ 1 / 4 := he8.trans (by norm_num)
  have hes_le : |e * s₀| ≤ 1 / 32 := by rw [abs_mul, abs_of_pos hs0]; nlinarith [abs_nonneg e]
  have hcos_pos := swFPatch_cos_ratio_bounds hθ hes_le
  have hcos_neg := swFPatch_cos_ratio_bounds hθ (by simpa [abs_neg] using hes_le : |-(e * s₀)| ≤ 1 / 32)
  have hθpos_le : |θ_pos| ≤ 3 / 4 := by
    calc |θ + e * s₀| ≤ |θ| + |e * s₀| := abs_add_le _ _
      _ ≤ 1 / 2 + 1 / 32 := add_le_add hθ hes_le
      _ ≤ 3 / 4 := by norm_num
  have hθneg_le : |θ_neg| ≤ 3 / 4 := by
    calc |θ - e * s₀| ≤ |θ| + |e * s₀| := abs_sub _ _
      _ ≤ 1 / 2 + 1 / 32 := add_le_add hθ hes_le
      _ ≤ 3 / 4 := by norm_num
  obtain ⟨ε_max, hεmax0, hεmax_δ4, hSf_ex⟩ :=
    swFPatch_euc4_2wall_finger_replace hs0 hδ0 hδs (by positivity : (0 : ℝ) < (7 / 8) * a_w)
      (by linarith : (7 / 8 : ℝ) * a_w < 1) (by positivity : (0 : ℝ) < (7 / 8) * a_n)
      (by linarith : (7 / 8 : ℝ) * a_n < s₀) hσ
  set c_thin : ℝ := min (1 / 2 : ℝ) (ε_max / (2 * ε_v))
  have hct0 : 0 < c_thin := lt_min (by norm_num) (div_pos hεmax0 (by positivity))
  have hct_half : c_thin ≤ 1 / 2 := min_le_left _ _
  set ε_eff : ℝ := c_thin * ε_v
  have hεeff0 : 0 < ε_eff := mul_pos hct0 hεv0
  have hεeff_half : ε_eff ≤ ε_v / 2 := by dsimp only [ε_eff]; nlinarith
  have hεeff_max : ε_eff ≤ ε_max := by
    have hmul : c_thin * (2 * ε_v) ≤ ε_max := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    dsimp only [ε_eff]; linarith
  have hεeff_δ4 : ε_eff ≤ δ / 4 := hεeff_max.trans hεmax_δ4
  obtain ⟨S_f, hSf_cd, hSf_bij, hSf_bdy, hSf_box, hSf_nohit, hSf_pos, hSf_neg, hSf_out, hSf_plat⟩ :=
    hSf_ex ε_eff hεeff0 hεeff_max
  obtain ⟨C', hC'_in, hC'_out_in, hExt_out, hZ_ball, hNoHit⟩ :=
    swFPatch_preWall_buildCap Qv hLift hCorner_pw C l hθ34 he0 he4 hs0 hs4 hδ0 hδ20
      haw0 haw1 han0 hans hσ hεv0 hεv_pre hct0 hct_half hrs0 hBall_open hSaucer
      hL_sub hBdy_sub hBox_clear hSf_cd hSf_bij hSf_bdy hSf_box hSf_nohit
  have hPpos_sub_in : Metric.closedBall c_pos r_p ⊆ Metric.ball c₀ r_in := fun u hu => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hu; rw [Metric.mem_ball, dist_eq_norm]
    have hcc : ‖c_pos - c₀‖ = r_in / 8 := by
      rw [show c_pos - c₀ = WithLp.toLp 2 ![(0 : ℝ), r_in / 8] by dsimp only [c_pos]; simp]
      have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), r_in / 8] : Euc 2)‖ ^ 2 = (r_in / 8) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), r_in / 8] : Euc 2)]
    have htri : ‖u - c₀‖ ≤ ‖u - c_pos‖ + ‖c_pos - c₀‖ := by simpa [sub_add_sub_cancel] using norm_add_le (u - c_pos) (c_pos - c₀)
    dsimp only [r_p] at hu; nlinarith
  have hPneg_sub_in : Metric.closedBall c_neg r_p ⊆ Metric.ball c₀ r_in := fun u hu => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hu; rw [Metric.mem_ball, dist_eq_norm]
    have hcc : ‖c_neg - c₀‖ = r_in / 8 := by
      rw [show c_neg - c₀ = WithLp.toLp 2 ![(0 : ℝ), -(r_in / 8)] by dsimp only [c_neg]; simp]
      have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), -(r_in / 8)] : Euc 2)‖ ^ 2 = (r_in / 8) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), -(r_in / 8)] : Euc 2)]
    have htri : ‖u - c₀‖ ≤ ‖u - c_neg‖ + ‖c_neg - c₀‖ := by simpa [sub_add_sub_cancel] using norm_add_le (u - c_neg) (c_neg - c₀)
    dsimp only [r_p] at hu; nlinarith
  have hP_disj : Disjoint (Metric.closedBall c_pos r_p) (Metric.closedBall c_neg r_p) := by
    rw [Set.disjoint_left]; intro u hup hun
    rw [Metric.mem_closedBall, dist_eq_norm] at hup hun
    have h1 : |u 1 - (c₀ 1 + r_in / 8)| ≤ r_p :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c_pos) (1 : Fin 2)).trans hup
    have h2 : |u 1 - (c₀ 1 - r_in / 8)| ≤ r_p := by
      rw [show u 1 - (c₀ 1 - r_in / 8) = (u - c_neg) 1 by change _ = u 1 - (c₀ 1 + -(r_in / 8)); ring]
      exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c_neg) (1 : Fin 2)).trans hun
    dsimp only [r_p] at h1 h2; nlinarith [(abs_le.mp h1).1, (abs_le.mp h2).2]
  refine ⟨C', ε_eff, hεeff0, hεeff_half, hExt_out, hZ_ball, hNoHit,
    ⟨hθpos_le, hθneg_le, mul_ne_zero he0 hεeff0.ne',
      by rw [abs_mul, abs_of_pos hεeff0]; nlinarith [abs_nonneg e],
      hP_disj, hPpos_sub_in.trans (Metric.ball_subset_ball (by dsimp only [r_in]; linarith)),
      hPneg_sub_in.trans (Metric.ball_subset_ball (by dsimp only [r_in]; linarith))⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  -- (5a) Exact pointwise signed-wall equality on `P_+`:
  · intro u hu v
    let n : ClosedD2 := ⟨WithLp.toLp 2 ![σ₀ * v.1 0, v.1 1],
      by simpa using swFPatch_signedNormal_mem_closedD2 v hσ (Or.inl rfl)⟩
    have hu_d : ‖u - c_pos‖ ≤ r_p := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hu0 : |u 0 - c_pos 0| ≤ r_p := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c_pos) (0 : Fin 2)).trans hu_d
    have hu1 : |u 1 - c_pos 1| ≤ r_p := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c_pos) (1 : Fin 2)).trans hu_d
    have hξ_mem : r_in⁻¹ • (u - c₀) ∈ Metric.closedBall (WithLp.toLp 2 ![(0 : ℝ), 1 / 8]) (3 * r₀ / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : r_in⁻¹ • (u - c₀) - WithLp.toLp 2 ![(0 : ℝ), 1 / 8] = r_in⁻¹ • (u - c_pos) := by
        ext i; fin_cases i
        · change r_in⁻¹ * (u 0 - c₀ 0) - 0 = r_in⁻¹ * (u 0 - (c₀ 0 + 0)); ring
        · change r_in⁻¹ * (u 1 - c₀ 1) - 1 / 8 = r_in⁻¹ * (u 1 - (c₀ 1 + r_in / 8)); field_simp [hrin0.ne']; ring
      rw [hsub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hrin0).le, inv_mul_le_iff₀ hrin0]
      dsimp only [r_p] at hu_d; linarith
    have hru_bd : |(8 * s₀ / r_in) * (u 1 - c_pos 1)| ≤ 1 / 2 := by
      have h8pos : 0 < 8 * s₀ / r_in := div_pos (by linarith) hrin0
      rw [abs_mul, abs_of_pos h8pos]
      have h1 := mul_le_mul_of_nonneg_left hu1 h8pos.le
      have h2 : (8 * s₀ / r_in) * r_p = 3 * δ / 8 := by dsimp only [r_p, r₀]; field_simp [hs0.ne', hrin0.ne']; ring
      linarith
    have hsw_pos : 0 < sw_pos := by
      have := hcos_pos.1; have := hcos_pos.2.1; dsimp only [sw_pos]; positivity
    have hw_bd : |sw_pos * (u 0 - c_pos 0)| ≤ 2 := by
      rw [abs_mul, abs_of_pos hsw_pos]
      have h1 := mul_le_mul_of_nonneg_left hu0 hsw_pos.le
      have h2 : sw_pos * r_p = (9 / 8) * (Real.cos θ_pos / Real.cos θ) := by
        dsimp only [sw_pos, r_p]; field_simp [hr₀_pos.ne', hrin0.ne']; ring
      nlinarith [hcos_pos.2.2.2]
    refine ⟨n, rfl, by linarith [(abs_le.mp hru_bd).2], by linarith [(abs_le.mp hru_bd).1], hw_bd, ?_⟩
    rw [hC'_in u v (hPpos_sub_in hu), hSf_pos _ hξ_mem v,
      swFPatch_realWallChart_shift_n1 Qv l hcos_pos.2.1.ne',
      show swCaseAAltRealWallChart Qv l (θ + e * s₀) θ₀ e
          (WithLp.toLp 2 ![1 - 8 * s₀ * ((r_in⁻¹ • (u - c₀)) 1 - 1 / 8),
            3 / (2 * r₀) * (r_in⁻¹ • (u - c₀)) 0 * (Real.cos (θ + e * s₀) / Real.cos θ),
            σ₀ * ε_eff * v.1 0, ε_eff * v.1 1]) =
        swCaseAAltRealWallChart Qv l θ_pos θ₀ e
          (WithLp.toLp 2 ![1 - (8 * s₀ / r_in) * (u 1 - c_pos 1),
            sw_pos * (u 0 - c_pos 0), ε_eff * n.1 0, ε_eff * n.1 1]) by
        congr 1; ext i; fin_cases i
        · change 1 - 8 * s₀ * (r_in⁻¹ * (u 1 - c₀ 1) - 1 / 8) = 1 - 8 * s₀ / r_in * (u 1 - (c₀ 1 + r_in / 8))
          field_simp [hrin0.ne']; ring
        · change 3 / (2 * r₀) * (r_in⁻¹ * (u 0 - c₀ 0)) * (Real.cos θ_pos / Real.cos θ) = sw_pos * (u 0 - (c₀ 0 + 0))
          dsimp only [sw_pos]; field_simp [hrin0.ne', hr₀_pos.ne', hcos_pos.1.ne']; ring
        · change σ₀ * ε_eff * v.1 0 = ε_eff * (σ₀ * v.1 0); ring
        · rfl,
      swFPatch_realWallChart_scale_e Qv l θ_pos θ₀ e ε_eff]
  -- (5b) Exact pointwise signed-wall equality on `P_-`:
  · intro u hu v
    let n : ClosedD2 := ⟨WithLp.toLp 2 ![σ₀ * v.1 0, -(v.1 1)],
      by simpa using swFPatch_signedNormal_mem_closedD2 v hσ (Or.inr rfl)⟩
    have hu_d : ‖u - c_neg‖ ≤ r_p := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hu0 : |u 0 - c_neg 0| ≤ r_p := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c_neg) (0 : Fin 2)).trans hu_d
    have hu1 : |u 1 - c_neg 1| ≤ r_p := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c_neg) (1 : Fin 2)).trans hu_d
    have hξ_mem : r_in⁻¹ • (u - c₀) ∈ Metric.closedBall (WithLp.toLp 2 ![(0 : ℝ), -(1 / 8)]) (3 * r₀ / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : r_in⁻¹ • (u - c₀) - WithLp.toLp 2 ![(0 : ℝ), -(1 / 8)] = r_in⁻¹ • (u - c_neg) := by
        ext i; fin_cases i
        · change r_in⁻¹ * (u 0 - c₀ 0) - 0 = r_in⁻¹ * (u 0 - (c₀ 0 + 0)); ring
        · change r_in⁻¹ * (u 1 - c₀ 1) - -(1 / 8) = r_in⁻¹ * (u 1 - (c₀ 1 + -(r_in / 8))); field_simp [hrin0.ne']; ring
      rw [hsub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hrin0).le, inv_mul_le_iff₀ hrin0]
      dsimp only [r_p] at hu_d; linarith
    have hru_bd : |(8 * s₀ / r_in) * (u 1 - c_neg 1)| ≤ 1 / 2 := by
      have h8pos : 0 < 8 * s₀ / r_in := div_pos (by linarith) hrin0
      rw [abs_mul, abs_of_pos h8pos]
      have h1 := mul_le_mul_of_nonneg_left hu1 h8pos.le
      have h2 : (8 * s₀ / r_in) * r_p = 3 * δ / 8 := by dsimp only [r_p, r₀]; field_simp [hs0.ne', hrin0.ne']; ring
      linarith
    have hcos_neg_pos : 0 < Real.cos θ_neg := by simpa [θ_neg, sub_eq_add_neg, mul_neg] using hcos_neg.2.1
    have hcos_neg_rat : Real.cos θ_neg / Real.cos θ ≤ 17 / 16 := by simpa [θ_neg, sub_eq_add_neg, mul_neg] using hcos_neg.2.2.2
    have hsw_pos : 0 < sw_neg := by have := hcos_pos.1; dsimp only [sw_neg]; positivity
    have hw_bd : |sw_neg * (u 0 - c_neg 0)| ≤ 2 := by
      rw [abs_mul, abs_of_pos hsw_pos]
      have h1 := mul_le_mul_of_nonneg_left hu0 hsw_pos.le
      have h2 : sw_neg * r_p = (9 / 8) * (Real.cos θ_neg / Real.cos θ) := by
        dsimp only [sw_neg, r_p]; field_simp [hr₀_pos.ne', hrin0.ne']; ring
      nlinarith
    refine ⟨n, rfl, by linarith [(abs_le.mp hru_bd).1], by linarith [(abs_le.mp hru_bd).2], hw_bd, ?_⟩
    have hShift := swFPatch_realWallChart_shift_n1 Qv l (θ := θ) (θ₀ := θ₀) (e := e) (s := -s₀)
      (r_u := 1 + 8 * s₀ * ((r_in⁻¹ • (u - c₀)) 1 + 1 / 8))
      (w := 3 / (2 * r₀) * (r_in⁻¹ • (u - c₀)) 0)
      (n₀ := σ₀ * ε_eff * v.1 0) (n₁ := -(ε_eff * v.1 1))
      (by simpa [θ_neg, sub_eq_add_neg, mul_neg] using hcos_neg_pos.ne')
    rw [hC'_in u v (hPneg_sub_in hu), hSf_neg _ hξ_mem v,
      show -s₀ - ε_eff * v.1 1 = -s₀ + -(ε_eff * v.1 1) by ring, hShift,
      show swCaseAAltRealWallChart Qv l (θ + e * -s₀) θ₀ e
          (WithLp.toLp 2 ![1 + 8 * s₀ * ((r_in⁻¹ • (u - c₀)) 1 + 1 / 8),
            3 / (2 * r₀) * (r_in⁻¹ • (u - c₀)) 0 * (Real.cos (θ + e * -s₀) / Real.cos θ),
            σ₀ * ε_eff * v.1 0, -(ε_eff * v.1 1)]) =
        swCaseAAltRealWallChart Qv l θ_neg θ₀ e
          (WithLp.toLp 2 ![1 + (8 * s₀ / r_in) * (u 1 - c_neg 1),
            sw_neg * (u 0 - c_neg 0), ε_eff * n.1 0, ε_eff * n.1 1]) by
        rw [show θ + e * -s₀ = θ_neg by dsimp only [θ_neg]; ring]
        congr 1; ext i; fin_cases i
        · change 1 + 8 * s₀ * (r_in⁻¹ * (u 1 - c₀ 1) + 1 / 8) = 1 + 8 * s₀ / r_in * (u 1 - (c₀ 1 + -(r_in / 8)))
          field_simp [hrin0.ne']; ring
        · change 3 / (2 * r₀) * (r_in⁻¹ * (u 0 - c₀ 0)) * (Real.cos θ_neg / Real.cos θ) = sw_neg * (u 0 - (c₀ 0 + 0))
          dsimp only [sw_neg]; field_simp [hrin0.ne', hr₀_pos.ne', hcos_pos.1.ne']; ring
        · change σ₀ * ε_eff * v.1 0 = ε_eff * (σ₀ * v.1 0); ring
        · change -(ε_eff * v.1 1) = ε_eff * -(v.1 1); ring,
      swFPatch_realWallChart_scale_e Qv l θ_neg θ₀ e ε_eff]
  -- (6) Convex 1D wall-segment footprints:
  · have hEqP : {u : Euc 2 | u ∈ Metric.closedBall c_pos r_p ∧
        1 - (8 * s₀ / r_in) * (u 1 - c_pos 1) = 1 ∧ (sw_pos * (u 0 - c_pos 0)) ^ 2 + Real.sin θ_pos ^ 2 ≤ 1} =
      {u : Euc 2 | u ∈ Metric.closedBall c_pos r_p ∧
        u 1 = c_pos 1 ∧ (sw_pos * (u 0 - c_pos 0)) ^ 2 + Real.sin θ_pos ^ 2 ≤ 1} := by
      ext u
      have hne : (8 * s₀ / r_in : ℝ) ≠ 0 := (div_pos (by linarith) hrin0).ne'
      constructor <;> rintro ⟨h1, h2, h3⟩
      · exact ⟨h1, by linarith [(mul_eq_zero.mp (by linarith : (8 * s₀ / r_in) * (u 1 - c_pos 1) = 0)).resolve_left hne], h3⟩
      · exact ⟨h1, by rw [h2, sub_self, mul_zero, sub_zero], h3⟩
    have hEqN : {u : Euc 2 | u ∈ Metric.closedBall c_neg r_p ∧
        1 + (8 * s₀ / r_in) * (u 1 - c_neg 1) = 1 ∧ (sw_neg * (u 0 - c_neg 0)) ^ 2 + Real.sin θ_neg ^ 2 ≤ 1} =
      {u : Euc 2 | u ∈ Metric.closedBall c_neg r_p ∧
        u 1 = c_neg 1 ∧ (sw_neg * (u 0 - c_neg 0)) ^ 2 + Real.sin θ_neg ^ 2 ≤ 1} := by
      ext u
      have hne : (8 * s₀ / r_in : ℝ) ≠ 0 := (div_pos (by linarith) hrin0).ne'
      constructor <;> rintro ⟨h1, h2, h3⟩
      · exact ⟨h1, by linarith [(mul_eq_zero.mp (by linarith : (8 * s₀ / r_in) * (u 1 - c_neg 1) = 0)).resolve_left hne], h3⟩
      · exact ⟨h1, by rw [h2, sub_self, mul_zero, add_zero], h3⟩
    rw [hEqP, hEqN]
    exact ⟨swFPatch_convex_wallSeg c_pos r_p θ_pos sw_pos, swFPatch_convex_wallSeg c_neg r_p θ_neg sw_neg⟩
  -- (7) Full-`ClosedD2` `hOutside_full` on `ball c₀ r_s \ (P_+ ∪ P_-)`:
  · exact swFPatch_preWall_outsideWall Qv hLift hCorner_pw C C' l hθ34 he0 he4 hs0 hs4 hδ0 hδ20
      haw0 haw1 han0 hans hσ hεv0 hεv_pre hct0 hεeff_δ4 hrs0 hSaucer hSf_box hSf_out hC'_in hC'_out_in
  -- (8) Two mutually disjoint regular flank exit collars strictly off `P_± ∪ v6StepDKbB ∪ Z_avoid`:
  · exact swFPatch_preWall_twoFlanks Qv hLift hCorner_pw C' l hθ34 he0 he4 hs0 hs4 hδ0 hδs
      hrs0 hBall_open hZ_cl hZ_ball fun w hwin hξ0 hξ1 => by
        let v0 : ClosedD2 := ⟨0, mem_closedBall_self zero_le_one⟩
        change C'.disc.framing (w, v0) = _
        rw [← C'.disc.extMap_eq (w, v0), show handleToEuc4 (w, v0) = euc2ProdToEuc4 (w.1, v0.1) from rfl,
          hC'_in w.1 v0 hwin, show v0.1 = (0 : Euc 2) from rfl, (hSf_plat _ hξ0 hξ1).1]

end RealWall2PatchBridge

#print axioms swFPatch_preWallSaucer_to_twoRealWallPatches_and_flanks

end Poincare4DModern.Core
