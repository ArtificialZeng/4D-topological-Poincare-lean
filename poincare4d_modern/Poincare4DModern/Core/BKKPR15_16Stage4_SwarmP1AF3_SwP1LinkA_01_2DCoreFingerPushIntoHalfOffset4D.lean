/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1LinkA_01A_MasterChartAndStretch4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_06_OffsetWallTipAdapter4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwBBPush_04_MultiPatchRealWallReframe4D

/-!
# Path Alpha Link A — `SwP1LinkA_01`: Pre-Wall `-8α → -4α` Shift & Full-Width 2D-Core Half-Offset Finger Push (`GPT-V3B-39/40`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1LinkA_01_2DCoreFingerPushIntoHalfOffset4D`)

Compact (`≤22 KB`) global 3-step half-offset finger-push diffeomorphism `Φ_push : SmoothDiffeo4D M`
inside `Sub24Seal_06`'s master chart `F_master := swCaseAAltRealWallChart Qv l_y 0 θ₀ (1 / 4)`:
1. Pre-wall rigid `z₃`-shift `4 * arcsin(-8 α_y) → 4 * arcsin(-4 α_y)` inside `{z₀ < 1}`
   (Jacobian `I₄` on the plateau — 100% immune to `GPT-V3B-40` `audit_opposite_label_collision`!);
2. Pre-wall linear `z₁`-stretch (`SwP1LinkA_01A`) to full flank width `|w| = 7/4 > 1` inside `{z₀ < 1}`;
3. Rigid `z₀`-push across `r_u = 1` onto `SwBBPush_04.swBBPush04AffineRealWall Qv l_y θ_half θ₀ e s_r s_w c`,
matching BOTH the 2D core AND the full 4D normal fiber over `closedBall c R_out × ClosedD2`
(satisfying `SwBBPush_04` `hseg_strict`, `GPT-V3B-40` full-contact-segment radius & tube `hG_eq`,
full-width `v6StepDKbB Qv` iff, and `SwRootWire_06` `open_disj_bdy`-safety for ALL B-partner crossings
including self-hits!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section HalfOffsetFingerPush

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- **Master Compactly-Supported 3-Step Half-Offset Finger Push (`swP1LinkA_halfOffset_3step_push_diffeo4D`)**:
Composes rigid pre-wall `z₃`-shift + pre-wall `z₁`-stretch + rigid `z₀`-push strictly inside
`sub24Seal06WallBox` (`Sub24Seal_06`), landing verbatim on `SwBBPush_04.swBBPush04AffineRealWall`
over the ENTIRE `closedBall c R_out × ClosedD2` with automatic `hseg_strict`, full-width
`v6StepDKbB Qv` iff, and `SwRootWire_06` own-B-attachment avoidance! -/
theorem swP1LinkA_halfOffset_3step_push_diffeo4D
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner : Pairwise fun i j : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart i).chart.imgBall (Qv.Q.cornerChart j).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g}
    (k_y : Qv.Q.S.κ) (j_y : Fin (S1.T k_y).stage.toThickened.genus)
    (l_y : Qv.Q.S.κ) (sgn_y : Bool) {α_y ρ_y : ℝ}
    {hα : |α_y| ≤ 1 / 16} {hρ : 0 < ρ_y} {hρ' : ρ_y ≤ 1 / 32} {hA hB}
    (hk : S1.kind k_y (j_y.cast (hG_eq k_y)) = .parallelTorus l_y sgn_y α_y ρ_y hα hρ hρ' hA hB)
    {ε_s1 : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_s1 : Set M}
    (hClear : P1AStage4Stage1Clear ε_s1 Z_s1 S1)
    {r_dock θ₀ η_w : ℝ} (hr_lo : 1 / 2 < r_dock) (hr_hi : r_dock < 1)
    (hηw0 : 0 < η_w) (hηw_le : η_w < 1 / 4)
    {c : Euc 2} {r_wall R_mid R_out : ℝ}
    (_hrw0 : 0 < r_wall) (hrwM : r_wall < R_mid) (hMRo : R_mid < R_out)
    (hfit : (3 / 4 : ℝ) * R_out ≤ r_wall) :
    let θ_start := Real.arcsin (-(8 * α_y))
    let θ_half := Real.arcsin (-(8 * (α_y / 2)))
    let e := α_y / 2
    let F_master := swCaseAAltRealWallChart Qv l_y 0 θ₀ (1 / 4)
    let η_r := min ((1 - r_dock) / 4) (1 / 8)
    let s_r := η_r / R_out
    let s_w := (7 / 4 : ℝ) / R_out
    ∃ (U_supp : Set Euc4) (Φ_push : SmoothDiffeo4D M),
      IsOpen U_supp ∧ U_supp ⊆ sub24Seal06WallBox ∧
      (∀ x : M, x ∉ F_master '' U_supp → Φ_push x = x) ∧
      MapsTo Φ_push (F_master '' U_supp) (F_master '' U_supp) ∧
      0 < e ∧ |e| ≤ α_y ∧ |θ_half| ≤ 3 / 4 ∧ |e| ≤ 1 / 4 ∧
      0 < s_r ∧ 0 < s_w ∧
      Real.sqrt (1 - Real.sin θ_half ^ 2) / s_w < r_wall ∧
      (∀ u ∈ Metric.closedBall c R_out,
        0 < 1 + s_r * (u 0 - c 0) ∧ 1 + s_r * (u 0 - c 0) ≤ 3 / 2 ∧
        |s_w * (u 1 - c 1)| ≤ 2) ∧
      (∀ (u : Euc 2), u ∈ Metric.closedBall c R_out → ∀ n : ClosedD2,
        Φ_push (F_master (WithLp.toLp 2
          ![r_dock + s_r * (u 0 - c 0), (η_w / R_out) * (u 1 - c 1),
            4 * e * n.1 0, 4 * θ_start + 4 * e * n.1 1])) =
          swBBPush04AffineRealWall Qv l_y θ_half θ₀ e s_r s_w c (euc2ProdToEuc4 (u, n.1))) ∧
      (∀ (u : Euc 2), u ∈ Metric.closedBall c R_out → ∀ n : ClosedD2,
        let z := swBBPush04AffineRealWall Qv l_y θ_half θ₀ e s_r s_w c (euc2ProdToEuc4 (u, n.1))
        (z ∈ v6StepDKbB Qv ↔ u 0 = c 0 ∧ (s_w * (u 1 - c 1)) ^ 2 + Real.sin θ_half ^ 2 ≤ 1) ∧
        z ∉ Set.range (extra05E_sub25_parBdry (S1 := S1) (hG_eq := hG_eq)
          ⟨k_y, .inr j_y, by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]⟩).map) := by
  intro θ_start θ_half e F_master η_r s_r s_w
  have hpar : S1.isParTorus k_y (j_y.cast (hG_eq k_y)) := by
    simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
  have hα0_init : 0 < α_y := by
    have hb := hClear.1 ⟨k_y, j_y.cast (hG_eq k_y), hpar⟩
    obtain ⟨_, _, hαeq, _⟩ := S1.parTorus_eq_of_kind k_y (j_y.cast (hG_eq k_y)) hk hpar
    exact hαeq ▸ hb.1
  have he_abs : |e| ≤ α_y := by dsimp only [e]; rw [abs_of_pos (half_pos hα0_init)]; linarith
  obtain ⟨hα0, hα200, _, hθh_bd, he_4, hsin_h⟩ :=
    swRootWire_halfOffset_theta_e_bounds Qv hLift S1 k_y (j_y.cast (hG_eq k_y)) l_y sgn_y hk hClear he_abs
  have he0 : 0 < e := half_pos hα0
  have hRo0 : 0 < R_out := by linarith
  have hηr0 : 0 < η_r := lt_min (by linarith) (by norm_num)
  have hηr_dr : η_r ≤ (1 - r_dock) / 4 := min_le_left _ _
  have hηr_8 : η_r ≤ 1 / 8 := min_le_right _ _
  have hsr0 : 0 < s_r := div_pos hηr0 hRo0
  have hsw0 : 0 < s_w := div_pos (by norm_num) hRo0
  have hsin_st : Real.sin θ_start = -(8 * α_y) := Real.sin_arcsin (by linarith) (by linarith)
  have hθ_gap : 4 * α_y ≤ θ_half - θ_start := by
    have h1 := Real.abs_sin_sub_sin_le θ_half θ_start
    rw [hsin_h, hsin_st] at h1
    have hlt : θ_start < θ_half := Real.arcsin_lt_arcsin (by linarith) (by linarith) (by linarith)
    rw [abs_of_pos (by linarith : (0 : ℝ) < -(4 * α_y) - -(8 * α_y)), abs_of_pos (by linarith)] at h1
    linarith
  have hθh_abs : |θ_half| ≤ 8 * α_y := by
    have hpi := Real.pi_gt_three
    have h1 : Real.sin (8 * α_y) ≥ 4 * α_y := by
      have hs := Real.sin_gt_sub_cube (show (0 : ℝ) < 8 * α_y by positivity)
      have hcb : (8 * α_y) ^ 3 / 4 ≤ 4 * α_y := by nlinarith [sq_nonneg α_y]
      linarith
    have hmem : θ_half ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    apply abs_le.mpr; constructor
    · by_contra! hlt
      have ht := Real.strictMonoOn_sin hmem ⟨by linarith, by linarith⟩ hlt
      rw [hsin_h, Real.sin_neg] at ht; linarith
    · by_contra! hgt
      have ht := Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ hmem hgt
      rw [hsin_h] at ht; linarith
  have hθst_abs : |θ_start| ≤ 16 * α_y := by
    have hpi := Real.pi_gt_three
    have h1 : Real.sin (16 * α_y) ≥ 8 * α_y := by
      have hs := Real.sin_gt_sub_cube (show (0 : ℝ) < 16 * α_y by positivity)
      have hcb : (16 * α_y) ^ 3 / 4 ≤ 8 * α_y := by nlinarith [sq_nonneg α_y]
      linarith
    have hmem : θ_start ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    apply abs_le.mpr; constructor
    · by_contra! hlt
      have ht := Real.strictMonoOn_sin hmem ⟨by linarith, by linarith⟩ hlt
      rw [hsin_st, Real.sin_neg] at ht; linarith
    · by_contra! hgt
      have ht := Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ hmem hgt
      rw [hsin_st] at ht; linarith
  have hcos_h_gt : (15 / 16 : ℝ) < Real.cos θ_half := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := θ_half)
    have hsq : θ_half ^ 2 ≤ (8 * α_y) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg θ_half]
    nlinarith
  have hcos_h_pos : 0 < Real.cos θ_half := by linarith
  let R_b : ℝ := (7 / 4 : ℝ) / Real.cos θ_half
  have hRb_lo : (7 / 4 : ℝ) ≤ R_b := by
    dsimp only [R_b]; rw [le_div_iff₀ hcos_h_pos]; nlinarith [Real.cos_le_one θ_half]
  have hRb_hi : R_b < 15 / 8 := by
    dsimp only [R_b]; rw [div_lt_iff₀ hcos_h_pos]; linarith
  let lam : ℝ := η_w / R_b
  have hlam0 : 0 < lam := div_pos hηw0 (by linarith)
  have hlam1 : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let η₃ : ℝ := 2 * α_y
  have hη3_pos : 0 < η₃ := by positivity
  -- Step 1: Rigid `z₃`-shift `4 * θ_start → 4 * θ_half` via `transDock.trans swP1LinkA_swap03`:
  let transDock : SmoothEucDiffeo 4 :=
    let T : Euc4 → Euc4 := fun z => z - WithLp.toLp 2 ![r_dock, 0, 0, 0]
    let Tinv : Euc4 → Euc4 := fun z => z + WithLp.toLp 2 ![r_dock, 0, 0, 0]
    ⟨⟨T, Tinv, fun z => by simp [T, Tinv], fun z => by simp [T, Tinv]⟩,
      contDiff_id.sub contDiff_const, contDiff_id.add contDiff_const⟩
  let r_02_in : ℝ := η_r + 2 * α_y
  let r_02_out : ℝ := min (2 * η_r) (1 / 4) + 2 * α_y
  have hr02_in : 0 < r_02_in := by positivity
  have hr02_lt : r_02_in < r_02_out := by
    dsimp only [r_02_in, r_02_out]
    have : η_r < min (2 * η_r) (1 / 4) := lt_min (by linarith) (by linarith)
    linarith
  obtain ⟨g_sh_raw, hgsh_id, _, _, hgsh_plat⟩ :=
    swV3BGlue04_rigidBox_slide_euc4 (s₀ := 4 * θ_start) (s₁ := 4 * θ_half)
      (r_t := η₃) (δ_t := η₃) (r_s := 3 * η_w) (r_in := r_02_in) (r_out := r_02_out)
      (by linarith) hη3_pos hη3_pos (by positivity) hr02_in hr02_lt
  let conj1 : SmoothEucDiffeo 4 := transDock.trans swP1LinkA_swap03
  let g_shift : SmoothEucDiffeo 4 := (conj1.trans g_sh_raw).trans conj1.symm
  -- Step 2: Pre-wall `z₁`-stretch `[-η_w, η_w] → [-R_b, R_b]` inside `{z₀ < 1}` around `z₃ = 4 * θ_half`:
  obtain ⟨g_stretch, _, hgst_id, hgst_plat⟩ :=
    swP1LinkA_coord1_preWall_stretch_euc4 hlam0 hlam1 (by linarith : 0 < R_b)
      (show R_b < 31 / 16 by linarith) hηr0 (show (0 : ℝ) < 2 * α_y by positivity) hη3_pos
      (a₀ := r_dock - η_r) (b₀ := r_dock + η_r)
      (a₂ := -(2 * α_y)) (b₂ := 2 * α_y)
      (a₃ := 4 * θ_half - η₃) (b₃ := 4 * θ_half + η₃)
  -- Step 3: Rigid `z₀`-push `r_dock → 1` across `r_u = 1` around `z₃ = 4 * θ_half`:
  let δ_w3 : ℝ := 31 / 16 - R_b
  have hδw3_pos : 0 < δ_w3 := by dsimp only [δ_w3]; linarith
  let A_push : Euc4 → ℝ := fun z =>
    swV3BGlue04Bump1D (-R_b) R_b δ_w3 (z 1) *
      swV3BGlue04Bump1D (-(2 * α_y)) (2 * α_y) (2 * α_y) (z 2) *
      swV3BGlue04Bump1D (4 * θ_half - η₃) (4 * θ_half + η₃) η₃ (z 3)
  have hAp_cd : ContDiff ℝ ∞ A_push :=
    (((swV3BGlue04Bump1D_contDiff _ _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff).mul
      ((swV3BGlue04Bump1D_contDiff _ _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff)).mul
      ((swV3BGlue04Bump1D_contDiff _ _ _).comp (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff)
  have hAp_bd : ∀ z : Euc4, |A_push z| ≤ 1 := fun z => by
    have h1 := swV3BGlue04Bump1D_bounds (-R_b) R_b δ_w3 (z 1)
    have h2 := swV3BGlue04Bump1D_bounds (-(2 * α_y)) (2 * α_y) (2 * α_y) (z 2)
    have h3 := swV3BGlue04Bump1D_bounds (4 * θ_half - η₃) (4 * θ_half + η₃) η₃ (z 3)
    have hnn : 0 ≤ A_push z := mul_nonneg (mul_nonneg h1.1 h2.1) h3.1
    rw [abs_of_nonneg hnn]
    exact (mul_le_mul (mul_le_mul h1.2 h2.2 h2.1 zero_le_one) h3.2 h3.1 (by norm_num)).trans_eq (by norm_num)
  obtain ⟨g_push, _, hgp_fix, _, hgp_plat⟩ :=
    swV3BGlue04_coord0_iterShift_diffeo (a := r_dock - 2 * η_r) (b := 1 + 2 * η_r) (by linarith)
      (swV3BGlue04Bump1D_contDiff (r_dock - η_r) (1 + η_r) η_r)
      (swV3BGlue04Bump1D_bounds _ _ _)
      (fun t ht => swV3BGlue04Bump1D_eq_zero hηr0 (by rcases ht with h | h <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]))
      hAp_cd hAp_bd (fun z₁ z₂ h1 h2 h3 => by simp [A_push, h1, h2, h3]) (1 - r_dock)
  let g_total : SmoothEucDiffeo 4 := (g_shift.trans g_stretch).trans g_push
  let U_supp : Set Euc4 :=
    {z : Euc4 | z 0 ∈ Set.Ioo (1 / 8 : ℝ) (11 / 8) ∧ |z 1| < 31 / 16 ∧ |z 2| < 1 / 2 ∧ |z 3| < 1}
  let K_supp : Set Euc4 :=
    {z : Euc4 | z 0 ∈ Set.Icc (1 / 8 : ℝ) (11 / 8) ∧ |z 1| ≤ 31 / 16 ∧ |z 2| ≤ 1 / 2 ∧ |z 3| ≤ 1}
  have hUsupp_open : IsOpen U_supp := by
    have hc (i : Fin 4) : Continuous (fun z : Euc4 => z i) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact (isOpen_Ioo.preimage (hc 0)).inter
      ((isOpen_lt (hc 1).abs continuous_const).inter
        ((isOpen_lt (hc 2).abs continuous_const).inter (isOpen_lt (hc 3).abs continuous_const)))
  have hKsupp_cpt : IsCompact K_supp := by
    let S : Set (Fin 4 → ℝ) := Set.pi Set.univ fun i : Fin 4 =>
      match i with
      | 0 => Set.Icc (1 / 8 : ℝ) (11 / 8)
      | 1 => Set.Icc (-(31 / 16 : ℝ)) (31 / 16)
      | 2 => Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
      | 3 => Set.Icc (-1 : ℝ) 1
    have hEq : K_supp = (EuclideanSpace.equiv (Fin 4) ℝ).symm '' S := by
      ext z; constructor
      · rintro ⟨h0, h1, h2, h3⟩
        refine ⟨fun i => z i, fun i _ => ?_, by ext i; rfl⟩
        fin_cases i
        · exact h0
        · exact abs_le.mp h1
        · exact abs_le.mp h2
        · exact abs_le.mp h3
      · rintro ⟨f, hf, rfl⟩
        exact ⟨hf 0 (mem_univ _), abs_le.mpr (hf 1 (mem_univ _)),
          abs_le.mpr (hf 2 (mem_univ _)), abs_le.mpr (hf 3 (mem_univ _))⟩
    rw [hEq]
    exact (isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous
  have hUK : U_supp ⊆ K_supp := fun _ h => ⟨Set.Ioo_subset_Icc_self h.1, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩
  have hK_box : K_supp ⊆ sub24Seal06WallBox := fun _ h =>
    ⟨by linarith [h.1.1], by linarith [h.1.2], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
  have hgshift_fix_out : ∀ z : Euc4, z ∉ U_supp → g_shift.toEquiv z = z := by
    intro z hz
    have hnot : conj1.toEquiv z ∉ {w : Euc4 | w 0 ∈ Set.Ioo (4 * θ_start - η₃ - η₃) (4 * θ_half + η₃ + η₃) ∧
        w 1 ∈ Set.Ioo (-(3 * η_w)) (3 * η_w) ∧ ‖(euc4ToEuc2Prod w).2‖ < r_02_out} := by
      intro hm
      apply hz
      have hw0 : (conj1.toEquiv z) 0 = z 3 := by
        change (z - WithLp.toLp 2 ![r_dock, 0, 0, 0]) 3 = z 3; simp
      have hw1 : (conj1.toEquiv z) 1 = z 1 := by
        change (z - WithLp.toLp 2 ![r_dock, 0, 0, 0]) 1 = z 1; simp
      have hw2 : (conj1.toEquiv z) 2 = z 2 := by
        change (z - WithLp.toLp 2 ![r_dock, 0, 0, 0]) 2 = z 2; simp
      have hw3 : (conj1.toEquiv z) 3 = z 0 - r_dock := by
        change (z - WithLp.toLp 2 ![r_dock, 0, 0, 0]) 0 = z 0 - r_dock; simp
      have h2_le : |z 2| < r_02_out := by
        have h := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (conj1.toEquiv z)).2 (0 : Fin 2)
        have h0eq : (euc4ToEuc2Prod (conj1.toEquiv z)).2 0 = z 2 := hw2
        rw [h0eq] at h; linarith [hm.2.2]
      have h0_le : |z 0 - r_dock| < r_02_out := by
        have h := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod (conj1.toEquiv z)).2 (1 : Fin 2)
        have h1eq : (euc4ToEuc2Prod (conj1.toEquiv z)).2 1 = z 0 - r_dock := hw3
        rw [h1eq] at h; linarith [hm.2.2]
      have hr02_le : r_02_out ≤ 1 / 4 + 2 * α_y := by
        dsimp only [r_02_out]; linarith [min_le_right (2 * η_r) (1 / 4 : ℝ)]
      have h0_bd : z 0 ∈ Set.Ioo (1 / 8 : ℝ) (11 / 8) :=
        ⟨by linarith [(abs_lt.mp h0_le).1], by linarith [(abs_lt.mp h0_le).2]⟩
      have h1_bd : |z 1| < 31 / 16 := by
        have hm1 : z 1 ∈ Set.Ioo (-(3 * η_w)) (3 * η_w) := hw1 ▸ hm.2.1
        exact abs_lt.mpr ⟨by linarith [hm1.1], by linarith [hm1.2]⟩
      have h2_bd : |z 2| < 1 / 2 := by linarith
      have h3_bd : |z 3| < 1 := by
        have hm0 : z 3 ∈ Set.Ioo (4 * θ_start - η₃ - η₃) (4 * θ_half + η₃ + η₃) := hw0 ▸ hm.1
        exact abs_lt.mpr ⟨by linarith [hm0.1, (abs_le.mp hθst_abs).1],
          by linarith [hm0.2, (abs_le.mp hθh_abs).2]⟩
      exact ⟨h0_bd, h1_bd, h2_bd, h3_bd⟩
    change conj1.symm.toEquiv (g_sh_raw.toEquiv (conj1.toEquiv z)) = z
    rw [hgsh_id _ hnot]
    exact conj1.toEquiv.symm_apply_apply z
  have hgstretch_fix_out : ∀ z : Euc4, z ∉ U_supp → g_stretch.toEquiv z = z := by
    intro z hz
    apply hgst_id
    intro hm; apply hz
    refine ⟨⟨by linarith [hm.1.1], by linarith [hm.1.2]⟩, hm.2.1,
      abs_lt.mpr ⟨by linarith [hm.2.2.1.1], by linarith [hm.2.2.1.2]⟩,
      abs_lt.mpr ⟨by linarith [hm.2.2.2.1, (abs_le.mp hθh_abs).1],
        by linarith [hm.2.2.2.2, (abs_le.mp hθh_abs).2]⟩⟩
  have hgpush_fix_out : ∀ z : Euc4, z ∉ U_supp → g_push.toEquiv z = z := by
    intro z hz
    apply hgp_fix
    by_cases h0 : z 0 ≤ r_dock - 2 * η_r ∨ 1 + 2 * η_r ≤ z 0
    · left; exact swV3BGlue04Bump1D_eq_zero hηr0 (by rcases h0 with h | h <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)])
    · right
      have h0' : r_dock - 2 * η_r < z 0 ∧ z 0 < 1 + 2 * η_r := by
        simpa only [not_or, not_le] using h0
      by_cases h1 : |z 1| < 31 / 16
      · by_cases h2 : |z 2| < 4 * α_y
        · have h3 : z 3 ≤ 4 * θ_half - 2 * η₃ ∨ 4 * θ_half + 2 * η₃ ≤ z 3 := by
            by_contra hn
            have h3' : 4 * θ_half - 2 * η₃ < z 3 ∧ z 3 < 4 * θ_half + 2 * η₃ := by
              simpa only [not_or, not_le] using hn
            exact hz ⟨⟨by linarith [h0'.1], by linarith [h0'.2]⟩, h1,
              by linarith, abs_lt.mpr ⟨by linarith [(abs_le.mp hθh_abs).1], by linarith [(abs_le.mp hθh_abs).2]⟩⟩
          have h3z : swV3BGlue04Bump1D (4 * θ_half - η₃) (4 * θ_half + η₃) η₃ (z 3) = 0 :=
            swV3BGlue04Bump1D_eq_zero hη3_pos (by rcases h3 with h | h <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)])
          simp [A_push, h3z]
        · have h2' : z 2 ≤ -(2 * α_y) - 2 * α_y ∨ 2 * α_y + 2 * α_y ≤ z 2 := by
            have := not_lt.mp h2; rcases le_abs.mp this with h | h <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
          simp [A_push, swV3BGlue04Bump1D_eq_zero (by positivity) h2']
      · have h1' : z 1 ≤ -R_b - δ_w3 ∨ R_b + δ_w3 ≤ z 1 := by
          have := not_lt.mp h1; dsimp only [δ_w3]
          rcases le_abs.mp this with h | h <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
        simp [A_push, swV3BGlue04Bump1D_eq_zero hδw3_pos h1']
  have hgtot_fix_out : ∀ z : Euc4, z ∉ U_supp → g_total.toEquiv z = z := fun z hz => by
    change g_push.toEquiv (g_stretch.toEquiv (g_shift.toEquiv z)) = z
    rw [hgshift_fix_out z hz, hgstretch_fix_out z hz, hgpush_fix_out z hz]
  obtain ⟨hFm_cd, hFm_bij, hFm_inj, _, _⟩ :=
    sub24Seal06_realWallChart_regular_embedding Qv hLift hCorner l_y
      (θ := 0) (θ₀ := θ₀) (e := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Φ_push, hΦ_on, hΦ_out, hΦ_maps⟩ :=
    exists_smoothDiffeo4D_of_compact_supported sub24Seal06WallBox_isOpen hUsupp_open hKsupp_cpt
      hUK hK_box hFm_cd hFm_bij hFm_inj g_total hgtot_fix_out
  have hseg_strict : Real.sqrt (1 - Real.sin θ_half ^ 2) / s_w < r_wall := by
    have hsqrt_le : Real.sqrt (1 - Real.sin θ_half ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith [sq_nonneg (Real.sin θ_half)]
    dsimp only [s_w]
    calc Real.sqrt (1 - Real.sin θ_half ^ 2) / ((7 / 4 : ℝ) / R_out)
        ≤ 1 / ((7 / 4 : ℝ) / R_out) := div_le_div_of_nonneg_right hsqrt_le (by positivity)
      _ = (4 / 7 : ℝ) * R_out := by field_simp [hRo0.ne']
      _ < r_wall := by linarith
  have hBounds : ∀ u ∈ Metric.closedBall c R_out,
      0 < 1 + s_r * (u 0 - c 0) ∧ 1 + s_r * (u 0 - c 0) ≤ 3 / 2 ∧ |s_w * (u 1 - c 1)| ≤ 2 := by
    intro u hu
    have hnorm : ‖u - c‖ ≤ R_out := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hu0 : |u 0 - c 0| ≤ R_out :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c) (0 : Fin 2)).trans hnorm
    have hu1 : |u 1 - c 1| ≤ R_out :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c) (1 : Fin 2)).trans hnorm
    have hsr_bd : |s_r * (u 0 - c 0)| ≤ η_r := by
      rw [abs_mul, abs_of_pos hsr0]; dsimp only [s_r]
      exact (mul_le_mul_of_nonneg_left hu0 (div_nonneg hηr0.le hRo0.le)).trans_eq (by field_simp [hRo0.ne'])
    have hsw_bd : |s_w * (u 1 - c 1)| ≤ 7 / 4 := by
      rw [abs_mul, abs_of_pos hsw0]; dsimp only [s_w]
      exact (mul_le_mul_of_nonneg_left hu1 (by positivity)).trans_eq (by field_simp [hRo0.ne'])
    exact ⟨by linarith [(abs_le.mp hsr_bd).1], by linarith [(abs_le.mp hsr_bd).2], by linarith⟩
  refine ⟨U_supp, Φ_push, hUsupp_open, hUK.trans hK_box, hΦ_out, hΦ_maps,
    he0, he_abs, hθh_bd, he_4, hsr0, hsw0, hseg_strict, hBounds, ?_, ?_⟩
  · intro u hu n
    have hnorm : ‖u - c‖ ≤ R_out := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hu0 : |u 0 - c 0| ≤ R_out :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c) (0 : Fin 2)).trans hnorm
    have hu1 : |u 1 - c 1| ≤ R_out :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - c) (1 : Fin 2)).trans hnorm
    have hn0 : |n.1 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le n.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp n.2)
    have hn1 : |n.1 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le n.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp n.2)
    have hdx0 : |s_r * (u 0 - c 0)| ≤ η_r := by
      rw [abs_mul, abs_of_pos hsr0]; dsimp only [s_r]
      exact (mul_le_mul_of_nonneg_left hu0 (div_nonneg hηr0.le hRo0.le)).trans_eq (by field_simp [hRo0.ne'])
    have hdw1 : |(η_w / R_out) * (u 1 - c 1)| ≤ η_w := by
      rw [abs_mul, abs_of_pos (div_pos hηw0 hRo0)]
      exact (mul_le_mul_of_nonneg_left hu1 (div_nonneg hηw0.le hRo0.le)).trans_eq (by field_simp [hRo0.ne'])
    have h4en0 : |4 * e * n.1 0| ≤ 2 * α_y := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * e)]
      have : 4 * e = 2 * α_y := by dsimp only [e]; ring
      rw [this]; exact mul_le_of_le_one_right (by positivity) hn0
    have h4en1 : |4 * e * n.1 1| ≤ η₃ := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * e)]
      have : 4 * e = η₃ := by dsimp only [e, η₃]; ring
      rw [this]; exact mul_le_of_le_one_right hη3_pos.le hn1
    let z0 : Euc4 := WithLp.toLp 2 ![r_dock + s_r * (u 0 - c 0), (η_w / R_out) * (u 1 - c 1),
      4 * e * n.1 0, 4 * θ_start + 4 * e * n.1 1]
    have hz0_K : z0 ∈ K_supp := by
      refine ⟨⟨by change 1 / 8 ≤ r_dock + s_r * (u 0 - c 0); linarith [(abs_le.mp hdx0).1],
        by change r_dock + s_r * (u 0 - c 0) ≤ 11 / 8; linarith [(abs_le.mp hdx0).2]⟩,
        by change |(η_w / R_out) * (u 1 - c 1)| ≤ 31 / 16; linarith,
        by change |4 * e * n.1 0| ≤ 1 / 2; linarith,
        by change |4 * θ_start + 4 * e * n.1 1| ≤ 1
           exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith)⟩
    rw [hΦ_on z0 hz0_K]
    let z1 : Euc4 := WithLp.toLp 2 ![r_dock + s_r * (u 0 - c 0), (η_w / R_out) * (u 1 - c 1),
      4 * e * n.1 0, 4 * θ_half + 4 * e * n.1 1]
    have hstep1 : g_shift.toEquiv z0 = z1 := by
      let w02 : Euc 2 := WithLp.toLp 2 ![4 * e * n.1 0, s_r * (u 0 - c 0)]
      have hw02_le : ‖w02‖ ≤ r_02_in := by
        have hsq : ‖w02‖ ^ 2 ≤ (2 * α_y) ^ 2 + η_r ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [w02, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
          nlinarith [abs_nonneg (4 * e * n.1 0), abs_nonneg (s_r * (u 0 - c 0))]
        dsimp only [r_02_in]
        nlinarith [norm_nonneg w02, mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * α_y) hηr0.le]
      have hcz0 : conj1.toEquiv z0 = WithLp.toLp 2 ![4 * θ_start + 4 * e * n.1 1,
          (η_w / R_out) * (u 1 - c 1), w02 0, w02 1] := by
        ext i; fin_cases i
        · change (z0 - WithLp.toLp 2 ![r_dock, 0, 0, 0]) 3 = 4 * θ_start + 4 * e * n.1 1; simp [z0]
        · change (z0 - WithLp.toLp 2 ![r_dock, 0, 0, 0]) 1 = (η_w / R_out) * (u 1 - c 1); simp [z0]
        · change (z0 - WithLp.toLp 2 ![r_dock, 0, 0, 0]) 2 = w02 0; simp [z0, w02]
        · change (z0 - WithLp.toLp 2 ![r_dock, 0, 0, 0]) 0 = w02 1; simp [z0, w02]
      change conj1.symm.toEquiv (g_sh_raw.toEquiv (conj1.toEquiv z0)) = z1
      rw [hcz0, hgsh_plat (4 * e * n.1 1) ((η_w / R_out) * (u 1 - c 1)) w02 h4en1 (by linarith) hw02_le]
      ext i; fin_cases i
      · change w02 1 + r_dock = r_dock + s_r * (u 0 - c 0); simp [w02]; ring
      · change (η_w / R_out) * (u 1 - c 1) + 0 = (η_w / R_out) * (u 1 - c 1); ring
      · change w02 0 + 0 = 4 * e * n.1 0; simp [w02]
      · change (4 * θ_half + 4 * e * n.1 1) + 0 = 4 * θ_half + 4 * e * n.1 1; ring
    let z2 : Euc4 := WithLp.toLp 2 ![r_dock + s_r * (u 0 - c 0), s_w * (u 1 - c 1) / Real.cos θ_half,
      4 * e * n.1 0, 4 * θ_half + 4 * e * n.1 1]
    have hstep2 : g_stretch.toEquiv z1 = z2 := by
      have hlam_Rb : lam * R_b = η_w := by dsimp only [lam]; field_simp [show R_b ≠ 0 by linarith]
      have hst := hgst_plat z1
        ⟨by change r_dock - η_r ≤ r_dock + s_r * (u 0 - c 0); linarith [(abs_le.mp hdx0).1],
         by change r_dock + s_r * (u 0 - c 0) ≤ r_dock + η_r; linarith [(abs_le.mp hdx0).2]⟩
        (by change |(η_w / R_out) * (u 1 - c 1)| ≤ lam * R_b; rw [hlam_Rb]; exact hdw1)
        (abs_le.mp h4en0)
        ⟨by change 4 * θ_half - η₃ ≤ 4 * θ_half + 4 * e * n.1 1; linarith [(abs_le.mp h4en1).1],
         by change 4 * θ_half + 4 * e * n.1 1 ≤ 4 * θ_half + η₃; linarith [(abs_le.mp h4en1).2]⟩
      rw [hst]
      ext i; fin_cases i
      · rfl
      · change lam⁻¹ * ((η_w / R_out) * (u 1 - c 1)) = s_w * (u 1 - c 1) / Real.cos θ_half
        dsimp only [lam, R_b, s_w]
        field_simp [hηw0.ne', hRo0.ne', hcos_h_pos.ne']
      · rfl
      · rfl
    let z3 : Euc4 := WithLp.toLp 2 ![1 + s_r * (u 0 - c 0), s_w * (u 1 - c 1) / Real.cos θ_half,
      4 * e * n.1 0, 4 * θ_half + 4 * e * n.1 1]
    have hstep3 : g_push.toEquiv z2 = z3 := by
      have hsw_le : |s_w * (u 1 - c 1) / Real.cos θ_half| ≤ R_b := by
        rw [abs_div, abs_of_pos hcos_h_pos, abs_mul, abs_of_pos hsw0]
        dsimp only [s_w, R_b]
        exact div_le_div_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hu1 (by positivity)).trans_eq (by field_simp [hRo0.ne']))
          hcos_h_pos.le
      have hAz2 : A_push z2 = 1 := by
        change swV3BGlue04Bump1D (-R_b) R_b δ_w3 (s_w * (u 1 - c 1) / Real.cos θ_half) *
          swV3BGlue04Bump1D (-(2 * α_y)) (2 * α_y) (2 * α_y) (4 * e * n.1 0) *
          swV3BGlue04Bump1D (4 * θ_half - η₃) (4 * θ_half + η₃) η₃ (4 * θ_half + 4 * e * n.1 1) = 1
        rw [swV3BGlue04Bump1D_eq_one hδw3_pos (abs_le.mp hsw_le).1 (abs_le.mp hsw_le).2,
          swV3BGlue04Bump1D_eq_one (by positivity) (abs_le.mp h4en0).1 (abs_le.mp h4en0).2,
          swV3BGlue04Bump1D_eq_one hη3_pos (by linarith [(abs_le.mp h4en1).1]) (by linarith [(abs_le.mp h4en1).2]),
          mul_one, mul_one]
      have hpu := hgp_plat (r_dock - η_r) (1 + η_r)
        (fun t ht => swV3BGlue04Bump1D_eq_one hηr0 ht.1 ht.2) z2
        (by change r_dock - η_r ≤ r_dock + s_r * (u 0 - c 0); linarith [(abs_le.mp hdx0).1])
        (by change r_dock + s_r * (u 0 - c 0) ≤ 1 + η_r; linarith [(abs_le.mp hdx0).2])
        (by change r_dock - η_r ≤ (r_dock + s_r * (u 0 - c 0)) + (1 - r_dock) * A_push z2
            rw [hAz2]; linarith [(abs_le.mp hdx0).1])
        (by change (r_dock + s_r * (u 0 - c 0)) + (1 - r_dock) * A_push z2 ≤ 1 + η_r
            rw [hAz2]; linarith [(abs_le.mp hdx0).2])
      rw [hpu]
      ext i; fin_cases i
      · change (r_dock + s_r * (u 0 - c 0)) + (1 - r_dock) * A_push z2 = 1 + s_r * (u 0 - c 0)
        rw [hAz2]; ring
      · rfl
      · rfl
      · rfl
    have hgtot_eq : g_total.toEquiv z0 = z3 := by
      change g_push.toEquiv (g_stretch.toEquiv (g_shift.toEquiv z0)) = z3
      rw [hstep1, hstep2, hstep3]
    rw [hgtot_eq]
    unfold swBBPush04AffineRealWall
    have hcoords : WithLp.toLp 2 ![1 + s_r * ((euc2ProdToEuc4 (u, n.1)) 0 - c 0),
        s_w * ((euc2ProdToEuc4 (u, n.1)) 1 - c 1),
        (euc2ProdToEuc4 (u, n.1)) 2, (euc2ProdToEuc4 (u, n.1)) 3] =
        WithLp.toLp 2 ![1 + s_r * (u 0 - c 0), s_w * (u 1 - c 1), n.1 0, n.1 1] := by
      ext i; fin_cases i <;> rfl
    have hz3_eq : z3 = WithLp.toLp 2 ![1 + s_r * (u 0 - c 0),
        s_w * (u 1 - c 1) / Real.cos θ_half, 4 * e * n.1 0, 4 * (θ_half + e * n.1 1)] := by
      ext i; fin_cases i
      · rfl
      · rfl
      · rfl
      · change 4 * θ_half + 4 * e * n.1 1 = 4 * (θ_half + e * n.1 1); ring
    have hmaster := swP1LinkA_realWallChart_eq_master Qv l_y θ_half θ₀ e
      (1 + s_r * (u 0 - c 0)) (s_w * (u 1 - c 1)) (n.1 0) (n.1 1)
    rw [hcoords, hmaster]
    dsimp only [F_master]
    rw [hz3_eq]
  · intro u hu n
    obtain ⟨hru0, hru32, hw2⟩ := hBounds u hu
    have hcoords : swBBPush04AffineRealWall Qv l_y θ_half θ₀ e s_r s_w c (euc2ProdToEuc4 (u, n.1)) =
        swCaseAAltRealWallChart Qv l_y θ_half θ₀ e
          (WithLp.toLp 2 ![1 + s_r * (u 0 - c 0), s_w * (u 1 - c 1), n.1 0, n.1 1]) := by
      unfold swBBPush04AffineRealWall; rfl
    have hRW := swRootWire_halfOffset_fullFiber_avoids_parBdry_B Qv hLift hCorner S1
      k_y j_y l_y sgn_y hk hClear (θ₀ := θ₀) he_abs hru0 hru32 hw2 n hpar
    dsimp only at hRW ⊢
    rw [hcoords]
    refine ⟨hRW.1.trans ?_, hRW.2.2⟩
    constructor
    · rintro ⟨h1, h2⟩
      have hu0_eq : u 0 = c 0 := by
        have : s_r * (u 0 - c 0) = 0 := by linarith
        rcases mul_eq_zero.mp this with hs0 | hsub
        · exact (hsr0.ne' hs0).elim
        · linarith
      exact ⟨hu0_eq, h2⟩
    · rintro ⟨hu0_eq, h2⟩
      exact ⟨by rw [hu0_eq, sub_self, mul_zero, add_zero], h2⟩

end HalfOffsetFingerPush

#print axioms Poincare4DModern.Core.swP1LinkA_halfOffset_3step_push_diffeo4D

end Poincare4DModern.Core
