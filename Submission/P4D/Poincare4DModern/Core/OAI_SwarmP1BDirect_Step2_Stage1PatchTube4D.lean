import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_CollarPush4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_InitialCaps4D
import Submission.P4D.Poincare4DModern.Core.OAIV3ParallelDualShift4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_ThinFToSeal_CleanPipe4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 4A-2a: Stage-1 Flat Patch Disc & Single-Hit Tubing (`OAI_SwarmP1BDirect_Step2_Stage1PatchTube4D`)

Provides:
1. `p1bStep2_squashToBall`: global `C^∞` map `Euc2 → Euc2` equal to `id` on an open neighborhood
   of `ClosedD2` and mapping all of `Euc2` strictly inside `ball 0 r_lim` for any `r_lim > 1`.
2. `p1bStep2_stage1_patchDisc`: builds the globally smooth affine Stage-1 flat product patch disc
   `F : CInfFramedDisc b_F` inside `(D.G_W l).stage1.baseMap` over `closedBall (D.Q.hitBase l) ((7/8) * D.Q.patchRadius l)`,
   with `range F.framing ⊆ (E l).T6.Φ '' (E l).T6.W ∩ interior (D.N₀ l)`, exact core/baseCarrier
   characterization `range F.framing ∩ (E l).T6.baseCarrier ⊆ range F.core`, and full `bijective_fderiv`.
3. `p1bStep2_tube_single_flatPatch_hit`: tubes a single transverse Stage-1 flat-patch crossing `y_D`
   of an arbitrary regular `SmoothCap4D b_C` (NO self-transversality or triple-freeness required!)
   into a parallel shifted dual sphere `(Q'.dual l)` via `swarmW12_exists_clean_pipeData_along_arc` +
   `swarmW04CMultiTube`, eliminating `y_D` cleanly while fixing `extMap` identically outside
   `ball y_D r_supp` (preserving collar germ and all other Stage-1 hits verbatim) and keeping the
   entire new tube + dual sphere disjoint from `(E l).T6.baseCarrier`, `C_avoid`, and `OG.obstacleWExt`!

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

open private cinfFramedDisc_of_global_smooth_l4 from Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D

/-! ## Section 1 — Smooth Ball Squash & Stage-1 Flat Product Patch Disc -/

section Stage1PatchDisc

/-- Global `C^∞` map `Euc2 → Euc2` equal to `id` on `{‖u‖^2 ≤ 1 + (r_lim^2 - 1)/4}` (an open
neighborhood of `ClosedD2`) and mapping ALL of `Euc2` into `ball 0 r_lim` for any `1 < r_lim`. -/
def p1bStep2_squashToBall (r_lim : ℝ) (u : Euc2) : Euc2 :=
  let δ : ℝ := (r_lim ^ 2 - 1) / 4
  let a : ℝ := 1 + δ
  (Real.sqrt (1 + Real.smoothTransition ((‖u‖ ^ 2 - a) / δ) * (‖u‖ ^ 2 / a)))⁻¹ • u

lemma p1bStep2_squashToBall_den_ge_one {r_lim : ℝ} (hr : 1 < r_lim) (u : Euc2) :
    let δ : ℝ := (r_lim ^ 2 - 1) / 4
    let a : ℝ := 1 + δ
    1 ≤ 1 + Real.smoothTransition ((‖u‖ ^ 2 - a) / δ) * (‖u‖ ^ 2 / a) := by
  intro δ a
  have hδ : 0 < δ := by dsimp [δ]; nlinarith
  have ha : 0 < a := by dsimp [a]; linarith
  have hnn : 0 ≤ Real.smoothTransition ((‖u‖ ^ 2 - a) / δ) * (‖u‖ ^ 2 / a) :=
    mul_nonneg (Real.smoothTransition.nonneg _) (div_nonneg (sq_nonneg _) ha.le)
  linarith

lemma p1bStep2_squashToBall_contDiff {r_lim : ℝ} (hr : 1 < r_lim) :
    ContDiff ℝ ∞ (p1bStep2_squashToBall r_lim) := by
  unfold p1bStep2_squashToBall
  dsimp only
  let δ : ℝ := (r_lim ^ 2 - 1) / 4
  let a : ℝ := 1 + δ
  have hnsq : ContDiff ℝ ∞ (fun u : Euc2 => ‖u‖ ^ 2) := by
    have hEq : (fun u : Euc2 => ‖u‖ ^ 2) = fun u => u 0 ^ 2 + u 1 ^ 2 := by
      funext u; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hEq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  have hden : ContDiff ℝ ∞ (fun u : Euc2 => 1 + Real.smoothTransition ((‖u‖ ^ 2 - a) / δ) * (‖u‖ ^ 2 / a)) :=
    contDiff_const.add ((Real.smoothTransition.contDiff.comp ((hnsq.sub contDiff_const).div_const δ)).mul
      (hnsq.div_const a))
  have hpos : ∀ u : Euc2, 0 < 1 + Real.smoothTransition ((‖u‖ ^ 2 - a) / δ) * (‖u‖ ^ 2 / a) := fun u =>
    lt_of_lt_of_le zero_lt_one (p1bStep2_squashToBall_den_ge_one hr u)
  exact ((hden.sqrt fun u => (hpos u).ne').inv fun u => (Real.sqrt_pos.mpr (hpos u)).ne').smul contDiff_id

lemma p1bStep2_squashToBall_eq_self {r_lim : ℝ} (hr : 1 < r_lim) {u : Euc2}
    (hu : ‖u‖ ^ 2 ≤ 1 + (r_lim ^ 2 - 1) / 4) :
    p1bStep2_squashToBall r_lim u = u := by
  unfold p1bStep2_squashToBall
  dsimp only
  have hδ : 0 < (r_lim ^ 2 - 1) / 4 := by nlinarith
  have hle : (‖u‖ ^ 2 - (1 + (r_lim ^ 2 - 1) / 4)) / ((r_lim ^ 2 - 1) / 4) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [Real.smoothTransition.zero_of_nonpos hle, zero_mul, add_zero, Real.sqrt_one, inv_one, one_smul]

lemma p1bStep2_squashToBall_norm_lt {r_lim : ℝ} (hr : 1 < r_lim) (u : Euc2) :
    ‖p1bStep2_squashToBall r_lim u‖ < r_lim := by
  unfold p1bStep2_squashToBall
  dsimp only
  set δ : ℝ := (r_lim ^ 2 - 1) / 4
  set a : ℝ := 1 + δ
  have hδ : 0 < δ := by dsimp [δ]; nlinarith
  have ha : 0 < a := by dsimp [a]; linarith
  have ha_lt : a + δ < r_lim ^ 2 := by dsimp [a, δ]; nlinarith
  have hden_ge := p1bStep2_squashToBall_den_ge_one hr u
  have hden_pos : 0 < 1 + Real.smoothTransition ((‖u‖ ^ 2 - a) / δ) * (‖u‖ ^ 2 / a) :=
    lt_of_lt_of_le zero_lt_one hden_ge
  have hsq : ‖(Real.sqrt (1 + Real.smoothTransition ((‖u‖ ^ 2 - a) / δ) * (‖u‖ ^ 2 / a)))⁻¹ • u‖ ^ 2 =
      ‖u‖ ^ 2 / (1 + Real.smoothTransition ((‖u‖ ^ 2 - a) / δ) * (‖u‖ ^ 2 / a)) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt hden_pos.le, inv_mul_eq_div]
  have hsq_lt : ‖(Real.sqrt (1 + Real.smoothTransition ((‖u‖ ^ 2 - a) / δ) * (‖u‖ ^ 2 / a)))⁻¹ • u‖ ^ 2 <
      r_lim ^ 2 := by
    rw [hsq, div_lt_iff₀ hden_pos]
    by_cases hle : ‖u‖ ^ 2 ≤ a + δ
    · calc ‖u‖ ^ 2 ≤ a + δ := hle
        _ < r_lim ^ 2 := ha_lt
        _ = r_lim ^ 2 * 1 := (mul_one _).symm
        _ ≤ r_lim ^ 2 * (1 + Real.smoothTransition ((‖u‖ ^ 2 - a) / δ) * (‖u‖ ^ 2 / a)) :=
          mul_le_mul_of_nonneg_left hden_ge (sq_nonneg _)
    · push Not at hle
      have hge1 : 1 ≤ (‖u‖ ^ 2 - a) / δ := (one_le_div hδ).mpr (by linarith)
      rw [Real.smoothTransition.one_of_one_le hge1, one_mul]
      have hlt_a : ‖u‖ ^ 2 < a * (1 + ‖u‖ ^ 2 / a) := by field_simp [ha.ne']; linarith
      calc ‖u‖ ^ 2 < a * (1 + ‖u‖ ^ 2 / a) := hlt_a
        _ ≤ r_lim ^ 2 * (1 + ‖u‖ ^ 2 / a) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith [norm_nonneg ((Real.sqrt (1 + Real.smoothTransition ((‖u‖ ^ 2 - a) / δ) * (‖u‖ ^ 2 / a)))⁻¹ • u)]

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

/-- **Stage-1 Flat Product Patch Disc (`p1bStep2_stage1_patchDisc`)**:
Builds the globally smooth affine framed disc `F : CInfFramedDisc b_F` inside `(D.G_W l).stage1.baseMap`
covering `closedBall (D.Q.hitBase l) ((7 / 8) * D.Q.patchRadius l)` with shrunk normal radius
`r_v ∈ (0, 1]` so that:
- `F.extMap (u, v) = S1.baseMap (hitBase l + R_p • u, r_v • v)` on an open neighborhood of `StandardHandle`,
- `range F.framing ⊆ E.T6.Φ '' E.T6.W ∩ interior (D.N₀ l)` and `Disjoint (range F.framing) OG.obstacleWExt`,
- `F.framing` is globally injective with full `bijective_fderiv`,
- `range F.core ⊆ E.T6.Φ '' r₁.surface.image` and `range F.framing ∩ E.T6.baseCarrier ⊆ range F.core`! -/
theorem p1bStep2_stage1_patchDisc
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {l : OG.κ} (E : P1BDirectRerootedSixLevelExtra D H5 l)
    {r₁ : TowerStage .uncapped} {h₁ : r₁.Outlet → Tower}
    (hT : E.T6.tower = Tower.attach r₁ h₁) :
    let R_p : ℝ := (7 / 8 : ℝ) * D.Q.patchRadius l
    ∃ (r_v : ℝ) (b_F : FramedDiskBoundary M OG.obstacleWExt) (F : CInfFramedDisc b_F),
      0 < r_v ∧ r_v ≤ 1 ∧
      (∀ p : StandardHandle, F.framing p =
        (D.G_W l).stage1.baseMap (euc2ProdToEuc4 (D.Q.hitBase l + R_p • p.1.1, r_v • p.2.1))) ∧
      (∀ u : ClosedD2, F.core u =
        (D.G_W l).stage1.baseMap (euc2ProdToEuc4 (D.Q.hitBase l + R_p • u.1, 0))) ∧
      (∀ u v : Euc2, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        F.extMap (euc2ProdToEuc4 (u, v)) =
          (D.G_W l).stage1.baseMap (euc2ProdToEuc4 (D.Q.hitBase l + R_p • u, r_v • v))) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p))) ∧
      Function.Injective F.framing ∧
      range F.framing ⊆ E.T6.Φ '' E.T6.W ∩ interior (D.N₀ l) ∧
      range F.framing ⊆ range (D.Q.dual l).framing ∧
      range F.core ⊆ E.T6.Φ '' r₁.surface.image ∧
      range F.framing ∩ E.T6.baseCarrier ⊆ range F.core := by
  intro R_p
  let S1 := (D.G_W l).stage1
  let c : Euc2 := D.Q.hitBase l
  have hR_pos : 0 < D.Q.patchRadius l := D.Q.patchRadius_pos l
  have hRp_pos : 0 < R_p := mul_pos (by norm_num) hR_pos
  have hRp_lt : R_p < D.Q.patchRadius l := by dsimp [R_p]; linarith
  -- Every `(c + w, v)` with `‖w‖ ≤ D.Q.patchRadius l, ‖v‖ ≤ 1` lies in `puncturedDiscBase` & `range (D.Q.dual l).framing`.
  have hInPatch (w v : Euc2) (hw : ‖w‖ ≤ D.Q.patchRadius l) (hv : ‖v‖ ≤ 1) :
      S1.baseMap (euc2ProdToEuc4 (c + w, v)) ∈ range (D.Q.dual l).framing ∧
      euc2ProdToEuc4 (c + w, v) ∈ handleToEuc4 '' puncturedDiscBase S1.toThickened.genus S1.genus_pos := by
    let v_p : ClosedD2 := ⟨(D.Q.patchRadius l)⁻¹ • w, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), inv_mul_eq_div, div_le_one hR_pos]; exact hw)⟩
    let u_p : ClosedD2 := ⟨v, mem_closedBall_zero_iff.mpr hv⟩
    have hw_eq : c + D.Q.patchRadius l • v_p.1 = c + w := by
      dsimp [v_p, c]; rw [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
    have hdual : S1.baseMap (euc2ProdToEuc4 (c + w, v)) = (D.Q.dual l).framing (D.Q.patch l u_p, v_p) := by
      rw [D.Q.product_patch l u_p v_p, hw_eq]
    have hstr := D.Q.patchBase_strict l v_p
    rw [hw_eq] at hstr
    refine ⟨⟨(D.Q.patch l u_p, v_p), hdual.symm⟩,
      ⟨(⟨c + w, mem_closedBall_zero_iff.mpr hstr.1.le⟩, u_p), fun j => (hstr.2 j).le, rfl⟩⟩
  -- Find `r_v ∈ (0, 1]` so the normal box lands inside the open set `E.T6.Φ '' E.T6.W`.
  have hW_openM : IsOpen (E.T6.Φ '' E.T6.W) := E.T6.openV
  have hCore_in_W : ∀ u ∈ Metric.closedBall (0 : Euc2) 1,
      S1.baseMap (euc2ProdToEuc4 (c + R_p • u, 0)) ∈ E.T6.Φ '' E.T6.W := fun u hu => by
    have hnorm : ‖(c + R_p • u) - c‖ ≤ D.Q.patchRadius l := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hRp_pos.le]
      nlinarith [mem_closedBall_zero_iff.mp hu]
    have hr1 : S1.baseMap (euc2ProdToEuc4 (c + R_p • u, 0)) ∈ E.T6.Φ '' r₁.surface.image :=
      (E.stage1_patch_core_iff r₁ h₁ hT (c + R_p • u) 0 hnorm (by simp)).mpr rfl
    have hsub : r₁.surface.image ⊆ E.T6.W := by
      have hsup : r₁.surface.image ⊆ E.T6.tower.support := by
        rw [hT, Tower.support, r₁.support_of_single_sheet (by simp)]; exact subset_union_left
      exact hsup.trans (subset_union_left.trans E.T6.base_sub)
    exact image_mono hsub hr1
  have hRaw_dom : ∀ u v : Euc2, ‖u‖ ≤ 8 / 7 → ‖v‖ ≤ 1 →
      euc2ProdToEuc4 (c + R_p • u, v) ∈ S1.baseOpenDom := fun u v hu hv => by
    have hw : ‖R_p • u‖ ≤ D.Q.patchRadius l := by
      rw [norm_smul, Real.norm_of_nonneg hRp_pos.le]; dsimp [R_p]; nlinarith
    exact S1.base_subset_dom (hInPatch (R_p • u) v hw hv).2
  let K0 : Set (Euc2 × Euc2) := Metric.closedBall (0 : Euc2) 1 ×ˢ {(0 : Euc2)}
  have hK0_cpt : IsCompact K0 := (isCompact_closedBall _ _).prod isCompact_singleton
  have hU_open : IsOpen (euc2ProdToEuc4 ⁻¹' (S1.baseOpenDom ∩ (S1.baseMap ⁻¹' (E.T6.Φ '' E.T6.W)))) :=
    (S1.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage S1.isOpen_baseOpenDom hW_openM).preimage
      euc2ProdToEuc4CLM.continuous
  let aff : Euc2 × Euc2 → Euc2 × Euc2 := fun p => (c + R_p • p.1, p.2)
  have haff_cont : Continuous aff :=
    (continuous_const.add (continuous_const_smul R_p |>.comp continuous_fst)).prodMk continuous_snd
  have hK0_sub : K0 ⊆ aff ⁻¹' (euc2ProdToEuc4 ⁻¹' (S1.baseOpenDom ∩ S1.baseMap ⁻¹' (E.T6.Φ '' E.T6.W))) := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩; have hv0 : v = 0 := hv; subst hv0
    exact ⟨hRaw_dom u 0 ((mem_closedBall_zero_iff.mp hu).trans (by norm_num)) (by simp), hCore_in_W u hu⟩
  obtain ⟨r_w, hr_w_pos, hr_w_sub⟩ := hK0_cpt.exists_thickening_subset_open (hU_open.preimage haff_cont) hK0_sub
  let r_v : ℝ := min 1 (r_w / 2)
  have hrv_pos : 0 < r_v := lt_min zero_lt_one (half_pos hr_w_pos)
  have hrv_le1 : r_v ≤ 1 := min_le_left _ _
  let K_box : Set (Euc2 × Euc2) := Metric.closedBall (0 : Euc2) 1 ×ˢ Metric.closedBall (0 : Euc2) 1
  have hKbox_cpt : IsCompact K_box := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  let affV : Euc2 × Euc2 → Euc4 := fun p => euc2ProdToEuc4 (c + R_p • p.1, r_v • p.2)
  have haffV_cd : ContDiff ℝ ∞ affV :=
    euc2ProdToEuc4CLM.contDiff.comp
      ((contDiff_const.add (contDiff_fst.const_smul R_p)).prodMk (contDiff_snd.const_smul r_v))
  have hKbox_dom : K_box ⊆ affV ⁻¹' S1.baseOpenDom := fun ⟨u, v⟩ ⟨hu, hv⟩ =>
    hRaw_dom u (r_v • v) ((mem_closedBall_zero_iff.mp hu).trans (by norm_num)) (by
      rw [norm_smul, Real.norm_of_nonneg hrv_pos.le]; nlinarith [mem_closedBall_zero_iff.mp hv])
  obtain ⟨δ_dom, hδ_dom_pos, hδ_dom_sub⟩ :=
    hKbox_cpt.exists_thickening_subset_open (S1.isOpen_baseOpenDom.preimage haffV_cd.continuous) hKbox_dom
  let r_lim : ℝ := min (1 + δ_dom / 2) (8 / 7)
  have hr_lim_gt1 : 1 < r_lim := lt_min (by linarith) (by norm_num)
  have hproj_close (x : Euc2) (hx : ‖x‖ < r_lim) :
      ∃ x' ∈ Metric.closedBall (0 : Euc2) 1, dist x x' < δ_dom := by
    by_cases h : ‖x‖ ≤ 1
    · exact ⟨x, mem_closedBall_zero_iff.mpr h, by rw [dist_self]; exact hδ_dom_pos⟩
    · have hpos : 0 < ‖x‖ := lt_trans zero_lt_one (not_le.mp h)
      refine ⟨‖x‖⁻¹ • x, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']), ?_⟩
      have hsub : x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x := by rw [sub_smul, one_smul]
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by
        have : ‖x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (not_le.mp h).le; linarith),
        sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
      linarith [min_le_left (1 + δ_dom / 2) (8 / 7 : ℝ)]
  have hBall_dom (u v : Euc2) (hu : ‖u‖ < r_lim) (hv : ‖v‖ < r_lim) : affV (u, v) ∈ S1.baseOpenDom := by
    obtain ⟨u', hu', hdu⟩ := hproj_close u hu
    obtain ⟨v', hv', hdv⟩ := hproj_close v hv
    exact hδ_dom_sub (Metric.mem_thickening_iff.mpr ⟨(u', v'), ⟨hu', hv'⟩, by rw [Prod.dist_eq]; exact max_lt hdu hdv⟩)
  let E_F : Euc4 → M := fun z =>
    S1.baseMap (affV (p1bStep2_squashToBall r_lim (euc4ToEuc2Prod z).1,
      p1bStep2_squashToBall r_lim (euc4ToEuc2Prod z).2))
  have hEF_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_F := by
    let g_in : Euc4 → Euc4 := fun z =>
      affV (p1bStep2_squashToBall r_lim (euc4ToEuc2Prod z).1,
        p1bStep2_squashToBall r_lim (euc4ToEuc2Prod z).2)
    have hg_cd : ContDiff ℝ ∞ g_in :=
      haffV_cd.comp (((p1bStep2_squashToBall_contDiff hr_lim_gt1).comp euc4FstCLM.contDiff).prodMk
        ((p1bStep2_squashToBall_contDiff hr_lim_gt1).comp euc4SndCLM.contDiff))
    exact S1.contMDiffOn_baseMap.comp_contMDiff hg_cd.contMDiff fun z =>
      hBall_dom _ _ (p1bStep2_squashToBall_norm_lt hr_lim_gt1 _) (p1bStep2_squashToBall_norm_lt hr_lim_gt1 _)
  have hEF_eq_box (u v : Euc2) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
      E_F (euc2ProdToEuc4 (u, v)) = S1.baseMap (euc2ProdToEuc4 (c + R_p • u, r_v • v)) := by
    have hδ_pos : 0 < (r_lim ^ 2 - 1) / 4 := by nlinarith
    have hu2 : ‖u‖ ^ 2 ≤ 1 + (r_lim ^ 2 - 1) / 4 := by nlinarith [norm_nonneg u]
    have hv2 : ‖v‖ ^ 2 ≤ 1 + (r_lim ^ 2 - 1) / 4 := by nlinarith [norm_nonneg v]
    simp only [E_F, euc4ToEuc2Prod_euc2ProdToEuc4, p1bStep2_squashToBall_eq_self hr_lim_gt1 hu2,
      p1bStep2_squashToBall_eq_self hr_lim_gt1 hv2, affV]
  have hEF_in_dual (p : StandardHandle) : E_F (handleToEuc4 p) ∈ range (D.Q.dual l).framing := by
    rw [handleToEuc4, hEF_eq_box p.1.1 p.2.1 (mem_closedBall_zero_iff.mp p.1.2) (mem_closedBall_zero_iff.mp p.2.2)]
    exact (hInPatch (R_p • p.1.1) (r_v • p.2.1) (by rw [norm_smul, Real.norm_of_nonneg hRp_pos.le]; nlinarith [mem_closedBall_zero_iff.mp p.1.2])
      (by rw [norm_smul, Real.norm_of_nonneg hrv_pos.le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2])).1
  have hEF_in_W (p : StandardHandle) : E_F (handleToEuc4 p) ∈ E.T6.Φ '' E.T6.W := by
    rw [handleToEuc4, hEF_eq_box p.1.1 p.2.1 (mem_closedBall_zero_iff.mp p.1.2) (mem_closedBall_zero_iff.mp p.2.2)]
    have hth : (p.1.1, r_v • p.2.1) ∈ Metric.thickening r_w K0 := by
      refine Metric.mem_thickening_iff.mpr ⟨(p.1.1, 0), ⟨p.1.2, rfl⟩, ?_⟩
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_zero_right, norm_smul, Real.norm_of_nonneg hrv_pos.le]
      nlinarith [lt_of_le_of_lt (min_le_right 1 (r_w / 2)) (half_lt_self hr_w_pos), mem_closedBall_zero_iff.mp p.2.2]
    exact (hr_w_sub hth).2
  have hEF_inj : Injective (fun p : StandardHandle => E_F (handleToEuc4 p)) := fun p q hEq => by
    dsimp only at hEq; unfold handleToEuc4 at hEq
    rw [hEF_eq_box p.1.1 p.2.1 (mem_closedBall_zero_iff.mp p.1.2) (mem_closedBall_zero_iff.mp p.2.2),
      hEF_eq_box q.1.1 q.2.1 (mem_closedBall_zero_iff.mp q.1.2) (mem_closedBall_zero_iff.mp q.2.2)] at hEq
    have h4 := S1.injOn_base
      (hInPatch (R_p • p.1.1) (r_v • p.2.1) (by rw [norm_smul, Real.norm_of_nonneg hRp_pos.le]; nlinarith [mem_closedBall_zero_iff.mp p.1.2])
        (by rw [norm_smul, Real.norm_of_nonneg hrv_pos.le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2])).2
      (hInPatch (R_p • q.1.1) (r_v • q.2.1) (by rw [norm_smul, Real.norm_of_nonneg hRp_pos.le]; nlinarith [mem_closedBall_zero_iff.mp q.1.2])
        (by rw [norm_smul, Real.norm_of_nonneg hrv_pos.le]; nlinarith [mem_closedBall_zero_iff.mp q.2.2])).2 hEq
    have h2 := congrArg euc4ToEuc2Prod h4
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h2
    exact Prod.ext (Subtype.ext (smul_right_injective Euc2 hRp_pos.ne' (add_left_cancel (congrArg Prod.fst h2))))
      (Subtype.ext (smul_right_injective Euc2 hrv_pos.ne' (congrArg Prod.snd h2)))
  have hEF_bij (p : StandardHandle) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_F (handleToEuc4 p)) ∘ E_F) (handleToEuc4 p)) := by
    let a_sq : ℝ := 1 + (r_lim ^ 2 - 1) / 4
    have ha_gt1 : 1 < a_sq := by dsimp [a_sq]; nlinarith
    let O_nhd : Set Euc4 := {z | ‖(euc4ToEuc2Prod z).1‖ ^ 2 < a_sq ∧ ‖(euc4ToEuc2Prod z).2‖ ^ 2 < a_sq}
    have hO_open : IsOpen O_nhd :=
      (isOpen_lt (euc4FstCLM.continuous.norm.pow 2) continuous_const).inter
        (isOpen_lt (euc4SndCLM.continuous.norm.pow 2) continuous_const)
    have hp_O : handleToEuc4 p ∈ O_nhd := by
      simp only [O_nhd, Set.mem_ofPred_eq, euc4ToEuc2Prod_handleToEuc4]
      exact ⟨by nlinarith [mem_closedBall_zero_iff.mp p.1.2, norm_nonneg p.1.1],
        by nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]⟩
    let L_aff : Euc4 → Euc4 := fun z => affV (euc4ToEuc2Prod z)
    have hev : E_F =ᶠ[𝓝 (handleToEuc4 p)] S1.baseMap ∘ L_aff := by
      filter_upwards [hO_open.mem_nhds hp_O] with z hz
      simp only [E_F, Function.comp_apply, L_aff,
        p1bStep2_squashToBall_eq_self hr_lim_gt1 hz.1.le,
        p1bStep2_squashToBall_eq_self hr_lim_gt1 hz.2.le]
    rw [hev.self_of_nhds, (hev.fun_comp (chartAt Euc4 _)).fderiv_eq]
    have hL_dom : L_aff (handleToEuc4 p) ∈ S1.baseOpenDom :=
      hKbox_dom (by rw [euc4ToEuc2Prod_handleToEuc4]; exact ⟨p.1.2, p.2.2⟩)
    have hS1_diff : DifferentiableAt ℝ (chartAt Euc4 (S1.baseMap (L_aff (handleToEuc4 p))) ∘ S1.baseMap)
        (L_aff (handleToEuc4 p)) := by
      have hcd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (S1.baseMap (L_aff (handleToEuc4 p))) ∘ S1.baseMap) (L_aff (handleToEuc4 p)) :=
        (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (S1.contMDiffOn_baseMap.contMDiffAt (S1.isOpen_baseOpenDom.mem_nhds hL_dom))
      exact (contMDiffAt_iff_contDiffAt.mp hcd).differentiableAt (by simp)
    let D_aff : Euc4 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp ((R_p • euc4FstCLM).prod (r_v • euc4SndCLM))
    have hL_hfd : HasFDerivAt L_aff D_aff (handleToEuc4 p) :=
      euc2ProdToEuc4CLM.hasFDerivAt.comp _
        (((euc4FstCLM.hasFDerivAt.const_smul R_p).const_add c).prodMk
          (euc4SndCLM.hasFDerivAt.const_smul r_v))
    have hD_bij : Function.Bijective D_aff := by
      have hfst_bij : Function.Bijective (fun w : Euc2 => R_p • w) :=
        ⟨smul_right_injective Euc2 hRp_pos.ne', fun w => ⟨R_p⁻¹ • w, by dsimp only; rw [smul_smul, mul_inv_cancel₀ hRp_pos.ne', one_smul]⟩⟩
      have hsnd_bij : Function.Bijective (fun w : Euc2 => r_v • w) :=
        ⟨smul_right_injective Euc2 hrv_pos.ne', fun w => ⟨r_v⁻¹ • w, by dsimp only; rw [smul_smul, mul_inv_cancel₀ hrv_pos.ne', one_smul]⟩⟩
      exact euc4ProdCLE.symm.bijective.comp ((hfst_bij.prodMap hsnd_bij).comp euc4ProdCLE.bijective)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S1.baseMap (L_aff (handleToEuc4 p))) ∘ S1.baseMap) ∘ L_aff)
      (handleToEuc4 p))
    rw [(hS1_diff.hasFDerivAt.comp (handleToEuc4 p) hL_hfd).fderiv]
    exact (S1.bij_fderiv_baseMap _ hL_dom).comp hD_bij
  have hEF_disjK : Disjoint (E_F '' (handleToEuc4 '' (Set.univ : Set StandardHandle))) OG.obstacleWExt := by
    refine (D.Q.dual l).disjoint_K.mono_left ?_
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; exact hEF_in_dual p
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage
      (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
  let b_F : FramedDiskBoundary M OG.obstacleWExt := {
    map := fun p => E_F (handleToEuc4 p.1)
    isEmbedding := ((hEF_cd.continuous.comp
      (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding
      (fun _ _ h => Subtype.ext (hEF_inj h))).isEmbedding
    disjoint_obstacle := hEF_disjK.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨handleToEuc4 p.1, ⟨p.1, mem_univ _, rfl⟩, rfl⟩) }
  let F : CInfFramedDisc b_F :=
    cinfFramedDisc_of_global_smooth_l4 b_F E_F hEF_cd (fun _ => rfl) hEF_disjK hEF_bij
  refine ⟨r_v, b_F, F, hrv_pos, hrv_le1, ?_, ?_, hEF_eq_box, hEF_bij, hEF_inj, ?_, ?_, ?_, ?_⟩
  · intro p
    exact hEF_eq_box p.1.1 p.2.1 (mem_closedBall_zero_iff.mp p.1.2) (mem_closedBall_zero_iff.mp p.2.2)
  · intro u
    change E_F (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
    rw [handleToEuc4, hEF_eq_box u.1 0 (mem_closedBall_zero_iff.mp u.2) (by simp), smul_zero]
  · rintro _ ⟨p, rfl⟩; exact ⟨hEF_in_W p, D.Q.dual_sub l (hEF_in_dual p)⟩
  · rintro _ ⟨p, rfl⟩; exact hEF_in_dual p
  · rintro _ ⟨u, rfl⟩
    change E_F (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ _
    rw [handleToEuc4, hEF_eq_box u.1 0 (mem_closedBall_zero_iff.mp u.2) (by simp), smul_zero]
    have hnorm : ‖(c + R_p • u.1) - c‖ ≤ D.Q.patchRadius l := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hRp_pos.le]
      nlinarith [mem_closedBall_zero_iff.mp u.2]
    exact (E.stage1_patch_core_iff r₁ h₁ hT (c + R_p • u.1) 0 hnorm (by simp)).mpr rfl
  · rintro _ ⟨⟨p, rfl⟩, hbase⟩
    change E_F (handleToEuc4 p) ∈ E.T6.baseCarrier at hbase
    rw [handleToEuc4, hEF_eq_box p.1.1 p.2.1 (mem_closedBall_zero_iff.mp p.1.2) (mem_closedBall_zero_iff.mp p.2.2)] at hbase
    let v_p : ClosedD2 := ⟨(D.Q.patchRadius l)⁻¹ • (R_p • p.1.1), mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), norm_smul, Real.norm_of_nonneg hRp_pos.le]
      have h1 : R_p * ‖p.1.1‖ ≤ D.Q.patchRadius l := by nlinarith [mem_closedBall_zero_iff.mp p.1.2]
      calc (D.Q.patchRadius l)⁻¹ * (R_p * ‖p.1.1‖) ≤ (D.Q.patchRadius l)⁻¹ * D.Q.patchRadius l :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hR_pos.le)
        _ = 1 := inv_mul_cancel₀ hR_pos.ne')⟩
    let u_p : ClosedD2 := ⟨r_v • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hrv_pos.le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩
    have hw_eq : c + D.Q.patchRadius l • v_p.1 = c + R_p • p.1.1 := by
      dsimp [v_p, c]; rw [smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
    have hdual : (D.Q.dual l).framing (D.Q.patch l u_p, v_p) ∈ E.T6.baseCarrier := by
      rw [D.Q.product_patch l u_p v_p, hw_eq]; exact hbase
    have hsp : D.Q.patch l u_p = D.Q.hitSphere l := (p1bStep2_stage1_dual_unique_hit E v_p _).mp hdual
    rw [← D.Q.patch_center l] at hsp
    have hu0 : u_p = ⟨0, mem_closedBall_self zero_le_one⟩ := (D.Q.patch_embedding l).injective hsp
    have hp20 : p.2.1 = 0 := smul_right_injective Euc2 hrv_pos.ne' (by simpa [u_p] using congrArg Subtype.val hu0)
    refine ⟨p.1, ?_⟩
    change E_F (handleToEuc4 (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)) = E_F (handleToEuc4 p)
    rw [show p = (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) from Prod.ext rfl (Subtype.ext hp20)]

end Stage1PatchDisc

/-! ## Section 2 — Single Flat-Patch Stage-1 Hit Tubing (No Self-Transversality Needed) -/

section SingleStage1Tube

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

set_option maxHeartbeats 1200000 in
/-- **Single Stage-1 Flat-Patch Crossing Tubing (`p1bStep2_tube_single_flatPatch_hit`)**:
Given a regular `SmoothCap4D b_C` (NO self-transversality or triple-freeness required!) meeting the
Stage-1 flat patch disc `F` transversely at `y_D ∈ OpenD2`, tubes `y_D` into a parallel shifted copy
`Q'.dual l` of `D.Q.dual l`:
- Fixes `C.disc.framing p` identically for `r_supp ≤ ‖p.1 - y_D‖` (and fixes `extMap` on `𝓝ˢ attachingCircle`),
- Eliminates `y_D` from `{u : ClosedD2 | C.disc.core u ∈ E.T6.Φ '' r₁.surface.image}` without adding ANY
  new intersections with `E.T6.baseCarrier`,
- Keeps `range C'.disc.framing ⊆ range C.disc.framing ∪ range F.framing ∪ range (D.Q.dual l).framing`,
  and keeps the entire new piece disjoint from `C_avoid` and `OG.obstacleWExt`! -/
theorem p1bStep2_tube_single_flatPatch_hit
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {l : OG.κ} (E : P1BDirectRerootedSixLevelExtra D H5 l)
    {r₁ : TowerStage .uncapped} {h₁ : r₁.Outlet → Tower}
    (hT : E.T6.tower = Tower.attach r₁ h₁)
    {r_v : ℝ} {b_F : FramedDiskBoundary M OG.obstacleWExt} {F : CInfFramedDisc b_F}
    (hF_core : ∀ u : ClosedD2, F.core u =
      (D.G_W l).stage1.baseMap (euc2ProdToEuc4 (D.Q.hitBase l + ((7 / 8 : ℝ) * D.Q.patchRadius l) • u.1, 0)))
    (hF_ext : ∀ u v : Euc2, ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      F.extMap (euc2ProdToEuc4 (u, v)) =
        (D.G_W l).stage1.baseMap (euc2ProdToEuc4 (D.Q.hitBase l + ((7 / 8 : ℝ) * D.Q.patchRadius l) • u, r_v • v)))
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p)))
    (hF_inj : Function.Injective F.framing)
    (hF_base : range F.framing ∩ E.T6.baseCarrier ⊆ range F.core)
    {b_C : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b_C)
    {Y_hits : Set ClosedD2} (hY_fin : Y_hits.Finite)
    (hY_sub : {u : ClosedD2 | C.disc.core u ∈ E.T6.Φ '' r₁.surface.image} ⊆ Y_hits)
    {y_D : ClosedD2} (hy_open : y_D.1 ∈ OpenD2)
    {x_start : ClosedD2} (hxs_open : x_start.1 ∈ OpenD2)
    (hDF_eq : C.disc.core y_D = F.core x_start)
    (hDF_tr : manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D F) y_D.1 x_start.1 ≠ 0)
    (hY_uniq : ∀ u : ClosedD2, C.disc.core u = F.core x_start → u = y_D)
    {C_avoid : Set M} (hC_cpt : IsCompact C_avoid)
    (hC_disj_F : Disjoint (range F.core) C_avoid)
    (hC_disj_dual : Disjoint (range (D.Q.dual l).framing) C_avoid)
    (hb_disj_F : Disjoint (range b_C.map) (range F.framing))
    (hb_disj_dual : Disjoint (range b_C.map) (range (D.Q.dual l).framing))
    {ρ_cap : ℝ} (hρ_pos : 0 < ρ_cap)
    (hρ_open : Metric.closedBall y_D.1 ρ_cap ⊆ OpenD2)
    (hρ_other : ∀ u ∈ Y_hits, u ≠ y_D → ρ_cap ≤ ‖u.1 - y_D.1‖) :
    ∃ (C' : SmoothCap4D b_C) (r_supp : ℝ),
      0 < r_supp ∧ r_supp < ρ_cap ∧
      (∀ p : StandardHandle, r_supp ≤ ‖(p.1 : Euc2) - y_D.1‖ → C'.disc.framing p = C.disc.framing p) ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ range F.framing ∪ range (D.Q.dual l).framing ∧
      Disjoint (range C'.disc.framing \ range C.disc.framing) C_avoid ∧
      (∀ u : ClosedD2, C'.disc.core u ∈ E.T6.baseCarrier → u ≠ y_D ∧ C'.disc.core u = C.disc.core u) ∧
      {u : ClosedD2 | C'.disc.core u ∈ E.T6.Φ '' r₁.surface.image} =
        {u : ClosedD2 | C.disc.core u ∈ E.T6.Φ '' r₁.surface.image} \ {y_D} := by
  classical
  let R_p : ℝ := (7 / 8 : ℝ) * D.Q.patchRadius l
  have hR_pos : 0 < D.Q.patchRadius l := D.Q.patchRadius_pos l
  have hRp_pos : 0 < R_p := mul_pos (by norm_num) hR_pos
  have hF_core_inj : Function.Injective F.core := fun u₁ u₂ h =>
    congrArg Prod.fst (hF_inj (by exact h))
  -- Finite forbidden set `Z` in `OpenD2` of `F`: all other Stage-1 hits of `C` landing in `F`.
  let Z : Set Euc2 := {x : Euc2 | ∃ u ∈ Y_hits, u ≠ y_D ∧ ∃ hx : x ∈ ClosedD2, F.core ⟨x, hx⟩ = C.disc.core u}
  have hZ_fin : Z.Finite := by
    let f_to : Set Euc2 := (fun x : ClosedD2 => x.1) '' (F.core ⁻¹' (C.disc.core '' (Y_hits \ {y_D})))
    have hf_fin : f_to.Finite :=
      (((hY_fin.sdiff).image C.disc.core).preimage hF_core_inj.injOn).image _
    refine hf_fin.subset ?_
    rintro x ⟨u, huY, hune, hx, hEq⟩
    exact ⟨⟨x, hx⟩, ⟨u, ⟨huY, hune⟩, hEq.symm⟩, rfl⟩
  have hxs_nZ : x_start.1 ∉ Z := by
    rintro ⟨u, _, hune, hx, hEq⟩
    have hEq' : C.disc.core u = F.core x_start := hEq.symm.trans (congrArg F.core (Subtype.ext rfl))
    exact hune (hY_uniq u hEq')
  -- Shift `D.Q` slightly so `Q'.hitBase l` avoids `{hitBase l + R_p • x | x ∈ {x_start} ∪ Z}`.
  let Z_base : OG.κ → Set Euc2 := fun k =>
    if k = l then (fun x : Euc2 => D.Q.hitBase l + R_p • x) '' ({x_start.1} ∪ Z) else ∅
  have hZb_fin : ∀ k, (Z_base k).Finite := fun k => by
    dsimp [Z_base]; split_ifs
    · exact ((finite_singleton _).union hZ_fin).image _
    · exact finite_empty
  obtain ⟨Q', v_sh, hv_norm, hv_base, hv_avoid, hv_rad, hv_sph, hv_patch, hQ'_rng, hQ'_fr⟩ :=
    D.Q.exists_shifted_handoff_avoiding Z_base hZb_fin
  let u_g : SphereS2 := Q'.hitSphere l
  let x_end_v : Euc2 := R_p⁻¹ • (D.Q.patchRadius l • v_sh l)
  have hxend_norm : ‖x_end_v‖ < 1 := by
    dsimp [x_end_v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRp_pos.le),
      norm_smul, Real.norm_of_nonneg hR_pos.le]
    have h1 : R_p⁻¹ * (D.Q.patchRadius l * ‖v_sh l‖) ≤ R_p⁻¹ * (D.Q.patchRadius l * (1 / 4)) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv_norm l) hR_pos.le) (inv_nonneg.mpr hRp_pos.le)
    have h2 : R_p⁻¹ * (D.Q.patchRadius l * (1 / 4)) = 2 / 7 := by
      dsimp [R_p]; field_simp [hR_pos.ne']; ring
    linarith
  have hxend_open : x_end_v ∈ OpenD2 := mem_ball_zero_iff.mpr hxend_norm
  let x_end : ClosedD2 := ⟨x_end_v, Metric.ball_subset_closedBall hxend_open⟩
  have hBase_end : D.Q.hitBase l + R_p • x_end_v = Q'.hitBase l := by
    rw [hv_base l]; dsimp [x_end_v]; rw [smul_smul, mul_inv_cancel₀ hRp_pos.ne', one_smul]
  have hxend_ne : x_start.1 ≠ x_end_v := fun hEq => by
    apply hv_avoid l
    simp only [Z_base, ↓reduceIte]
    exact ⟨x_start.1, Or.inl rfl, by dsimp only; rw [hEq, hBase_end]⟩
  have hxend_nZ : x_end_v ∉ Z := fun hmem => by
    apply hv_avoid l
    simp only [Z_base, ↓reduceIte]
    exact ⟨x_end_v, Or.inr hmem, hBase_end⟩
  -- Core match & transversality of `Q'.dual l` with `F` at `(x_end_v, u_g)`.
  have hgF_eq : (Q'.dual l).core u_g = discCoreMap4D F x_end_v := by
    rw [discCoreMap4D_eq_core F x_end, hF_core x_end, hBase_end, Q'.hit_eq l]
  have hgF_tr : manifoldTransverseSign4D P.orient (discCoreMap4D F)
      (sphereLocalCoreMap4D (Q'.dual l) u_g) x_end_v (sphereLocalCoord4D u_g) ≠ 0 := by
    let α_base : Euc2 → M := fun z => (D.G_W l).stage1.baseMap (euc2ProdToEuc4 (z, 0))
    let h_aff : Euc2 → Euc2 := fun u => D.Q.hitBase l + R_p • u
    have hev : discCoreMap4D F =ᶠ[𝓝 x_end_v] α_base ∘ h_aff := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hxend_open] with u hu
      change F.extMap (euc2ProdToEuc4 (u, 0)) = (D.G_W l).stage1.baseMap (euc2ProdToEuc4 (D.Q.hitBase l + R_p • u, 0))
      rw [hF_ext u 0 (mem_ball_zero_iff.mp hu).le (by simp), smul_zero]
    have hEq_base : discCoreMap4D F x_end_v = α_base (h_aff x_end_v) := hev.self_of_nhds
    have hcongr : manifoldTransverseSign4D P.orient (discCoreMap4D F) (sphereLocalCoreMap4D (Q'.dual l) u_g)
        x_end_v (sphereLocalCoord4D u_g) =
        manifoldTransverseSign4D P.orient (α_base ∘ h_aff) (sphereLocalCoreMap4D (Q'.dual l) u_g)
        x_end_v (sphereLocalCoord4D u_g) := by
      unfold manifoldTransverseSign4D
      rw [hEq_base]
      have hfd : fderiv ℝ (chartAt Euc4 (α_base (h_aff x_end_v)) ∘ discCoreMap4D F) x_end_v =
          fderiv ℝ (chartAt Euc4 (α_base (h_aff x_end_v)) ∘ (α_base ∘ h_aff)) x_end_v :=
        (hev.fun_comp (chartAt Euc4 (α_base (h_aff x_end_v)))).fderiv_eq
      unfold transverseSign
      simp only [transverseDiffMap, hfd]
      rfl
    rw [hcongr]
    have hα_cd : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (α_base (Q'.hitBase l)) ∘ α_base) (Q'.hitBase l) := by
      have hdom : euc2ProdToEuc4 (Q'.hitBase l, 0) ∈ (D.G_W l).stage1.baseOpenDom := by
        have hstr := Q'.patchBase_strict l ⟨0, mem_closedBall_self zero_le_one⟩
        simp only [smul_zero, add_zero] at hstr
        exact (D.G_W l).stage1.base_subset_dom ⟨(⟨Q'.hitBase l, mem_closedBall_zero_iff.mpr hstr.1.le⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩), fun j => (hstr.2 j).le, rfl⟩
      have hmap_at : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ α_base (Q'.hitBase l) :=
        ((D.G_W l).stage1.contMDiffOn_baseMap.contMDiffAt
          ((D.G_W l).stage1.isOpen_baseOpenDom.mem_nhds hdom)).comp (Q'.hitBase l)
          (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
      exact (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _ hmap_at
    have hα_diff : DifferentiableAt ℝ (chartAt Euc4 (α_base (h_aff x_end_v)) ∘ α_base) (h_aff x_end_v) := by
      dsimp only [h_aff]; rw [hBase_end]; exact (contMDiffAt_iff_contDiffAt.mp hα_cd).differentiableAt (by simp)
    have hh_hfd : HasFDerivAt h_aff (R_p • ContinuousLinearMap.id ℝ Euc2) x_end_v :=
      ((hasFDerivAt_id (𝕜 := ℝ) x_end_v).const_smul R_p).const_add (D.Q.hitBase l)
    have hdet : LinearMap.det (fderiv ℝ h_aff x_end_v).toLinearMap ≠ 0 := by
      rw [hh_hfd.fderiv]; change LinearMap.det (R_p • LinearMap.id (R := ℝ) (M := Euc2)) ≠ 0
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
      exact pow_ne_zero _ hRp_pos.ne'
    rw [manifoldTransverseSign4D_comp_diffeo_left P.orient hα_diff hh_hfd.differentiableAt hdet]
    dsimp only [h_aff]; rw [hBase_end]
    have hhs := Q'.hit_sign l
    intro h0
    rcases mul_eq_zero.mp h0 with h1 | h2
    · split_ifs at h1; all_goals norm_num at h1
    · rw [h2, abs_zero] at hhs; norm_num at hhs
  -- Uniqueness of `C.disc.core` and `(Q'.dual l).core` hits along `F.core '' (OpenD2 \ Z)`.
  have hF_arc_inj : ∀ x₁ x₂ : Euc2, x₁ ∈ OpenD2 \ Z → x₂ ∈ OpenD2 \ Z →
      discCoreMap4D F x₁ = discCoreMap4D F x₂ → x₁ = x₂ := fun x₁ x₂ hx₁ hx₂ hEq => by
    let p₁ : ClosedD2 := ⟨x₁, Metric.ball_subset_closedBall hx₁.1⟩
    let p₂ : ClosedD2 := ⟨x₂, Metric.ball_subset_closedBall hx₂.1⟩
    rw [discCoreMap4D_eq_core F p₁, discCoreMap4D_eq_core F p₂] at hEq
    exact congrArg Subtype.val (hF_core_inj hEq)
  have hD_only : ∀ x : ClosedD2, C.disc.core x ∈ discCoreMap4D F '' (OpenD2 \ Z) → x.1 = y_D.1 := by
    rintro x ⟨z, ⟨hz_o, hz_nZ⟩, hzEq⟩
    let zp : ClosedD2 := ⟨z, Metric.ball_subset_closedBall hz_o⟩
    rw [discCoreMap4D_eq_core F zp] at hzEq
    have hInR1 : C.disc.core x ∈ E.T6.Φ '' r₁.surface.image := by
      rw [← hzEq, hF_core zp]
      have hnorm : ‖(D.Q.hitBase l + R_p • zp.1) - D.Q.hitBase l‖ ≤ D.Q.patchRadius l := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hRp_pos.le]
        dsimp [R_p]; nlinarith [mem_closedBall_zero_iff.mp zp.2]
      exact (E.stage1_patch_core_iff r₁ h₁ hT _ 0 hnorm (by simp)).mpr rfl
    have hxY : x ∈ Y_hits := hY_sub hInR1
    by_contra hne
    exact hz_nZ ⟨x, hxY, fun h => hne (congrArg Subtype.val h), zp.2, hzEq⟩
  have hg_only : ∀ w : SphereS2, (Q'.dual l).core w ∈ discCoreMap4D F '' (OpenD2 \ Z) → w = u_g := by
    rintro w ⟨z, ⟨hz_o, _⟩, hzEq⟩
    let zp : ClosedD2 := ⟨z, Metric.ball_subset_closedBall hz_o⟩
    rw [discCoreMap4D_eq_core F zp] at hzEq
    have hInBase : (Q'.dual l).core w ∈ E.T6.baseCarrier := by
      rw [← hzEq, hF_core zp]
      have hnorm : ‖(D.Q.hitBase l + R_p • zp.1) - D.Q.hitBase l‖ ≤ D.Q.patchRadius l := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hRp_pos.le]
        dsimp [R_p]; nlinarith [mem_closedBall_zero_iff.mp zp.2]
      have hr1 := (E.stage1_patch_core_iff r₁ h₁ hT _ 0 hnorm (by simp)).mpr rfl
      refine Or.inl (image_mono ?_ hr1)
      intro q hq; refine Or.inl ?_; rw [hT, Tower.support, r₁.support_of_single_sheet (by simp)]; exact Or.inl hq
    exact (p1bStep2_shifted_dual_unique_hit E (hv_sph l)
      (fun s v => let ⟨w', _, hw'⟩ := hQ'_fr l s v; ⟨w', hw'⟩) ⟨0, mem_closedBall_self zero_le_one⟩ w).mp hInBase
  -- Run `swarmW12_exists_clean_pipeData_along_arc` on `(F, C.disc, Q'.dual l)`!
  obtain ⟨D_m, g_m, T, r_supp, r_out, K_arc, flip_b, hTx₀, hρlt_rs, hrs_lt, hTu₀, _, hTη,
      hDm_core, hDm_rng, hDm_int, hDm_ext, hDm_fr, hDm_bij, hgm_core_rng, hgm_pt, hgm_rng, hgm_bij,
      _, hKarc_sub, _, _, hr_out_pos, hr_out_le, hImg_sub, hImg_disjC, hFcore_pipe, _, _, _, _⟩ :=
    swarmW12_exists_clean_pipeData_along_arc P.orient F hF_bij C.disc C.bij_fderiv (Q'.dual l) (Q'.dual_regular l)
      hxs_open hxend_open hxend_ne hZ_fin hxs_nZ hxend_nZ hy_open
      (by rw [discCoreMap4D_eq_core C.disc y_D, discCoreMap4D_eq_core F x_start]; exact hDF_eq)
      hDF_tr u_g hgF_eq hgF_tr hF_arc_inj hD_only hg_only hC_cpt
      (hC_disj_F.mono_left (by
        rintro _ ⟨z, ⟨hz, _⟩, rfl⟩
        exact ⟨⟨z, Metric.ball_subset_closedBall hz⟩, (discCoreMap4D_eq_core F _).symm⟩))
      zero_lt_one hρ_pos
  -- Build the tubed framed disc `D' := swarmW04CMultiTube TU ...` directly so we get exact `extMap` equality!
  let gU : Unit → CInfFramedSphere M OG.obstacleWExt := fun _ => g_m
  let TU : ∀ _ : Unit, SmoothPipeTubingData D_m (g_m) := fun _ => T
  have hdisjU : SwarmW04CBallsDisjoint TU := fun _ _ hne => absurd (Subsingleton.elim _ _) hne
  have hηU : ∀ _ : Unit, T.η ≤ swarmW04CEtaTube := fun _ => hTη
  let D' : CInfFramedDisc b_C := swarmW04CMultiTube TU hdisjU hηU
  have hext'_eq : D'.extMap = swarmW04CSingleExt T := by
    funext z; exact swarmW04C_multi_eq_single TU () fun _ h => absurd (Subsingleton.elim _ ()) h
  have hD'_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p)) := fun p => by
    rw [hext'_eq]; exact swarmW07_single_bijective_fderiv hDm_bij hgm_bij T hTη p
  have hImg_in_F : T.pipeChart.imgBall ⊆ range F.framing := by
    refine hImg_sub.trans ?_
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
    let pF : StandardHandle := (⟨u, Metric.ball_subset_closedBall (hKarc_sub hu).1⟩,
      ⟨v, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hv).le.trans (hr_out_le.trans (min_le_left _ _)))⟩)
    exact ⟨pF, (F.extMap_eq pF).symm⟩
  have hD'_rng : range D'.framing ⊆ range C.disc.framing ∪ range F.framing ∪ range (D.Q.dual l).framing := by
    rintro y hy
    rcases swarmW04CMultiTube_range_subset (T := TU) (hdisj := hdisjU) (hη := hηU) hy with (h | h) | h
    · exact Or.inl (Or.inl (hDm_rng h))
    · obtain ⟨_, h1⟩ := mem_iUnion.mp h; exact Or.inl (Or.inr (hImg_in_F h1))
    · obtain ⟨_, h1⟩ := mem_iUnion.mp h; exact Or.inr (hQ'_rng l (hgm_rng h1))
  have hD'_fr_out : ∀ p : StandardHandle, r_supp ≤ ‖(p.1 : Euc2) - y_D.1‖ →
      D'.framing p = C.disc.framing p := fun p hp => by
    have h1 : D'.framing p = D_m.framing p :=
      swarmW04CMultiTube_framing_outside (T := TU) fun _ => by rw [hTx₀]; linarith
    exact h1.trans (hDm_fr p hp)
  -- Local radial normal-thinning `scaleLoc` equal to `1/2` on `‖x - y_D‖ ≤ r_supp` and `1` on `r_out' ≤ ‖x - y_D‖`.
  let r_out' : ℝ := (r_supp + ρ_cap) / 2
  have hr_supp_pos : 0 < r_supp := lt_trans T.ρ₀_pos hρlt_rs
  have hr_out'_gt : r_supp < r_out' := by dsimp [r_out']; linarith
  have hr_out'_lt : r_out' < ρ_cap := by dsimp [r_out']; linarith
  have hden_s : 0 < r_out' ^ 2 - r_supp ^ 2 := by nlinarith
  let s_loc : Euc2 → ℝ := fun x =>
    (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.smoothTransition ((‖x - y_D.1‖ ^ 2 - r_supp ^ 2) / (r_out' ^ 2 - r_supp ^ 2))
  have hs_cd : ContDiff ℝ ∞ s_loc := by
    have hnsq : ContDiff ℝ ∞ (fun x : Euc2 => ‖x - y_D.1‖ ^ 2) := by
      have hEq : (fun x : Euc2 => ‖x - y_D.1‖ ^ 2) = fun x => (x 0 - y_D.1 0) ^ 2 + (x 1 - y_D.1 1) ^ 2 := by
        funext x; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      rw [hEq]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).pow 2).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).pow 2)
    exact contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp ((hnsq.sub contDiff_const).div_const _)))
  have hs_bounds (x : Euc2) : (1 / 2 : ℝ) ≤ s_loc x ∧ s_loc x ≤ 1 :=
    ⟨by dsimp [s_loc]; linarith [Real.smoothTransition.nonneg ((‖x - y_D.1‖ ^ 2 - r_supp ^ 2) / (r_out' ^ 2 - r_supp ^ 2))],
     by dsimp [s_loc]; linarith [Real.smoothTransition.le_one ((‖x - y_D.1‖ ^ 2 - r_supp ^ 2) / (r_out' ^ 2 - r_supp ^ 2))]⟩
  have hs_half (x : Euc2) (hx : ‖x - y_D.1‖ ≤ r_supp) : s_loc x = 1 / 2 := by
    dsimp [s_loc]; rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (x - y_D.1)]) hden_s.le)]; ring
  have hs_one (x : Euc2) (hx : r_out' ≤ ‖x - y_D.1‖) : s_loc x = 1 := by
    dsimp [s_loc]; rw [Real.smoothTransition.one_of_one_le ((one_le_div hden_s).mpr (by nlinarith [norm_nonneg (x - y_D.1)]))]; norm_num
  let scLoc : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, s_loc (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)
  let scLocInv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (s_loc (euc4ToEuc2Prod z).1)⁻¹ • (euc4ToEuc2Prod z).2)
  have hsc_cd : ContDiff ℝ ∞ scLoc :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk ((hs_cd.comp euc4FstCLM.contDiff).smul euc4SndCLM.contDiff))
  have hscInv_cd : ContDiff ℝ ∞ scLocInv :=
    euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
      (((hs_cd.comp euc4FstCLM.contDiff).inv fun z => by dsimp only [Function.comp_apply]; linarith [(hs_bounds (euc4FstCLM z)).1]).smul euc4SndCLM.contDiff))
  have hsc_linv (z : Euc4) : scLocInv (scLoc z) = z := by
    have hne : s_loc (euc4ToEuc2Prod z).1 ≠ 0 := by linarith [(hs_bounds (euc4ToEuc2Prod z).1).1]
    dsimp [scLoc, scLocInv]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hne, one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hsc_rinv (z : Euc4) : scLoc (scLocInv z) = z := by
    have hne : s_loc (euc4ToEuc2Prod z).1 ≠ 0 := by linarith [(hs_bounds (euc4ToEuc2Prod z).1).1]
    dsimp [scLoc, scLocInv]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hne, one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hsc_bij (z : Euc4) : Function.Bijective (fderiv ℝ scLoc z) := by
    have h1 := fderiv_comp z (hscInv_cd.differentiable (by simp) (scLoc z)) (hsc_cd.differentiable (by simp) z)
    have h2 := fderiv_comp (scLoc z) (hsc_cd.differentiable (by simp) (scLocInv (scLoc z))) (hscInv_cd.differentiable (by simp) (scLoc z))
    rw [show scLocInv ∘ scLoc = id from funext hsc_linv, fderiv_id] at h1
    rw [show scLoc ∘ scLocInv = id from funext hsc_rinv, fderiv_id] at h2
    refine ⟨fun a b hab => ?_, fun w => ⟨fderiv ℝ scLocInv (scLoc z) w, ?_⟩⟩
    · have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) h1
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) h1
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [ha, hb, hab]
    · have hw := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w) h2
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hsc_linv] at hw
      exact hw.symm
  let liftP (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨s_loc p.1.1 • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [(hs_bounds p.1.1).1])]
      nlinarith [(hs_bounds p.1.1).1, (hs_bounds p.1.1).2, mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1])⟩)
  have hsc_handle (p : StandardHandle) : scLoc (handleToEuc4 p) = handleToEuc4 (liftP p) := by
    simp [scLoc, handleToEuc4, liftP, euc4ToEuc2Prod_euc2ProdToEuc4]
  let E'' : Euc4 → M := D'.extMap ∘ scLoc
  have hE''_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E'' := D'.contMDiff_extMap.comp hsc_cd.contMDiff
  have hE''_eq_fr (p : StandardHandle) : E'' (handleToEuc4 p) = D'.framing (liftP p) := by
    change D'.extMap (scLoc (handleToEuc4 p)) = _
    rw [hsc_handle, D'.extMap_eq]
  have hE''_bdy (p : attachingRegion) : E'' (handleToEuc4 p.1) = b_C.map p := by
    have hfar : r_out' ≤ ‖(p.1.1 : Euc2) - y_D.1‖ := by
      by_contra hlt
      have hmem : p.1.1.1 ∈ Metric.closedBall y_D.1 ρ_cap := by
        rw [mem_closedBall, dist_eq_norm]; linarith
      have hlt1 : ‖(p.1.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp (hρ_open hmem)
      rw [mem_sphere_zero_iff_norm.mp p.2] at hlt1; exact lt_irrefl _ hlt1
    have hlift : liftP p.1 = p.1 :=
      Prod.ext rfl (Subtype.ext (by change s_loc p.1.1.1 • p.1.2.1 = p.1.2.1; rw [hs_one p.1.1.1 hfar, one_smul]))
    rw [hE''_eq_fr p.1, hlift, hD'_fr_out p.1 (hr_out'_gt.le.trans hfar), C.disc.agrees_boundary p]
  have hE''_disjK : Disjoint (E'' '' (handleToEuc4 '' (Set.univ : Set StandardHandle))) OG.obstacleWExt := by
    refine D'.disjoint_K.mono_left ?_
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; rw [hE''_eq_fr p]; exact mem_range_self _
  have hE''_bij (p : StandardHandle) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E'' (handleToEuc4 p)) ∘ E'') (handleToEuc4 p)) := by
    have hD'_diff : DifferentiableAt ℝ (chartAt Euc4 (D'.extMap (scLoc (handleToEuc4 p))) ∘ D'.extMap) (scLoc (handleToEuc4 p)) := by
      have hcd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (D'.extMap (scLoc (handleToEuc4 p))) ∘ D'.extMap) (scLoc (handleToEuc4 p)) :=
        (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          D'.contMDiff_extMap.contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp hcd).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (D'.extMap (scLoc (handleToEuc4 p))) ∘ D'.extMap) ∘ scLoc) (handleToEuc4 p))
    rw [fderiv_comp (handleToEuc4 p) hD'_diff (hsc_cd.differentiable (by simp) _)]
    have hb1 : Function.Bijective (fderiv ℝ (chartAt Euc4 (D'.extMap (scLoc (handleToEuc4 p))) ∘ D'.extMap) (scLoc (handleToEuc4 p))) := by
      rw [hsc_handle]; exact hD'_bij (liftP p)
    exact hb1.comp (hsc_bij (handleToEuc4 p))
  let D'' : CInfFramedDisc b_C :=
    cinfFramedDisc_of_global_smooth_l4 b_C E'' hE''_cd hE''_bdy hE''_disjK hE''_bij
  have hD''_open_disj : Disjoint (D''.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b_C.map) := by
    rw [disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hb
    change E'' (handleToEuc4 p) ∈ range b_C.map at hb
    rw [hE''_eq_fr p] at hb
    by_cases hfar : r_supp ≤ ‖(p.1 : Euc2) - y_D.1‖
    · rw [hD'_fr_out (liftP p) hfar] at hb
      exact disjoint_left.mp C.open_disj_bdy ⟨liftP p, hp, rfl⟩ hb
    · push Not at hfar
      by_cases hρ : T.ρ₀ ≤ ‖(p.1 : Euc2) - y_D.1‖
      · have h1 : D'.framing (liftP p) = D_m.framing (liftP p) :=
          swarmW04CMultiTube_framing_outside (T := TU) fun _ => by rw [hTx₀]; exact hρ
        have hInt : liftP p ∈ handleInterior := by
          refine ⟨hp, ?_⟩
          rw [mem_ball_zero_iff]
          change ‖s_loc p.1.1 • p.2.1‖ < 1
          rw [hs_half p.1.1 hfar.le, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          linarith [mem_closedBall_zero_iff.mp p.2.2]
        have hInC : D_m.framing (liftP p) ∈ C.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} :=
          (image_mono (by exact fun _ hq => hq.1)) (hDm_int ⟨liftP p, hInt, rfl⟩)
        exact disjoint_left.mp C.open_disj_bdy hInC (h1 ▸ hb)
      · push Not at hρ
        have hmem' : D'.framing (liftP p) ∈ T.pipeChart.imgBall ∪ range g_m.framing := by
          change swarmW04CMultiExt TU (handleToEuc4 (liftP p)) ∈ _
          rw [swarmW04C_multi_eq_single TU () fun _ h => absurd (Subsingleton.elim _ ()) h]
          by_cases h12 : ‖(p.1 : Euc2) - y_D.1‖ ≤ 1 / 2 * T.ρ₀
          · rw [swarmW04C_single_handle_dual T (by rw [hTx₀]; exact h12)]
            exact Or.inr (swarmW04C_dual_mem_range T (liftP p))
          · push Not at h12
            rw [swarmW04C_single_handle_tube T (by rw [hTx₀]; exact h12.le) (by rw [hTx₀]; exact hρ.le)]
            exact Or.inl (T.pipeChart.scaledEmbed_subset_imgBall T.pipe_scale.le
              ⟨_, (swarmW04C_tube_handle_mem T (by rw [hTx₀]; exact h12.le) (by rw [hTx₀]; exact hρ.le)).1, rfl⟩)
        rcases hmem' with hP | hG
        · exact disjoint_left.mp hb_disj_F hb (hImg_in_F hP)
        · exact disjoint_left.mp hb_disj_dual hb (hQ'_rng l (hgm_rng hG))
  let C' : SmoothCap4D b_C := ⟨D'', hE''_bij, hD''_open_disj⟩
  -- Core & framing properties of `C'`.
  have hC'_fr_out (p : StandardHandle) (hp : r_out' ≤ ‖(p.1 : Euc2) - y_D.1‖) :
      C'.disc.framing p = C.disc.framing p := by
    change E'' (handleToEuc4 p) = C.disc.framing p
    have hlift : liftP p = p :=
      Prod.ext rfl (Subtype.ext (by change s_loc p.1.1 • p.2.1 = p.2.1; rw [hs_one p.1.1 hp, one_smul]))
    rw [hE''_eq_fr p, hlift, hD'_fr_out p (hr_out'_gt.le.trans hp)]
  have hC'_core_eq_D' (u : ClosedD2) : C'.disc.core u = D'.core u := by
    change E'' (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) = D'.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hE''_eq_fr]
    exact congrArg D'.framing (Prod.ext rfl (Subtype.ext (by change s_loc u.1 • (0 : Euc2) = 0; rw [smul_zero])))
  have hC'_rng : range C'.disc.framing ⊆ range C.disc.framing ∪ range F.framing ∪ range (D.Q.dual l).framing := by
    rintro _ ⟨p, rfl⟩; change E'' (handleToEuc4 p) ∈ _; rw [hE''_eq_fr p]; exact hD'_rng (mem_range_self _)
  -- Disjointness of new framing from `C_avoid`.
  have hC'_disjC : Disjoint (range C'.disc.framing \ range C.disc.framing) C_avoid := by
    rw [disjoint_left]; rintro _ ⟨⟨p, rfl⟩, hnotC⟩ hCA
    change E'' (handleToEuc4 p) ∉ range C.disc.framing at hnotC
    change E'' (handleToEuc4 p) ∈ C_avoid at hCA
    rw [hE''_eq_fr p] at hnotC hCA
    have hmem' : D'.framing (liftP p) ∈ range D_m.framing ∪ T.pipeChart.imgBall ∪ range g_m.framing := by
      change swarmW04CMultiExt TU (handleToEuc4 (liftP p)) ∈ _
      rw [swarmW04C_multi_eq_single TU () fun _ h => absurd (Subsingleton.elim _ ()) h]
      exact swarmW04C_single_handle_mem T (liftP p)
    rcases hmem' with (hD | hP) | hG
    · exact hnotC (hDm_rng hD)
    · exact disjoint_left.mp hImg_disjC (hImg_sub hP) hCA
    · exact disjoint_left.mp hC_disj_dual (hQ'_rng l (hgm_rng hG)) hCA
  -- Collar germ preservation on `𝓝ˢ attachingCircle`.
  have hC'_germ : (C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
      (C.disc.extMap ∘ complexTwoToEuc4CLE_A8) := by
    let O_col : Set complexTwoSpace :=
      {q | r_out' < ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 q)).1 - y_D.1‖ ∧
        ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 q)).2‖ < 1}
    have hO_open : IsOpen O_col :=
      (isOpen_lt continuous_const ((euc4FstCLM.continuous.comp complexTwoToEuc4CLE_A8.continuous).sub continuous_const).norm).inter
        (isOpen_lt (euc4SndCLM.continuous.comp complexTwoToEuc4CLE_A8.continuous).norm continuous_const)
    have hO_sub : attachingCircle ⊆ O_col := by
      rintro _ ⟨z, rfl⟩
      have hq1 : ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 (circleInPlane z))).1‖ = 1 := by
        simp [circleInPlane, complexTwoToEuc4CLE_A8, euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8_norm]
      have hq2 : (euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 (circleInPlane z))).2 = 0 := by
        simp [circleInPlane, complexTwoToEuc4CLE_A8, euc4ToEuc2Prod_euc2ProdToEuc4]
      refine ⟨?_, by rw [hq2, norm_zero]; exact zero_lt_one⟩
      by_contra hle
      have hmem : (euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 (circleInPlane z))).1 ∈ Metric.closedBall y_D.1 ρ_cap := by
        rw [mem_closedBall, dist_eq_norm]; linarith
      have hlt1 : ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 (circleInPlane z))).1‖ < 1 := mem_ball_zero_iff.mp (hρ_open hmem)
      linarith
    refine Filter.eventually_of_mem (hO_open.mem_nhdsSet.mpr hO_sub) fun q hq => ?_
    set z : Euc4 := complexTwoToEuc4CLE_A8 q
    set x : Euc2 := (euc4ToEuc2Prod z).1
    set w : Euc2 := (euc4ToEuc2Prod z).2
    have hq1 : r_out' < ‖x - y_D.1‖ := hq.1
    have hq2 : ‖w‖ < 1 := hq.2
    have hsc_id : scLoc z = z := by
      dsimp [scLoc]; rw [hs_one x hq1.le, one_smul]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
    have hrad_ge : T.ρ₀ ≤ swarmW04CRad T.x₀ z := by
      have h1 : swarmW04CRad T.x₀ z = ‖x - y_D.1‖ := by
        change ‖(euc4ToEuc2Prod z).1 - T.x₀‖ = ‖x - y_D.1‖; rw [hTx₀]
      rw [h1]; linarith
    change D'.extMap (scLoc z) = C.disc.extMap z
    rw [hsc_id]
    have h1 : D'.extMap z = D_m.extMap z :=
      swarmW04CMultiTube_extMap_outside_handle (T := TU) (fun _ => hrad_ge) hq2.le
    rw [h1, ← euc2ProdToEuc4_euc4ToEuc2Prod z]
    change D_m.extMap (euc2ProdToEuc4 (x, w)) = C.disc.extMap (euc2ProdToEuc4 (x, w))
    rw [hDm_ext x w (by linarith), swarmW07SqWide_eq_self (by nlinarith [hq2, norm_nonneg w])]
  -- Every point `u` with `‖u - y_D‖ < r_out'` avoids `E.T6.baseCarrier` (Wait: on `T.ρ₀ ≤ ‖u - y_D‖ < r_out'`,
  -- `C'.disc.core u = C.disc.core u`, which avoids `E.T6.Φ '' r₁.surface.image` since `u ≠ y_D` and `u ∈ ball y_D ρ_cap`!
  -- Wait: on `‖u - y_D‖ < T.ρ₀`, `C'.disc.core u` avoids ALL of `E.T6.baseCarrier`!).
  have hInside_rho_avoid_base (u : ClosedD2) (hu : ‖u.1 - y_D.1‖ < T.ρ₀) :
      C'.disc.core u ∉ E.T6.baseCarrier := by
    rw [hC'_core_eq_D' u]
    change swarmW04CMultiExt TU (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) ∉ E.T6.baseCarrier
    rw [swarmW04C_multi_eq_single TU () fun _ h => absurd (Subsingleton.elim _ ()) h]
    by_cases h12 : ‖u.1 - y_D.1‖ ≤ 1 / 2 * T.ρ₀
    · rw [swarmW04C_single_handle_dual T (by rw [hTx₀]; exact h12)]
      let y_sph : SphereS2 := ⟨swarmW04CSpherePt T u.1, swarmW04C_spherePt_mem T u.1⟩
      have hy_ne : y_sph ≠ u_g := by
        intro hEq
        have hin : inner ℝ y_sph.1 T.u₀.1 = 1 := by
          rw [hEq, hTu₀, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u_g.2, one_pow]
        have hin' : inner ℝ y_sph.1 T.u₀.1 =
            (sphereS2HemisphereMinus ((2 * T.latR)⁻¹ • (T.ρ₀⁻¹ • (u.1 - T.x₀)))) 2 := by
          change inner ℝ (sphereReflectTo T.u₀ (sphereS2HemisphereMinus _)) T.u₀.1 = _
          rw [← sphereReflectTo_northPole T.u₀, sphereReflectTo_inner,
            EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
          simp [northPoleS2]
        set v : Euc2 := (2 * T.latR)⁻¹ • (T.ρ₀⁻¹ • (u.1 - T.x₀))
        have hlt : (sphereS2HemisphereMinus v) 2 < 1 := by
          change (v 0 ^ 2 + v 1 ^ 2 - 1) / stereoDenom v < 1
          rw [div_lt_one (stereoDenom_pos v)]; unfold stereoDenom; linarith
        linarith
      have hcore_eq : g_m.extMap (swarmW04CSpherePt T u.1, swarmW04CFlip (0 : Euc2)) = g_m.core y_sph := by
        have hf0 : swarmW04CFlip (0 : Euc2) = 0 := by ext i; fin_cases i <;> simp [swarmW04CFlip]
        rw [hf0]; exact g_m.extMap_eq y_sph ⟨0, mem_closedBall_self zero_le_one⟩
      rw [hcore_eq]
      obtain ⟨y', hy'_iff, hy'_eq⟩ := hgm_pt y_sph
      rw [hy'_eq]
      intro hbase
      have hy'_ug : y' = u_g := (p1bStep2_shifted_dual_unique_hit E (hv_sph l)
        (fun s v => let ⟨w', _, hw'⟩ := hQ'_fr l s v; ⟨w', hw'⟩) ⟨0, mem_closedBall_self zero_le_one⟩ y').mp hbase
      exact hy_ne (hy'_iff.mp hy'_ug)
    · push Not at h12
      rw [swarmW04C_single_handle_tube T (by rw [hTx₀]; exact h12.le) (by rw [hTx₀]; exact hu.le)]
      have htm := swarmW04C_tube_handle_mem T (q := (u, ⟨0, mem_closedBall_self zero_le_one⟩))
        (by rw [hTx₀]; exact h12.le) (by rw [hTx₀]; exact hu.le)
      intro hbase
      have hInFfr : T.pipeChart.scaledEmbed (modelFramedTube4D T.η
          (euc2ProdToEuc4 (T.ρ₀⁻¹ • (u.1 - T.x₀), 0))) ∈ range F.framing :=
        hImg_in_F (T.pipeChart.scaledEmbed_subset_imgBall T.pipe_scale.le ⟨_, htm.1, rfl⟩)
      have hInFcore : T.pipeChart.scaledEmbed (modelFramedTube4D T.η
          (euc2ProdToEuc4 (T.ρ₀⁻¹ • (u.1 - T.x₀), 0))) ∈ range F.core := hF_base ⟨hInFfr, hbase⟩
      have hF_uniq : ∀ x₁ ∈ OpenD2 \ Z, ∀ x₂ : ClosedD2, F.core x₂ = discCoreMap4D F x₁ → x₂.1 = x₁ :=
        fun x₁ hx₁ x₂ hEq => congrArg Subtype.val
          (hF_core_inj (hEq.trans (discCoreMap4D_eq_core F ⟨x₁, Metric.ball_subset_closedBall hx₁.1⟩)))
      obtain ⟨wA, ⟨hwA_pl, hwA_cb⟩, hwA_eq⟩ := hFcore_pipe hF_uniq ⟨hInFcore, ⟨_, htm.1, rfl⟩⟩
      exact htm.2 ((T.pipeChart.scaledEmbed_injOn T.pipe_scale.le hwA_cb htm.1 hwA_eq) ▸ hwA_pl)
  have hBaseOut (u : ClosedD2) (hbase : C'.disc.core u ∈ E.T6.baseCarrier) :
      u ≠ y_D ∧ C'.disc.core u = C.disc.core u := by
    have hge : T.ρ₀ ≤ ‖u.1 - y_D.1‖ := by by_contra hlt; exact hInside_rho_avoid_base u (not_le.mp hlt) hbase
    have h1 : D'.core u = D_m.core u :=
      swarmW04CMultiTube_framing_outside (T := TU) (hdisj := hdisjU) (hη := hηU) fun _ => by rw [hTx₀]; exact hge
    exact ⟨fun hEq => by rw [hEq, sub_self, norm_zero] at hge; linarith [T.ρ₀_pos], by rw [hC'_core_eq_D' u, h1, hDm_core]⟩
  refine ⟨C', r_out', lt_trans hr_supp_pos hr_out'_gt, hr_out'_lt, hC'_fr_out, hC'_germ, hC'_rng, hC'_disjC, hBaseOut, ?_⟩
  ext u; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff]
  constructor
  · intro hu1
    have hbase : C'.disc.core u ∈ E.T6.baseCarrier := Or.inl (image_mono
      (fun q hq => Or.inl (by rw [hT, Tower.support, r₁.support_of_single_sheet (by simp)]; exact Or.inl hq)) hu1)
    obtain ⟨hne, hEqU⟩ := hBaseOut u hbase
    exact ⟨hEqU ▸ hu1, hne⟩
  · rintro ⟨hu1, hne⟩
    have hEqU : C'.disc.core u = C.disc.core u :=
      hC'_fr_out (u, ⟨0, mem_closedBall_self zero_le_one⟩) (hr_out'_lt.le.trans (hρ_other u (hY_sub hu1) hne))
    rwa [hEqU]

end SingleStage1Tube

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_stage1_patchDisc
#print axioms Poincare4DModern.Core.p1bStep2_tube_single_flatPatch_hit

