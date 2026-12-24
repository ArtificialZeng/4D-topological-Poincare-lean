import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ThinBodyModel4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 4a): Collar-Fixed Normal Thinning & Pinched Radial Extensions
(`OAI_SwarmP1BDirect_Step1_ThinCollar4D`)

Builds on `OAI_SwarmSep_ThinBodyModel4D.SmoothModelSurfaceStage4D.thinNormal` and `thinCollarModel4D`:
1. **`step1_collarFixedThinScalar` & `step1_thinNormal_disj_closed`**: shrinks `S_B` to `S_B_thin`
   preserving `b_B` and `coreSurface` identically while making `S_B_thin.toThickened.thickening`
   AND the `2 * ρ`-normal shell of every torus 100% disjoint from any closed set `A_cl` avoiding
   `S_B.toThickened.coreSurface ∪ Set.range b_B.map`.
2. **`pinchThinCollar4D`**: smooth radial-and-normal pinched collar connecting `S_B_thin.basis{A,B} l`
   (at `‖u‖ = 1`, inside the `2 * ρ`-normal shell) to `(S_B.basis{A,B} l).subDisc 0 η` (at `‖u‖ = 1/2`,
   within normal radius `η` of `thinCollarModel4D`'s zero-sheet core), staying 100% disjoint from `A_cl`!
3. **`step1_extendCap_to_thinNormal`** and **`step1_extendGrope_to_thinNormal`**: extends any
   `SmoothCap4D` or arbitrary-height `SmoothModelGrope4D _ (a + 1)` across `pinchThinCollar4D` onto
   `S_B_thin.basis{A,B} l`, completely avoiding `A_cl` (including along the gluing seam!).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — Collar-Fixed Normal Thinning Scalar & Disjointness -/

section CollarFixedThin

/-- Smooth radial normal-scaling scalar `lam : Euc2 → ℝ`:
`= 1` on `1 - δ ≤ ‖u‖`, `= ρ` on `‖u‖ ≤ 1 - 2 * δ`, in `[ρ, 1]` everywhere. -/
def step1_collarFixedThinScalar (δ ρ : ℝ) (u : Euc2) : ℝ :=
  ρ + (1 - ρ) * Real.smoothTransition
    ((‖u‖ ^ 2 - (1 - 2 * δ) ^ 2) / ((1 - δ) ^ 2 - (1 - 2 * δ) ^ 2))

lemma contDiff_step1_collarFixedThinScalar (δ ρ : ℝ) :
    ContDiff ℝ ∞ (step1_collarFixedThinScalar δ ρ) := by
  have hsq : ContDiff ℝ ∞ (fun u : Euc2 => ‖u‖ ^ 2) := by
    have hEq : (fun u : Euc2 => ‖u‖ ^ 2) = fun u => u 0 ^ 2 + u 1 ^ 2 := by
      funext u; rw [euc2_norm_sq_expand]
    rw [hEq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  exact contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((hsq.sub contDiff_const).div_const _)))

lemma step1_collarFixedThinScalar_bounds {δ ρ : ℝ} (hρ1 : ρ ≤ 1) (u : Euc2) :
    ρ ≤ step1_collarFixedThinScalar δ ρ u ∧ step1_collarFixedThinScalar δ ρ u ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg ((‖u‖ ^ 2 - (1 - 2 * δ) ^ 2) / ((1 - δ) ^ 2 - (1 - 2 * δ) ^ 2))
  have h1 := Real.smoothTransition.le_one ((‖u‖ ^ 2 - (1 - 2 * δ) ^ 2) / ((1 - δ) ^ 2 - (1 - 2 * δ) ^ 2))
  unfold step1_collarFixedThinScalar; constructor <;> nlinarith

lemma step1_collarFixedThinScalar_eq_one {δ ρ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {u : Euc2} (hu : 1 - δ ≤ ‖u‖) : step1_collarFixedThinScalar δ ρ u = 1 := by
  have hden : 0 < (1 - δ) ^ 2 - (1 - 2 * δ) ^ 2 := by nlinarith
  have hge : 1 ≤ (‖u‖ ^ 2 - (1 - 2 * δ) ^ 2) / ((1 - δ) ^ 2 - (1 - 2 * δ) ^ 2) :=
    (one_le_div hden).mpr (by nlinarith)
  unfold step1_collarFixedThinScalar
  rw [Real.smoothTransition.one_of_one_le hge]; ring

lemma step1_collarFixedThinScalar_eq_rho {δ ρ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    {u : Euc2} (hu : ‖u‖ ≤ 1 - 2 * δ) : step1_collarFixedThinScalar δ ρ u = ρ := by
  have hden : 0 < (1 - δ) ^ 2 - (1 - 2 * δ) ^ 2 := by nlinarith
  have hle : (‖u‖ ^ 2 - (1 - 2 * δ) ^ 2) / ((1 - δ) ^ 2 - (1 - 2 * δ) ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg u]) hden.le
  unfold step1_collarFixedThinScalar
  rw [Real.smoothTransition.zero_of_nonpos hle]; ring

lemma step1_collarFixedThinScalar_bdy {δ ρ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ∀ u ∈ BoundaryS1, step1_collarFixedThinScalar δ ρ u = 1 := fun u hu =>
  step1_collarFixedThinScalar_eq_one hδ0 hδ4 (by rw [mem_sphere_zero_iff_norm.mp hu]; linarith)

lemma step1_collarFixedThinScalar_seam {g : ℕ} (hg : 1 ≤ g) {δ ρ : ℝ} (hδ0 : 0 < δ) (hδ8 : δ ≤ 1 / 8) :
    ∀ l : Fin g, ∀ u : Euc2, ‖u - punctureCenter g l‖ = punctureRadius g →
      step1_collarFixedThinScalar δ ρ u = ρ := fun l u hu => by
  have hlt := punctureBall_norm_lt_quarter hg l hu.le
  exact step1_collarFixedThinScalar_eq_rho hδ0 (by linarith) (by linarith)

private lemma dist_torusThickMap_to_core {θ φ v : Euc2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) :
    ‖torusThickMap θ φ v - torusThickMap θ φ 0‖ = (1 / 4 : ℝ) * ‖v‖ := by
  have hsub : torusThickMap θ φ v - torusThickMap θ φ 0 =
      euc2ProdToEuc4 (((1 / 4 : ℝ) * v 0) • θ, ((1 / 4 : ℝ) * v 1) • φ) := by
    unfold torusThickMap
    have hsp : ∀ a₁ a₂ b₁ b₂ : Euc2, euc2ProdToEuc4 (a₁, b₁) - euc2ProdToEuc4 (a₂, b₂) =
        euc2ProdToEuc4 (a₁ - a₂, b₁ - b₂) := fun _ _ _ _ => by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [hsp]; congr 1; refine Prod.ext ?_ ?_ <;> (dsimp only; rw [← sub_smul]; congr 1; simp)
  rw [hsub]
  have hsq : ‖euc2ProdToEuc4 (((1 / 4 : ℝ) * v 0) • θ, ((1 / 4 : ℝ) * v 1) • φ)‖ ^ 2 = ((1 / 4 : ℝ) * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [euc2ProdToEuc4, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3,
      PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have hθ2 : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, hθ]; norm_num
    have hφ2 : φ 0 ^ 2 + φ 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, hφ]; norm_num
    have hv2 : v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := (euc2_norm_sq_expand v).symm
    calc _ = (1 / 4 : ℝ) ^ 2 * (v 0 ^ 2 * (θ 0 ^ 2 + θ 1 ^ 2) + v 1 ^ 2 * (φ 0 ^ 2 + φ 1 ^ 2)) := by ring
      _ = (1 / 4 : ℝ) ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by rw [hθ2, hφ2]; ring
      _ = ((1 / 4 : ℝ) * ‖v‖) ^ 2 := by rw [hv2]; ring
  nlinarith only [hsq, norm_nonneg v, norm_nonneg (euc2ProdToEuc4 (((1 / 4 : ℝ) * v 0) • θ, ((1 / 4 : ℝ) * v 1) • φ))]

/-- Given ANY closed set `A_cl` avoiding `S_B.toThickened.coreSurface ∪ Set.range b_B.map`,
finds `δ_col ∈ (0, 1/8]` and `ρ_max ∈ (0, 1/2]` such that for EVERY `ρ ∈ (0, ρ_max]`:
1. `(S_B.thinNormal ρ ... (step1_collarFixedThinScalar δ_col ρ)).toThickened.thickening` is disjoint from `A_cl`,
2. Every `2 * ρ`-normal torus shell `S_B.torusMap l '' {z ∈ modelPuncturedTorus4D | ‖torusThickInvV z‖ ≤ 2 * ρ}`
   is disjoint from `A_cl`! -/
theorem step1_thinNormal_disj_closed
    {K : Set M} {b_B : FramedDiskBoundary M K}
    (S_B : SmoothModelSurfaceStage4D b_B)
    (A_cl : Set M) (hA_closed : IsClosed A_cl)
    (hA_disj_core : Disjoint S_B.toThickened.coreSurface A_cl)
    (hA_disj_bdy : Disjoint (Set.range b_B.map) A_cl) :
    ∃ (δ_col ρ_max : ℝ) (hδ0 : 0 < δ_col) (hδ8 : δ_col ≤ 1 / 8) (_hρmax0 : 0 < ρ_max) (hρmax_half : ρ_max ≤ 1 / 2),
      ∀ (ρ : ℝ) (hρ0 : 0 < ρ) (hρ_le : ρ ≤ ρ_max),
        let S_thin := S_B.thinNormal ρ hρ0 (by linarith)
          (step1_collarFixedThinScalar δ_col ρ) (contDiff_step1_collarFixedThinScalar δ_col ρ)
          (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).1)
          (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).2)
          (step1_collarFixedThinScalar_bdy hδ0 (by linarith))
          (step1_collarFixedThinScalar_seam S_B.genus_pos hδ0 hδ8)
        Disjoint S_thin.toThickened.thickening A_cl ∧
        (∀ l : Fin S_B.toThickened.genus,
          Disjoint (S_B.torusMap l '' {z ∈ modelPuncturedTorus4D | ‖torusThickInvV z‖ ≤ 2 * ρ}) A_cl) := by
  classical
  let g := S_B.toThickened.genus
  have hg : 1 ≤ g := S_B.genus_pos
  let U_base_clear : Set Euc4 := S_B.baseOpenDom ∩ S_B.baseMap ⁻¹' A_clᶜ
  have hUbc_open : IsOpen U_base_clear :=
    S_B.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage S_B.isOpen_baseOpenDom hA_closed.isOpen_compl
  -- 1. Collar clearance near `‖u‖ = 1`!
  let K_bdy : Set Euc4 := handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1}
  have hKbdy_cpt : IsCompact K_bdy := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hcl : IsClosed {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1} :=
      isClosed_eq (continuous_subtype_val.comp continuous_fst).norm continuous_const
    exact hcl.isCompact.image isEmbedding_handleToEuc4.continuous
  have hKbdy_sub : K_bdy ⊆ U_base_clear := by
    rintro _ ⟨p, hp1, rfl⟩
    let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
    have hpb : p ∈ puncturedDiscBase g hg := fun l => by
      by_contra hlt; push Not at hlt
      have := punctureBall_norm_lt_quarter hg l hlt.le
      have hp1' : ‖(p.1 : Euc2)‖ = 1 := hp1; linarith
    refine ⟨S_B.base_subset_dom ⟨p, hpb, rfl⟩, ?_⟩
    change S_B.baseMap (handleToEuc4 p) ∉ A_cl
    rw [S_B.agrees_b pa]; exact Set.disjoint_left.mp hA_disj_bdy ⟨pa, rfl⟩
  obtain ⟨r_bdy, hrbdy_pos, hrbdy_sub⟩ := hKbdy_cpt.exists_thickening_subset_open hUbc_open hKbdy_sub
  let δ_col : ℝ := min (1 / 8) (r_bdy / 4)
  have hδ0 : 0 < δ_col := lt_min (by norm_num) (by positivity)
  have hδ8 : δ_col ≤ 1 / 8 := min_le_left _ _
  have hBase_col_clear : ∀ p : StandardHandle, 1 - 2 * δ_col ≤ ‖(p.1 : Euc2)‖ →
      S_B.baseMap (handleToEuc4 p) ∉ A_cl := fun p hp => by
    have hp_pos : 0 < ‖(p.1 : Euc2)‖ := by linarith
    let u1 : Euc2 := ‖(p.1 : Euc2)‖⁻¹ • (p.1 : Euc2)
    have hu1 : ‖u1‖ = 1 := by
      dsimp [u1]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp_pos, inv_mul_cancel₀ hp_pos.ne']
    let q : StandardHandle := (⟨u1, mem_closedBall_zero_iff.mpr hu1.le⟩, p.2)
    have hq_mem : handleToEuc4 q ∈ K_bdy := ⟨q, hu1, rfl⟩
    have hdist : dist (handleToEuc4 p) (handleToEuc4 q) < r_bdy := by
      rw [dist_eq_norm]
      have hsub : handleToEuc4 p - handleToEuc4 q = euc2ProdToEuc4 ((p.1 : Euc2) - u1, 0) := by
        ext i; fin_cases i <;> simp [handleToEuc4, euc2ProdToEuc4, q]
      have hsq : ‖euc2ProdToEuc4 ((p.1 : Euc2) - u1, 0)‖ = ‖(p.1 : Euc2) - u1‖ := by
        have h1 : ‖euc2ProdToEuc4 ((p.1 : Euc2) - u1, 0)‖ ^ 2 = ‖(p.1 : Euc2) - u1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, euc2_norm_sq_expand, Fin.sum_univ_four]
          simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
        nlinarith only [h1, norm_nonneg (euc2ProdToEuc4 ((p.1 : Euc2) - u1, 0)), norm_nonneg ((p.1 : Euc2) - u1)]
      rw [hsub, hsq]
      have hpu : (p.1 : Euc2) - u1 = (‖(p.1 : Euc2)‖ - 1) • u1 := by
        rw [sub_smul, one_smul]; dsimp [u1]; rw [smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul]
      rw [hpu, norm_smul, Real.norm_eq_abs, hu1, mul_one, abs_of_nonpos (by linarith [mem_closedBall_zero_iff.mp p.1.2])]
      have hδr : δ_col ≤ r_bdy / 4 := min_le_right _ _
      linarith
    exact (hrbdy_sub (Metric.mem_thickening_iff.mpr ⟨_, hq_mem, hdist⟩)).2
  -- 2. Base core clearance!
  let K_bcore : Set Euc4 := handleToEuc4 '' (puncturedDiscBase g hg ∩ {p : StandardHandle | (p.2 : Euc2) = 0})
  have hKbcore_cpt : IsCompact K_bcore :=
    ((isCompact_puncturedDiscBase g hg).inter_right
      (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)).image
      isEmbedding_handleToEuc4.continuous
  have hKbcore_sub : K_bcore ⊆ U_base_clear := by
    rintro _ ⟨p, ⟨hp, hp0⟩, rfl⟩
    refine ⟨S_B.base_subset_dom ⟨p, hp, rfl⟩, Set.disjoint_left.mp hA_disj_core ?_⟩
    rw [S_B.coreSurface_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, ⟨hp, hp0⟩, rfl⟩, rfl⟩
  obtain ⟨r_bc, hrbc_pos, hrbc_sub⟩ := hKbcore_cpt.exists_thickening_subset_open hUbc_open hKbcore_sub
  -- 3. Torus core clearance for every `l : Fin g`!
  have htor_core_cpt : IsCompact modelPuncturedTorusCore := by
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    refine hcl.isCompact.image ?_
    have hfun : (fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) =
        fun q => euc2ProdToEuc4 (q.1.1, q.2.1) := by
      funext q; simp [torusThickMap]
    rw [hfun]
    exact contDiff_euc2ProdToEuc4.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have htor_clear : ∀ l : Fin g, ∃ r_t > 0,
      Metric.thickening r_t modelPuncturedTorusCore ⊆ S_B.torusOpenDom l ∩ (S_B.torusMap l) ⁻¹' A_clᶜ := fun l => by
    have hopen : IsOpen (S_B.torusOpenDom l ∩ (S_B.torusMap l) ⁻¹' A_clᶜ) :=
      (S_B.contMDiffOn_torusMap l).continuousOn.isOpen_inter_preimage (S_B.isOpen_torusOpenDom l) hA_closed.isOpen_compl
    have hsub : modelPuncturedTorusCore ⊆ S_B.torusOpenDom l ∩ (S_B.torusMap l) ⁻¹' A_clᶜ := fun z hz => by
      rcases hz with ⟨⟨θ, φ⟩, hpunc, rfl⟩
      have hmem : torusThickMap θ.1 φ.1 0 ∈ modelPuncturedTorus4D :=
        ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hpunc, trivial⟩, rfl⟩
      refine ⟨S_B.torus_subset_dom l hmem, Set.disjoint_left.mp hA_disj_core ?_⟩
      rw [S_B.coreSurface_eq]; exact Or.inr (mem_iUnion.mpr ⟨l, _, ⟨(θ, φ), hpunc, rfl⟩, rfl⟩)
    exact htor_core_cpt.exists_thickening_subset_open hopen hsub
  choose r_t hrt_pos hrt_sub using htor_clear
  have : Nonempty (Fin g) := ⟨⟨0, by omega⟩⟩
  let r_tor : ℝ := (Finset.univ.image r_t).min' (Finset.Nonempty.image Finset.univ_nonempty r_t)
  have hrtor_pos : 0 < r_tor := by
    dsimp [r_tor]; rw [Finset.lt_min'_iff]; rintro _ hmem
    rcases Finset.mem_image.mp hmem with ⟨l, -, rfl⟩; exact hrt_pos l
  let ρ_max : ℝ := min (1 / 2) (min (r_bc / 2) r_tor)
  have hρmax_pos : 0 < ρ_max := lt_min (by norm_num) (lt_min (by positivity) hrtor_pos)
  refine ⟨δ_col, ρ_max, hδ0, hδ8, hρmax_pos, min_le_left _ _, fun ρ hρ0 hρ_le => ?_⟩
  have hρ_half : ρ ≤ 1 / 2 := hρ_le.trans (min_le_left _ _)
  have hρ_bc : ρ < r_bc := by have := hρ_le.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hρ_tor : ∀ l : Fin g, ρ ≤ r_t l := fun l =>
    (hρ_le.trans ((min_le_right _ _).trans (min_le_right _ _))).trans
      (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩))
  have htor_2ρ : ∀ l : Fin g,
      Disjoint (S_B.torusMap l '' {z ∈ modelPuncturedTorus4D | ‖torusThickInvV z‖ ≤ 2 * ρ}) A_cl := fun l => by
    rw [Set.disjoint_left]; rintro _ ⟨z, ⟨⟨⟨⟨θ, φ⟩, v⟩, ⟨hpunc, -⟩, rfl⟩, hv2ρ⟩, rfl⟩ hA
    have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
    rw [hinv.2.2] at hv2ρ
    have hdist : dist (torusThickMap θ.1 φ.1 v.1) (torusThickMap θ.1 φ.1 0) < r_t l := by
      rw [dist_eq_norm, dist_torusThickMap_to_core (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)]
      linarith [hρ_tor l]
    exact (hrt_sub l (Metric.mem_thickening_iff.mpr ⟨_, ⟨(θ, φ), hpunc, rfl⟩, hdist⟩)).2 hA
  refine ⟨?_, htor_2ρ⟩
  rw [Set.disjoint_left]; intro y hyT hA
  rcases hyT with ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | hyTor
  · by_cases hcol : 1 - 2 * δ_col ≤ ‖(p.1 : Euc2)‖
    · let s := step1_collarFixedThinScalar δ_col ρ p.1.1
      have hs_bd := step1_collarFixedThinScalar_bounds (δ := δ_col) (by linarith : ρ ≤ 1) p.1.1
      let q : StandardHandle := (p.1, ⟨s • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]; nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc2)])⟩)
      have hEq : baseNormalScale4D (step1_collarFixedThinScalar δ_col ρ) (handleToEuc4 p) = handleToEuc4 q := by
        simp [baseNormalScale4D, handleToEuc4, q, s]
      exact hBase_col_clear q hcol (by change S_B.baseMap (baseNormalScale4D _ (handleToEuc4 p)) ∈ A_cl at hA; rwa [hEq] at hA)
    · push Not at hcol
      have hs_eq : step1_collarFixedThinScalar δ_col ρ p.1.1 = ρ :=
        step1_collarFixedThinScalar_eq_rho hδ0 (by linarith) hcol.le
      let q0 : StandardHandle := (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hq0_mem : handleToEuc4 q0 ∈ K_bcore := ⟨q0, ⟨hp, rfl⟩, rfl⟩
      have hdist : dist (baseNormalScale4D (step1_collarFixedThinScalar δ_col ρ) (handleToEuc4 p)) (handleToEuc4 q0) < r_bc := by
        rw [dist_eq_norm]
        have hsub : baseNormalScale4D (step1_collarFixedThinScalar δ_col ρ) (handleToEuc4 p) - handleToEuc4 q0 =
            euc2ProdToEuc4 (0, ρ • p.2.1) := by
          unfold baseNormalScale4D handleToEuc4
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, hs_eq]
          ext i; fin_cases i <;> simp [euc2ProdToEuc4, q0]
        have hnorm : ‖euc2ProdToEuc4 (0, ρ • p.2.1)‖ = ρ * ‖(p.2 : Euc2)‖ := by
          have h1 : ‖euc2ProdToEuc4 (0, ρ • p.2.1)‖ ^ 2 = (ρ * ‖(p.2 : Euc2)‖) ^ 2 := by
            rw [mul_pow, euc2_norm_sq_expand, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
            simp only [euc2ProdToEuc4, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3,
              PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]; ring
          have hnn : 0 ≤ ρ * ‖(p.2 : Euc2)‖ := mul_nonneg hρ0.le (norm_nonneg (p.2 : Euc2))
          nlinarith only [h1, hnn, norm_nonneg (euc2ProdToEuc4 (0, ρ • p.2.1))]
        rw [hsub, hnorm]; nlinarith [mem_closedBall_zero_iff.mp p.2.2]
      exact (hrbc_sub (Metric.mem_thickening_iff.mpr ⟨_, hq0_mem, hdist⟩)).2 hA
  · rcases mem_iUnion.mp hyTor with ⟨l, z, hz, rfl⟩
    rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpunc, -⟩, rfl⟩
    have hts : torusNormalScale ρ (torusThickMap θ.1 φ.1 v.1) = torusThickMap θ.1 φ.1 (ρ • v.1) :=
      torusNormalScale_torusThickMap (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2)
        (mem_closedBall_zero_iff.mp v.2)
    have hv_le : ‖ρ • v.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]; nlinarith [mem_closedBall_zero_iff.mp v.2, hρ_half]
    have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv_le
    have hmem : torusNormalScale ρ (torusThickMap θ.1 φ.1 v.1) ∈ {z ∈ modelPuncturedTorus4D | ‖torusThickInvV z‖ ≤ 2 * ρ} := by
      rw [hts]
      refine ⟨⟨((θ, φ), ⟨ρ • v.1, mem_closedBall_zero_iff.mpr hv_le⟩), ⟨hpunc, trivial⟩, rfl⟩, ?_⟩
      rw [hinv.2.2, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]; nlinarith [mem_closedBall_zero_iff.mp v.2]
    exact Set.disjoint_left.mp (htor_2ρ l) ⟨_, hmem, rfl⟩ hA

end CollarFixedThin

/-! ## Section 2 — Pinched Radial Collar `pinchThinCollar4D` -/

section PinchThinCollar

/-- Radial-and-normal pre-pinch map sending `1/2 ≤ ‖u‖ ≤ 1` linearly to `1 ≤ ‖u'‖ ≤ 5/4`
and scaling `w` by `step1_collarFixedThinScalar δ_p η u` (`= η` on `‖u‖ ≤ 1 - 2 * δ_p`, `= 1` on `‖u‖ ≥ 1 - δ_p`). -/
def pinchPre4D (η δ_p : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (((3 / 4 + (1 / 2 : ℝ) * ‖(euc4ToEuc2Prod z).1‖) * ‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1,
    step1_collarFixedThinScalar δ_p η (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)

/-- Explicit smooth inverse of `pinchPre4D η δ_p` on `{z | 3 / 4 < ‖(euc4ToEuc2Prod z).1‖}`. -/
def pinchPreInv4D (η δ_p : ℝ) (y : Euc4) : Euc4 :=
  let u' := (euc4ToEuc2Prod y).1
  let u := ((2 * ‖u'‖ - 3 / 2) * ‖u'‖⁻¹) • u'
  euc2ProdToEuc4 (u, (step1_collarFixedThinScalar δ_p η u)⁻¹ • (euc4ToEuc2Prod y).2)

lemma pinchPre4D_norm_fst {η δ_p : ℝ} {z : Euc4} (hz : (euc4ToEuc2Prod z).1 ≠ 0) :
    ‖(euc4ToEuc2Prod (pinchPre4D η δ_p z)).1‖ = 3 / 4 + (1 / 2 : ℝ) * ‖(euc4ToEuc2Prod z).1‖ := by
  unfold pinchPre4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs]
  have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := norm_pos_iff.mpr hz
  rw [abs_of_pos (by positivity), mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]

lemma pinchPre4D_leftInv {η δ_p : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {z : Euc4}
    (hz : (euc4ToEuc2Prod z).1 ≠ 0) : pinchPreInv4D η δ_p (pinchPre4D η δ_p z) = z := by
  have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := norm_pos_iff.mpr hz
  have hnu : ‖(euc4ToEuc2Prod (pinchPre4D η δ_p z)).1‖ = 3 / 4 + (1 / 2 : ℝ) * ‖(euc4ToEuc2Prod z).1‖ :=
    pinchPre4D_norm_fst hz
  have hu_back : ((2 * ‖(euc4ToEuc2Prod (pinchPre4D η δ_p z)).1‖ - 3 / 2) *
      ‖(euc4ToEuc2Prod (pinchPre4D η δ_p z)).1‖⁻¹) • (euc4ToEuc2Prod (pinchPre4D η δ_p z)).1 =
      (euc4ToEuc2Prod z).1 := by
    rw [hnu]; unfold pinchPre4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
    have hcoeff : (2 * (3 / 4 + 1 / 2 * ‖(euc4ToEuc2Prod z).1‖) - 3 / 2) *
        (3 / 4 + 1 / 2 * ‖(euc4ToEuc2Prod z).1‖)⁻¹ *
        ((3 / 4 + 1 / 2 * ‖(euc4ToEuc2Prod z).1‖) * ‖(euc4ToEuc2Prod z).1‖⁻¹) = 1 := by
      have hden : (3 / 4 + (1 / 2 : ℝ) * ‖(euc4ToEuc2Prod z).1‖) ≠ 0 := by positivity
      field_simp [hpos.ne', hden]; ring
    rw [hcoeff, one_smul]
  unfold pinchPreInv4D; dsimp only; rw [hu_back]
  have hs_pos : 0 < step1_collarFixedThinScalar δ_p η (euc4ToEuc2Prod z).1 :=
    lt_of_lt_of_le hη0 (step1_collarFixedThinScalar_bounds hη1 _).1
  unfold pinchPre4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

private lemma contDiff_smulEuc2_tb : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => p.1 • p.2) := by
  have hpi : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => fun i : Fin 2 => ![p.1 * p.2 0, p.1 * p.2 1] i) :=
    contDiff_pi.mpr fun i => by
      fin_cases i
      · exact contDiff_fst.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd)
      · exact contDiff_fst.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd)
  have hEq : (fun p : ℝ × Euc2 => p.1 • p.2) = fun p => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1 * p.2 0, p.1 * p.2 1] := by
    funext p; ext i; fin_cases i <;> simp
  rw [hEq]; exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hpi

lemma contDiffOn_pinchPre4D (η δ_p : ℝ) :
    ContDiffOn ℝ ∞ (pinchPre4D η δ_p) {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} := by
  let U : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0}
  have hf1 : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) U :=
    (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffOn
  have hf2 : ContDiffOn ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) U :=
    (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffOn
  have hn : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) U :=
    fun z hz => ((contDiffAt_id.norm ℝ hz).comp z (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt).contDiffWithinAt
  have hc1 : ContDiffOn ℝ ∞ (fun z : Euc4 => (3 / 4 + (1 / 2 : ℝ) * ‖(euc4ToEuc2Prod z).1‖) * ‖(euc4ToEuc2Prod z).1‖⁻¹) U :=
    (contDiffOn_const.add (contDiffOn_const.mul hn)).mul (hn.inv fun z hz => norm_ne_zero_iff.mpr hz)
  have hc2 : ContDiffOn ℝ ∞ (fun z : Euc4 => step1_collarFixedThinScalar δ_p η (euc4ToEuc2Prod z).1) U :=
    (contDiff_step1_collarFixedThinScalar δ_p η).comp_contDiffOn hf1
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn
    ((contDiff_smulEuc2_tb.comp_contDiffOn (hc1.prodMk hf1)).prodMk
      (contDiff_smulEuc2_tb.comp_contDiffOn (hc2.prodMk hf2)))

lemma contDiffOn_pinchPreInv4D {η δ_p : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ContDiffOn ℝ ∞ (pinchPreInv4D η δ_p) {y : Euc4 | 3 / 4 < ‖(euc4ToEuc2Prod y).1‖} := by
  let U : Set Euc4 := {y : Euc4 | 3 / 4 < ‖(euc4ToEuc2Prod y).1‖}
  have hf1 : ContDiffOn ℝ ∞ (fun y : Euc4 => (euc4ToEuc2Prod y).1) U :=
    (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffOn
  have hf2 : ContDiffOn ℝ ∞ (fun y : Euc4 => (euc4ToEuc2Prod y).2) U :=
    (contDiff_snd.comp contDiff_euc4ToEuc2Prod).contDiffOn
  have hn : ContDiffOn ℝ ∞ (fun y : Euc4 => ‖(euc4ToEuc2Prod y).1‖) U :=
    fun y hy => ((contDiffAt_id.norm ℝ (by
      have hy' : 3 / 4 < ‖(euc4ToEuc2Prod y).1‖ := hy
      intro h0; change (euc4ToEuc2Prod y).1 = 0 at h0; rw [h0, norm_zero] at hy'; linarith)).comp y
      (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt).contDiffWithinAt
  have hc1 : ContDiffOn ℝ ∞ (fun y : Euc4 => (2 * ‖(euc4ToEuc2Prod y).1‖ - 3 / 2) * ‖(euc4ToEuc2Prod y).1‖⁻¹) U :=
    ((contDiffOn_const.mul hn).sub contDiffOn_const).mul (hn.inv fun y hy => by
      have hy' : 3 / 4 < ‖(euc4ToEuc2Prod y).1‖ := hy; linarith)
  have hu : ContDiffOn ℝ ∞ (fun y : Euc4 => ((2 * ‖(euc4ToEuc2Prod y).1‖ - 3 / 2) * ‖(euc4ToEuc2Prod y).1‖⁻¹) • (euc4ToEuc2Prod y).1) U :=
    contDiff_smulEuc2_tb.comp_contDiffOn (hc1.prodMk hf1)
  have hc2 : ContDiffOn ℝ ∞ (fun y : Euc4 => (step1_collarFixedThinScalar δ_p η
      (((2 * ‖(euc4ToEuc2Prod y).1‖ - 3 / 2) * ‖(euc4ToEuc2Prod y).1‖⁻¹) • (euc4ToEuc2Prod y).1))⁻¹) U :=
    ((contDiff_step1_collarFixedThinScalar δ_p η).comp_contDiffOn hu).inv
      fun y _ => (lt_of_lt_of_le hη0 (step1_collarFixedThinScalar_bounds hη1 _).1).ne'
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn (hu.prodMk (contDiff_smulEuc2_tb.comp_contDiffOn (hc2.prodMk hf2)))

lemma pinchPre4D_bijective_fderiv {η δ_p : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) {z : Euc4}
    (hz : (euc4ToEuc2Prod z).1 ≠ 0) : Function.Bijective (fderiv ℝ (pinchPre4D η δ_p) z) := by
  have h1 : DifferentiableAt ℝ (pinchPre4D η δ_p) z :=
    ((contDiffOn_pinchPre4D η δ_p).contDiffAt ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds hz)).differentiableAt (by simp)
  have hmem : pinchPre4D η δ_p z ∈ {y : Euc4 | 3 / 4 < ‖(euc4ToEuc2Prod y).1‖} := by
    change 3 / 4 < ‖(euc4ToEuc2Prod (pinchPre4D η δ_p z)).1‖
    rw [pinchPre4D_norm_fst hz]; linarith [norm_pos_iff.mpr hz]
  have h2 : DifferentiableAt ℝ (pinchPreInv4D η δ_p) (pinchPre4D η δ_p z) :=
    ((contDiffOn_pinchPreInv4D hη0 hη1).contDiffAt
      ((isOpen_lt continuous_const euc4FstCLM.continuous.norm).mem_nhds hmem)).differentiableAt (by simp)
  have hEv : (pinchPreInv4D η δ_p ∘ pinchPre4D η δ_p) =ᶠ[𝓝 z] id := by
    filter_upwards [(isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds hz] with w hw
    exact pinchPre4D_leftInv hη0 hη1 hw
  have hfd : (fderiv ℝ (pinchPreInv4D η δ_p) (pinchPre4D η δ_p z)).comp (fderiv ℝ (pinchPre4D η δ_p) z) =
      ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z h2 h1, hEv.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (pinchPre4D η δ_p) z) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hfd
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hfd
    calc a = _ := by simpa using ha.symm
      _ = _ := by rw [hab]
      _ = b := by simpa using hb
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Pinched radial collar `thinCollarModel4D ρ side ∘ pinchPre4D η δ_p`. -/
def pinchThinCollar4D (ρ η δ_p : ℝ) (side : Bool) (z : Euc4) : Euc4 :=
  thinCollarModel4D ρ side (pinchPre4D η δ_p z)

lemma pinchThinCollar4D_at_one {ρ η δ_p : ℝ} (hδ0 : 0 < δ_p) (hδ4 : δ_p ≤ 1 / 4)
    (side : Bool) (p : attachingRegion) :
    pinchThinCollar4D ρ η δ_p side (handleToEuc4 p.1) =
      torusNormalScale ρ (if side then torusBasisBMap p else torusBasisAMap p) := by
  unfold pinchThinCollar4D pinchPre4D
  have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hp1, inv_one, mul_one]
  rw [step1_collarFixedThinScalar_eq_one hδ0 hδ4 (by rw [hp1]; linarith), one_smul,
    show (3 / 4 : ℝ) + 1 / 2 = 5 / 4 by norm_num]
  exact thinCollarModel4D_at_five_fourths ρ side p

lemma pinchThinCollar4D_at_half {ρ η δ_p : ℝ} (hδ0 : 0 < δ_p) (hδ4 : δ_p ≤ 1 / 4)
    (hη0 : 0 < η) (hη32 : η ≤ 1 / 32) (side : Bool) (p : attachingRegion) :
    pinchThinCollar4D ρ η δ_p side (affDisc4D 0 (1 / 2) (handleToEuc4 p.1)) =
      if side then torusBasisBMap (subDiscAttachingCoord (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hη0 hη32 p)
      else torusBasisAMap (subDiscAttachingCoord (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hη0 hη32 p) := by
  have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have haff : affDisc4D 0 (1 / 2) (handleToEuc4 p.1) = euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1.1, p.1.2.1) := by
    simp [affDisc4D, handleToEuc4]
  have hnu : ‖(1 / 2 : ℝ) • (p.1.1 : Euc2)‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]
  have hsc : step1_collarFixedThinScalar δ_p η ((1 / 2 : ℝ) • p.1.1.1) = η :=
    step1_collarFixedThinScalar_eq_rho hδ0 hδ4 (by rw [hnu]; linarith)
  have hpre : pinchPre4D η δ_p (affDisc4D 0 (1 / 2) (handleToEuc4 p.1)) =
      handleToEuc4 (subDiscAttachingCoord (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hη0 hη32 p).1 := by
    rw [haff]; unfold pinchPre4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hnu, hsc]
    simp only [handleToEuc4, subDiscAttachingCoord, Real.sin_zero, zero_add]
    congr 1; refine Prod.ext ?_ ?_
    · rw [smul_smul]; norm_num
    · ext i; fin_cases i <;> simp
  unfold pinchThinCollar4D; rw [hpre]; exact thinCollarModel4D_at_one ρ side _

end PinchThinCollar

/-! ## Section 3 — Pinched Extensions of Caps & Arbitrary-Height Gropes Avoiding `A_cl` -/

section PinchedExtensions

private lemma step1_exists_pinch_eta
    {K : Set M} {b_B : FramedDiskBoundary M K}
    (S_B : SmoothModelSurfaceStage4D b_B) (l : Fin S_B.toThickened.genus) (side : Bool)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ_lt1 : ρ < 1)
    (A_cl : Set M) (hA_closed : IsClosed A_cl)
    (hA_disj_core : Disjoint
      (S_B.torusMap l '' (thinCollarModel4D ρ side ''
        {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ (euc4ToEuc2Prod z).2 = 0})) A_cl) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 32 ∧
      Disjoint (S_B.torusMap l '' (thinCollarModel4D ρ side ''
        {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ η})) A_cl := by
  let U_clr : Set Euc4 := thinCollarDom ρ ∩ (S_B.torusMap l ∘ thinCollarModel4D ρ side) ⁻¹' A_clᶜ
  have hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (S_B.torusMap l ∘ thinCollarModel4D ρ side)
      (thinCollarDom ρ ∩ thinCollarModel4D ρ side ⁻¹' S_B.torusOpenDom l) :=
    (S_B.contMDiffOn_torusMap l).comp ((thinCollarModel4D_contDiffOn ρ side).mono inter_subset_left).contMDiffOn fun _ hz => hz.2
  let U_dom : Set Euc4 := thinCollarDom ρ ∩ thinCollarModel4D ρ side ⁻¹' S_B.torusOpenDom l
  have hUdom_open : IsOpen U_dom :=
    (thinCollarModel4D_contDiffOn ρ side).continuousOn.isOpen_inter_preimage (isOpen_thinCollarDom ρ) (S_B.isOpen_torusOpenDom l)
  let U_ok : Set Euc4 := U_dom ∩ (S_B.torusMap l ∘ thinCollarModel4D ρ side) ⁻¹' A_clᶜ
  have hUok_open : IsOpen U_ok := hF_cd.continuousOn.isOpen_inter_preimage hUdom_open hA_closed.isOpen_compl
  let K_core : Set Euc4 :=
    {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ (euc4ToEuc2Prod z).2 = 0}
  have hKcore_cl : IsClosed K_core :=
    (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
      ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_eq euc4SndCLM.continuous continuous_const))
  have hKcore_cpt : IsCompact K_core :=
    (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hKcore_cl fun z hz => by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, euc2_norm_sq_expand, Fin.sum_univ_four]
        have h2 : (euc4ToEuc2Prod z).2 0 = 0 ∧ (euc4ToEuc2Prod z).2 1 = 0 := by rw [hz.2.2]; exact ⟨rfl, rfl⟩
        simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs] at h2 ⊢; rw [h2.1, h2.2]; ring
      nlinarith only [hsq, hz.1, hz.2.1, norm_nonneg z]
  have hKcore_sub : K_core ⊆ U_ok := fun z hz => by
    have hw : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := by rw [hz.2.2, norm_zero]; norm_num
    refine ⟨⟨thinCollarDom_of_band hρ0 hρ_lt1 hz.1 hz.2.1 hw,
      S_B.torus_subset_dom l (thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hz.1 hz.2.1 hw)⟩, ?_⟩
    exact Set.disjoint_left.mp hA_disj_core ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  obtain ⟨r_c, hrc_pos, hrc_sub⟩ := hKcore_cpt.exists_thickening_subset_open hUok_open hKcore_sub
  refine ⟨min (1 / 32) (r_c / 2), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  rw [Set.disjoint_left]; rintro _ ⟨_, ⟨z, ⟨h1, h2, hw⟩, rfl⟩, rfl⟩ hA
  let z0 : Euc4 := euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)
  have hz0_mem : z0 ∈ K_core := ⟨by simpa [z0] using h1, by simpa [z0] using h2, by simp [z0]⟩
  have hdist : dist z z0 < r_c := by
    rw [dist_eq_norm]
    have hsq : ‖z - z0‖ ^ 2 = ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, euc2_norm_sq_expand, Fin.sum_univ_four]
      simp [z0, euc2ProdToEuc4, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    have hle : ‖(euc4ToEuc2Prod z).2‖ ≤ r_c / 2 := hw.trans (min_le_right _ _)
    nlinarith only [hsq, hle, hrc_pos, norm_nonneg (z - z0), norm_nonneg (euc4ToEuc2Prod z).2]
  exact (hrc_sub (Metric.mem_thickening_iff.mpr ⟨z0, hz0_mem, hdist⟩)).2 hA

/-- Extends a `SmoothCap4D (S_B.basis{A,B} l)` onto `(S_B.thinNormal ρ ...).basis{A,B} l`
across `pinchThinCollar4D`, staying 100% disjoint from `A_cl` (even along the gluing seam!). -/
theorem step1_extendCap_to_thinNormal
    {K : Set M} {b_B : FramedDiskBoundary M K}
    (S_B : SmoothModelSurfaceStage4D b_B) (l : Fin S_B.toThickened.genus) (side : Bool)
    {δ_col ρ : ℝ} (hδ0 : 0 < δ_col) (hδ8 : δ_col ≤ 1 / 8) (hρ0 : 0 < ρ) (hρ_half : ρ ≤ 1 / 2)
    (C : SmoothCap4D (if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l))
    (hC_disj_SB : Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S_B.toThickened.thickening)
    (A_cl : Set M) (hA_closed : IsClosed A_cl)
    (hA_disj_Ccore : Disjoint (Set.range C.disc.core) A_cl)
    (hA_disj_2ρ : Disjoint (S_B.torusMap l '' {z ∈ modelPuncturedTorus4D | ‖torusThickInvV z‖ ≤ 2 * ρ}) A_cl)
    (hA_disj_colCore : Disjoint
      (S_B.torusMap l '' (thinCollarModel4D ρ side ''
        {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ (euc4ToEuc2Prod z).2 = 0})) A_cl)
    (V_clear : Set M) (hVclear_open : IsOpen V_clear)
    (hVclear_tor : S_B.torusMap l '' modelPuncturedTorus4D ⊆ V_clear)
    (hVclear_K : Disjoint V_clear K) :
    let S_thin := S_B.thinNormal ρ hρ0 (by linarith)
      (step1_collarFixedThinScalar δ_col ρ) (contDiff_step1_collarFixedThinScalar δ_col ρ)
      (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).1)
      (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).2)
      (step1_collarFixedThinScalar_bdy hδ0 (by linarith))
      (step1_collarFixedThinScalar_seam S_B.genus_pos hδ0 hδ8)
    let b_thin := if side then S_thin.toThickened.basisB l else S_thin.toThickened.basisA l
    ∃ C_ext : SmoothCap4D b_thin,
      Set.range C_ext.disc.framing ⊆
        Set.range C.disc.framing ∪
          (S_B.torusMap l '' (thinCollarModel4D ρ side ''
            {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) ∪
          V_clear ∧
      Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) S_thin.toThickened.thickening ∧
      Disjoint (Set.range C_ext.disc.framing) A_cl := by
  classical
  have hρ_lt1 : ρ < 1 := by linarith
  let S_thin := S_B.thinNormal ρ hρ0 (by linarith)
    (step1_collarFixedThinScalar δ_col ρ) (contDiff_step1_collarFixedThinScalar δ_col ρ)
    (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).1)
    (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).2)
    (step1_collarFixedThinScalar_bdy hδ0 (by linarith))
    (step1_collarFixedThinScalar_seam S_B.genus_pos hδ0 hδ8)
  let b_thin := if side then S_thin.toThickened.basisB l else S_thin.toThickened.basisA l
  -- Step 1: Choose `η ∈ (0, 1/32]` so BOTH `C.subCap 0 η` AND the `η`-pinched collar avoid `A_cl`!
  obtain ⟨η₁, hη1_pos, hη1_32, hη1_disj⟩ := step1_exists_pinch_eta S_B l side hρ0 hρ_lt1 A_cl hA_closed hA_disj_colCore
  have hC_sub_clear : ∃ (η₂ : ℝ) (hη2_0 : 0 < η₂) (hη2_32 : η₂ ≤ 1 / 32),
      Disjoint (Set.range (C.subCap (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hη2_0 hη2_32).disc.framing) A_cl := by
    let U_c : Set Euc4 := C.disc.extMap ⁻¹' A_clᶜ
    have hUc_open : IsOpen U_c := hA_closed.isOpen_compl.preimage C.disc.contMDiff_extMap.continuous
    let K_0 : Set Euc4 := handleToEuc4 '' {p : StandardHandle | (p.2 : Euc2) = 0}
    have hK0_cpt : IsCompact K_0 := by
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      exact (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).isCompact.image
        isEmbedding_handleToEuc4.continuous
    have hK0_sub : K_0 ⊆ U_c := by
      rintro _ ⟨p, hp0, rfl⟩; change C.disc.extMap (handleToEuc4 p) ∉ A_cl
      rw [C.disc.extMap_eq]
      exact Set.disjoint_left.mp hA_disj_Ccore ⟨p.1, by
        change C.disc.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) = C.disc.framing p
        congr 1; exact Prod.ext rfl (Subtype.ext hp0.symm)⟩
    obtain ⟨r_0, hr0_pos, hr0_sub⟩ := hK0_cpt.exists_thickening_subset_open hUc_open hK0_sub
    refine ⟨min (1 / 32) (r_0 / 2), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hA
    let q0 : StandardHandle := (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
    let η₂ := min (1 / 32) (r_0 / 2)
    have hdist : dist (euc2ProdToEuc4 (p.1.1, WithLp.toLp 2 ![η₂ * p.2.1 0, Real.sin 0 + η₂ * p.2.1 1])) (handleToEuc4 q0) < r_0 := by
      rw [dist_eq_norm]
      have hsq : ‖euc2ProdToEuc4 (p.1.1, WithLp.toLp 2 ![η₂ * p.2.1 0, Real.sin 0 + η₂ * p.2.1 1]) - handleToEuc4 q0‖ ^ 2 =
          η₂ ^ 2 * ‖(p.2 : Euc2)‖ ^ 2 := by
        rw [euc2_norm_sq_expand, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [PiLp.sub_apply, handleToEuc4, euc2ProdToEuc4, mkEuc4_apply_0, mkEuc4_apply_1,
          mkEuc4_apply_2, mkEuc4_apply_3, q0, PiLp.zero_apply, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_zero, zero_add,
          sub_self, sub_zero, Real.norm_eq_abs, sq_abs]; ring
      have hle : η₂ ≤ r_0 / 2 := min_le_right _ _
      have hη2_nn : 0 ≤ η₂ := (lt_min (by norm_num) (by positivity)).le
      have hp2 : ‖(p.2 : Euc2)‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc2)]
      have hsq_le : η₂ ^ 2 * ‖(p.2 : Euc2)‖ ^ 2 ≤ (r_0 / 2) ^ 2 := by nlinarith [sq_nonneg η₂]
      nlinarith only [hsq, hsq_le, hr0_pos,
        norm_nonneg (euc2ProdToEuc4 (p.1.1, WithLp.toLp 2 ![η₂ * p.2.1 0, Real.sin 0 + η₂ * p.2.1 1]) - handleToEuc4 q0)]
    let q_sub : StandardHandle :=
      (p.1, ⟨WithLp.toLp 2 ![η₂ * p.2.1 0, Real.sin 0 + η₂ * p.2.1 1], mem_closedBall_zero_iff.mpr (by
        have hsq : ‖(WithLp.toLp 2 ![η₂ * p.2.1 0, Real.sin 0 + η₂ * p.2.1 1] : Euc2)‖ ^ 2 = η₂ ^ 2 * ‖(p.2 : Euc2)‖ ^ 2 := by
          rw [euc2_norm_sq_expand, euc2_norm_sq_expand]; simp [Real.sin_zero]; ring
        have hη2_le : η₂ ≤ 1 / 32 := min_le_left _ _
        have hη2_nn : 0 ≤ η₂ := (lt_min (by norm_num) (by positivity)).le
        have hp2 : ‖(p.2 : Euc2)‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc2)]
        nlinarith [hsq, hp2, hη2_le, hη2_nn, norm_nonneg (WithLp.toLp 2 ![η₂ * p.2.1 0, Real.sin 0 + η₂ * p.2.1 1] : Euc2)])⟩)
    change C.disc.framing q_sub ∈ A_cl at hA
    rw [← C.disc.extMap_eq q_sub] at hA
    exact hr0_sub (Metric.mem_thickening_iff.mpr ⟨_, ⟨q0, rfl, rfl⟩, hdist⟩) hA
  obtain ⟨η₂, hη2_pos, _, hη2_disj⟩ := hC_sub_clear
  let η : ℝ := min η₁ η₂
  have hη0 : 0 < η := lt_min hη1_pos hη2_pos
  have hη32 : η ≤ 1 / 32 := (min_le_left _ _).trans hη1_32
  have hη1 : η ≤ 1 := by linarith
  let δ_p : ℝ := min (1 / 16) (ρ / 4)
  have hδp0 : 0 < δ_p := lt_min (by norm_num) (by positivity)
  have hδp4 : δ_p ≤ 1 / 4 := (min_le_left _ _).trans (by norm_num)
  -- Step 2: Set up `F_col := S_B.torusMap l ∘ pinchThinCollar4D ρ η δ_p side` on `{1/2 ≤ ‖u‖ ≤ 1, ‖w‖ ≤ 1}`!
  let F_col : Euc4 → M := S_B.torusMap l ∘ pinchThinCollar4D ρ η δ_p side
  let U_pre : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩ pinchPre4D η δ_p ⁻¹' thinCollarDom ρ
  have hUpre_open : IsOpen U_pre :=
    (contDiffOn_pinchPre4D η δ_p).continuousOn.isOpen_inter_preimage (isOpen_ne.preimage euc4FstCLM.continuous) (isOpen_thinCollarDom ρ)
  let U_col : Set Euc4 := U_pre ∩ pinchThinCollar4D ρ η δ_p side ⁻¹' S_B.torusOpenDom l
  have hPtc_cd : ContDiffOn ℝ ∞ (pinchThinCollar4D ρ η δ_p side) U_pre :=
    (thinCollarModel4D_contDiffOn ρ side).comp ((contDiffOn_pinchPre4D η δ_p).mono inter_subset_left) fun _ hz => hz.2
  have hUcol_open : IsOpen U_col :=
    hPtc_cd.continuousOn.isOpen_inter_preimage hUpre_open (S_B.isOpen_torusOpenDom l)
  have hFcol_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_col U_col :=
    (S_B.contMDiffOn_torusMap l).comp (hPtc_cd.mono inter_subset_left).contMDiffOn fun _ hz => hz.2
  have hFcol_bij : ∀ z ∈ U_col, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_col z) ∘ F_col) z) := fun z hz => by
    have hT_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_col z) ∘ S_B.torusMap l) (pinchThinCollar4D ρ η δ_p side z) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := F_col z)).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (pinchThinCollar4D ρ η δ_p side z)
        ((S_B.contMDiffOn_torusMap l).contMDiffAt ((S_B.isOpen_torusOpenDom l).mem_nhds hz.2))
    have hT_diff : DifferentiableAt ℝ (chartAt Euc4 (F_col z) ∘ S_B.torusMap l) (thinCollarModel4D ρ side (pinchPre4D η δ_p z)) :=
      (contMDiffAt_iff_contDiffAt.mp hT_cd).differentiableAt (by simp)
    have hM_diff := ((thinCollarModel4D_contDiffOn ρ side).contDiffAt ((isOpen_thinCollarDom ρ).mem_nhds hz.1.2)).differentiableAt (by simp)
    have hP_diff := ((contDiffOn_pinchPre4D η δ_p).contDiffAt ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds hz.1.1)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_col z) ∘ S_B.torusMap l) ∘ (thinCollarModel4D ρ side ∘ pinchPre4D η δ_p)) z)
    rw [fderiv_comp z hT_diff (hM_diff.comp z hP_diff), fderiv_comp z hM_diff hP_diff]
    exact (S_B.bij_fderiv_torusMap l _ hz.2).comp ((thinCollarModel4D_bijective_fderiv hρ_lt1 side hz.1.2).comp
      (pinchPre4D_bijective_fderiv hη0 hη1 hz.1.1))
  let c : Fin 1 → Euc2 := fun _ => 0
  let r : Fin 1 → ℝ := fun _ => 1 / 2
  let P_base : Set StandardHandle := {p : StandardHandle | ∀ k : Fin 1, r k ≤ ‖(p.1 : Euc2) - c k‖}
  have hP_pre_bd : ∀ p ∈ P_base,
      1 ≤ ‖(euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 p))).1‖ ∧
      ‖(euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 p))).1‖ ≤ 5 / 4 ∧
      ‖(euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 p))).2‖ ≤ 1 := fun p hp => by
    have hlo : 1 / 2 ≤ ‖(p.1 : Euc2)‖ := by simpa [P_base, c, r] using hp 0
    have hnz : (euc4ToEuc2Prod (handleToEuc4 p)).1 ≠ 0 := by
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; intro h0; rw [h0, norm_zero] at hlo; linarith
    rw [pinchPre4D_norm_fst hnz]
    refine ⟨by simp [handleToEuc4]; linarith, by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.1.2], ?_⟩
    unfold pinchPre4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs]
    have hbd := step1_collarFixedThinScalar_bounds (δ := δ_p) hη1 (euc4ToEuc2Prod (handleToEuc4 p)).1
    rw [abs_of_pos (by linarith [hbd.1, hη0])]
    have hp2 : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    nlinarith [hbd.2, hp2, norm_nonneg (euc4ToEuc2Prod (handleToEuc4 p)).2]
  have hFcol_dom : handleToEuc4 '' P_base ⊆ U_col := by
    rintro _ ⟨p, hp, rfl⟩
    have hlo : 1 / 2 ≤ ‖(p.1 : Euc2)‖ := by simpa [P_base, c, r] using hp 0
    have hb := hP_pre_bd p hp
    refine ⟨⟨by change (euc4ToEuc2Prod (handleToEuc4 p)).1 ≠ 0; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; intro h0; rw [h0, norm_zero] at hlo; linarith,
      thinCollarDom_of_band hρ0 hρ_lt1 hb.1 hb.2.1 hb.2.2⟩,
      S_B.torus_subset_dom l (thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb.1 hb.2.1 hb.2.2)⟩
  have hFcol_inj : Set.InjOn F_col (handleToEuc4 '' P_base) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    have hb₁ := hP_pre_bd p₁ hp₁; have hb₂ := hP_pre_bd p₂ hp₂
    have h1 := S_B.injOn_torus l (thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb₁.1 hb₁.2.1 hb₁.2.2)
      (thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb₂.1 hb₂.2.1 hb₂.2.2) hEq
    have h2 := thinCollarModel4D_injOn hρ_lt1 side (thinCollarDom_of_band hρ0 hρ_lt1 hb₁.1 hb₁.2.1 hb₁.2.2)
      (thinCollarDom_of_band hρ0 hρ_lt1 hb₂.1 hb₂.2.1 hb₂.2.2) h1
    have hnz₁ : (euc4ToEuc2Prod (handleToEuc4 p₁)).1 ≠ 0 := (hFcol_dom ⟨p₁, hp₁, rfl⟩).1.1
    have hnz₂ : (euc4ToEuc2Prod (handleToEuc4 p₂)).1 ≠ 0 := (hFcol_dom ⟨p₂, hp₂, rfl⟩).1.1
    have h3 := congrArg (pinchPreInv4D η δ_p) h2
    rwa [pinchPre4D_leftInv hη0 hη1 hnz₁, pinchPre4D_leftInv hη0 hη1 hnz₂] at h3
  have hFcol_disj_A : Disjoint (F_col '' (handleToEuc4 '' P_base)) A_cl := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hA
    have hlo : 1 / 2 ≤ ‖(p.1 : Euc2)‖ := by simpa [P_base, c, r] using hp 0
    have hb := hP_pre_bd p hp
    by_cases hhi : 1 - 2 * δ_p ≤ ‖(p.1 : Euc2)‖
    · have hmem_tor := thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb.1 hb.2.1 hb.2.2
      have hinv := thinCollarModel4D_invCoords hρ_lt1 side (thinCollarDom_of_band hρ0 hρ_lt1 hb.1 hb.2.1 hb.2.2)
      have hnv : ‖torusThickInvV (pinchThinCollar4D ρ η δ_p side (handleToEuc4 p))‖ ≤ 2 * ρ := by
        unfold pinchThinCollar4D; rw [hinv.2.2.2.2.2, norm_smul, Real.norm_eq_abs, abs_of_pos hinv.1]
        have hrot1 : ‖rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 p))).2 1)
            (if side then torusAntiE0 else torusBaseE0)‖ = 1 := by
          cases side <;> simp [norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0]
        rw [hrot1, mul_one, pinchPre4D_norm_fst (hFcol_dom ⟨p, hp, rfl⟩).1.1]
        have hδp_ρ : δ_p ≤ ρ / 4 := min_le_right _ _
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; nlinarith
      exact Set.disjoint_left.mp hA_disj_2ρ ⟨_, ⟨hmem_tor, hnv⟩, rfl⟩ hA
    · push Not at hhi
      have hsc : step1_collarFixedThinScalar δ_p η (p.1 : Euc2) = η :=
        step1_collarFixedThinScalar_eq_rho hδp0 hδp4 hhi.le
      have hwη : ‖(euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 p))).2‖ ≤ η₁ := by
        unfold pinchPre4D; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hsc]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
        have hηle : η ≤ η₁ := min_le_left _ _
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]
      exact Set.disjoint_left.mp hη1_disj ⟨_, ⟨pinchPre4D η δ_p (handleToEuc4 p), ⟨hb.1, hb.2.1, hwη⟩, rfl⟩, rfl⟩ hA
  have hFcol_K : Disjoint (F_col '' (handleToEuc4 '' P_base)) K := by
    refine S_B.toThickened.disjoint_K.mono_left ?_
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hb := hP_pre_bd p hp
    rw [S_B.thickening_eq]
    exact Or.inr (mem_iUnion.mpr ⟨l, _, thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb.1 hb.2.1 hb.2.2, rfl⟩)
  have hFcol_b : ∀ p : attachingRegion, F_col (handleToEuc4 p.1) = b_thin.map p := fun p => by
    change S_B.torusMap l (pinchThinCollar4D ρ η δ_p side (handleToEuc4 p.1)) = _
    rw [pinchThinCollar4D_at_one hδp0 hδp4 side p]
    cases side <;> rfl
  let C_sub := C.subCap (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hη0 hη32
  have hCsub_disj_A : Disjoint (Set.range C_sub.disc.framing) A_cl := by
    refine hη2_disj.mono_left ?_
    rintro _ ⟨p, rfl⟩
    have hηle : η ≤ η₂ := min_le_right _ _
    let q : StandardHandle := (p.1, ⟨(η / η₂) • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hη0 hη2_pos)]
      have hdiv : η / η₂ ≤ 1 := (div_le_one hη2_pos).mpr hηle
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc2)])⟩)
    refine ⟨q, ?_⟩
    change C.disc.framing _ = C.disc.framing _
    congr 1; refine Prod.ext rfl (Subtype.ext ?_)
    ext i; fin_cases i <;> simp [q, Real.sin_zero] <;> field_simp [hη2_pos.ne']
  have hCsub_match : ∀ (k : Fin 1) (p : attachingRegion),
      ((if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l).subDisc
        (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hη0 hη32).map p =
      F_col (affDisc4D (c k) (r k) (handleToEuc4 p.1)) := fun _ p => by
    change (if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l).map _ =
      S_B.torusMap l (pinchThinCollar4D ρ η δ_p side (affDisc4D 0 (1 / 2) (handleToEuc4 p.1)))
    rw [pinchThinCollar4D_at_half hδp0 hδp4 hη0 hη32 side p]
    cases side <;> simp [S_B.basisA_eq, S_B.basisB_eq]
  -- Step 3: Glue `C_sub` onto `F_col` across `‖u‖ = 1/2` inside `V_seam := V_clear \ (A_cl ∪ S_thin.toThickened.thickening)`.
  let V_seam : Set M := V_clear \ (A_cl ∪ S_thin.toThickened.thickening)
  have hVseam_open : IsOpen V_seam :=
    hVclear_open.sdiff (hA_closed.union S_thin.toThickened.isCompact_thickening.isClosed)
  have hOrig_disj_thin : Disjoint
      (Set.range (if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l).map)
      S_thin.toThickened.thickening := by
    cases side
    · exact S_B.thinNormal_origBasisA_disjoint ρ hρ0 hρ_lt1 _ _ _ _ _ _ l
    · exact S_B.thinNormal_origBasisB_disjoint ρ hρ0 hρ_lt1 _ _ _ _ _ _ l
  have hbsub_sub_orig : Set.range ((if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l).subDisc
      (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hη0 hη32).map ⊆
      Set.range (if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l).map := by
    rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩
  have hVseam_seam : ∀ k : Fin 1,
      Set.range ((if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l).subDisc
        (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hη0 hη32).map ⊆ V_seam := fun _ y hy => by
    rcases hy with ⟨p, rfl⟩
    let q : StandardHandle := (⟨(1 / 2 : ℝ) • p.1.1.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]; norm_num)⟩, p.1.2)
    have hq_mem : q ∈ P_base := fun _ => by
      change (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℝ) • (p.1.1 : Euc2) - 0‖
      rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]; norm_num
    have hq_eq : affDisc4D (c 0) (r 0) (handleToEuc4 p.1) = handleToEuc4 q := by
      simp [affDisc4D, handleToEuc4, c, r, q]
    have hEq := hCsub_match 0 p
    rw [hq_eq] at hEq
    have hmem_Fcol : F_col (handleToEuc4 q) ∈ F_col '' (handleToEuc4 '' P_base) := ⟨_, ⟨q, hq_mem, rfl⟩, rfl⟩
    have hb := hP_pre_bd q hq_mem
    refine ⟨hVclear_tor ⟨_, thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb.1 hb.2.1 hb.2.2, hEq.symm⟩, ?_⟩
    rintro (hA | hTh)
    · exact Set.disjoint_left.mp hFcol_disj_A (hEq ▸ hmem_Fcol) hA
    · exact Set.disjoint_left.mp hOrig_disj_thin (hbsub_sub_orig ⟨p, rfl⟩) hTh
  have hVseam_b : Disjoint V_seam (Set.range b_thin.map) := by
    rw [Set.disjoint_left]; intro y hyV hyb
    apply hyV.2; right
    cases side
    · exact S_thin.toThickened.basisA_subset l hyb
    · exact S_thin.toThickened.basisB_subset l hyb
  have hFcol_sub_SB : F_col '' (handleToEuc4 '' P_base) ⊆ S_B.toThickened.thickening := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hb := hP_pre_bd p hp
    rw [S_B.thickening_eq]
    exact Or.inr (mem_iUnion.mpr ⟨l, _, thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb.1 hb.2.1 hb.2.2, rfl⟩)
  have hCsub_open_sub : C_sub.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(p.1, ⟨WithLp.toLp 2 ![η * p.2.1 0, Real.sin 0 + η * p.2.1 1], mem_closedBall_zero_iff.mpr (by
      have hsq : ‖(WithLp.toLp 2 ![η * p.2.1 0, Real.sin 0 + η * p.2.1 1] : Euc2)‖ ^ 2 = η ^ 2 * ‖(p.2 : Euc2)‖ ^ 2 := by
        rw [euc2_norm_sq_expand, euc2_norm_sq_expand]; simp [Real.sin_zero]; ring
      have hp2 : ‖(p.2 : Euc2)‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc2)]
      nlinarith [hsq, hp2, hη0, hη32, norm_nonneg (WithLp.toLp 2 ![η * p.2.1 0, Real.sin 0 + η * p.2.1 1] : Euc2)])⟩), hp, rfl⟩
  have hCsub_disj_base : ∀ k : Fin 1,
      Disjoint (C_sub.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (F_col '' (handleToEuc4 '' P_base)) := fun _ =>
    hC_disj_SB.mono hCsub_open_sub hFcol_sub_SB
  obtain ⟨C_ext, _, _, _, _, hCext_rng⟩ :=
    glueCapsIntoPuncturedBase4D (b := b_thin) (m := 1) c r (fun _ => by norm_num) (fun _ => by simp [c, r]; norm_num)
      (fun k₁ k₂ hne => absurd (Subsingleton.elim k₁ k₂) hne)
      F_col U_col hUcol_open hFcol_cd hFcol_bij hFcol_dom hFcol_inj hFcol_K hFcol_b
      (fun _ => (if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l).subDisc
        (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hη0 hη32)
      hCsub_match (fun _ => C_sub) hCsub_disj_base V_seam hVseam_open hVseam_seam
      (hVclear_K.mono_left sdiff_subset) hVseam_b
  have hCsub_rng_sub : Set.range C_sub.disc.framing ⊆ Set.range C.disc.framing := by
    rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩
  have hFcol_sub_col : F_col '' (handleToEuc4 '' P_base) ⊆
      S_B.torusMap l '' (thinCollarModel4D ρ side ''
        {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hb := hP_pre_bd p hp
    exact ⟨_, ⟨pinchPre4D η δ_p (handleToEuc4 p), ⟨hb.1, hb.2.1, hb.2.2⟩, rfl⟩, rfl⟩
  refine ⟨C_ext, ?_, ?_, ?_⟩
  · refine hCext_rng.trans (union_subset (union_subset ?_ ?_) (sdiff_subset.trans subset_union_right))
    · exact hFcol_sub_col.trans (subset_union_right.trans subset_union_left)
    · exact (iUnion_subset fun _ => hCsub_rng_sub).trans (subset_union_left.trans subset_union_left)
  · rw [Set.disjoint_left]; rintro y ⟨p, hp, rfl⟩ hyTh
    rcases hCext_rng ⟨p, rfl⟩ with (hF | hCs) | hVs
    · rcases hF with ⟨_, ⟨q, hq, rfl⟩, hEq⟩
      by_cases hq1 : ‖(q.1 : Euc2)‖ = 1
      · let qa : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩
        exact Set.disjoint_left.mp C_ext.open_disj_bdy ⟨p, hp, rfl⟩ ⟨qa, (hFcol_b qa).symm.trans hEq⟩
      · have hqlt : ‖(q.1 : Euc2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp q.1.2) hq1
        have hb := hP_pre_bd q hq
        have hnz : (euc4ToEuc2Prod (handleToEuc4 q)).1 ≠ 0 := (hFcol_dom ⟨q, hq, rfl⟩).1.1
        have hpre_lt : ‖(euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 q))).1‖ < 5 / 4 := by
          rw [pinchPre4D_norm_fst hnz]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
        have hgt := thinCollarModel4D_normV_gt_of_lt hρ0 hρ_lt1 side hb.1 hpre_lt hb.2.2
        have hmem_tor := thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb.1 hb.2.1 hb.2.2
        rcases hmem_tor with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpunc, -⟩, htw⟩
        dsimp only at htw
        have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
          (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
        have hvgt : ρ < ‖(v : Euc2)‖ := by rw [← hinv.2.2, htw]; exact hgt
        have hnot := S_B.thinNormal_exposedShell_notMem ρ hρ0 (by linarith)
          (step1_collarFixedThinScalar δ_col ρ) (contDiff_step1_collarFixedThinScalar δ_col ρ)
          (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).1)
          (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).2)
          (step1_collarFixedThinScalar_bdy hδ0 (by linarith))
          (step1_collarFixedThinScalar_seam S_B.genus_pos hδ0 hδ8)
          l hpunc hvgt (mem_closedBall_zero_iff.mp v.2)
        rw [htw] at hnot
        exact hnot (by change F_col (handleToEuc4 q) ∈ S_thin.toThickened.thickening; rwa [hEq])
    · rcases mem_iUnion.mp hCs with ⟨_, q, hEq⟩
      by_cases hqlt : ‖(q.1 : Euc2)‖ < 1
      · exact Set.disjoint_left.mp hC_disj_SB (hCsub_open_sub ⟨q, mem_ball_zero_iff.mpr hqlt, hEq⟩)
          (S_B.thinNormal_thickening_subset ρ hρ0 (by linarith) _ _ _ _ _ _ hyTh)
      · have hq1 : ‖(q.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp hqlt)
        let qa : attachingRegion := ⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩
        exact Set.disjoint_left.mp hOrig_disj_thin
          (hbsub_sub_orig ⟨qa, (C_sub.disc.agrees_boundary qa).symm.trans hEq⟩) hyTh
    · exact hVs.2 (Or.inr hyTh)
  · refine Disjoint.mono_left hCext_rng (Disjoint.union_left (Disjoint.union_left hFcol_disj_A ?_) ?_)
    · exact disjoint_iUnion_left.mpr fun _ => hCsub_disj_A
    · rw [Set.disjoint_left]; intro _ hx hA; exact hx.2 (Or.inl hA)

end PinchedExtensions

end Poincare4DModern.Core
