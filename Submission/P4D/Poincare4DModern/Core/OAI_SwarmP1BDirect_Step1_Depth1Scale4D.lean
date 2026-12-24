import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Depth1Prep4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 5f): Local Base-Hit Preparation & 3-Zone CoreSurface-Clear Scaling
(`OAI_SwarmP1BDirect_Step1_Depth1Scale4D`)
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 5 — Local Base-Hit Preparation & 3-Zone CoreSurface-Clear Scaling -/

/-- Any `SmoothCap4D b` has `disc.extMap` locally injective on a small product neighborhood of any
interior point `(x₀, 0)` (`‖x₀‖ < 1`). -/
lemma step1_cap_local_injOn_ball
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (x₀ : ClosedD2) :
    ∃ δ : ℝ, 0 < δ ∧
      Set.InjOn C.disc.extMap
        {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - (x₀ : Euc2)‖ ≤ δ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ δ} := by
  let p₀ : StandardHandle := (x₀, ⟨0, mem_closedBall_self zero_le_one⟩)
  let z₀ : Euc4 := handleToEuc4 p₀
  let e := chartAt Euc4 (C.disc.extMap z₀)
  have he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have hz₀_src : C.disc.extMap z₀ ∈ e.source := mem_chart_source Euc4 _
  have hcomp_cd : ContDiffAt ℝ ∞ (e ∘ C.disc.extMap) z₀ :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt (e.open_source.mem_nhds hz₀_src)).comp
        z₀ C.disc.contMDiff_extMap.contMDiffAt
  have hbij : Function.Bijective (fderiv ℝ (e ∘ C.disc.extMap) z₀) := C.bij_fderiv p₀
  let L_eq : Euc4 ≃L[ℝ] Euc4 :=
    continuousLinearEquivOfDetNeZero (fderiv ℝ (e ∘ C.disc.extMap) z₀) ((det_ne_zero_iff_bijective _).mpr hbij)
  have hfd : HasFDerivAt (e ∘ C.disc.extMap) (L_eq : Euc4 →L[ℝ] Euc4) z₀ :=
    (hcomp_cd.differentiableAt (by simp)).hasFDerivAt
  let Φ : OpenPartialHomeomorph Euc4 Euc4 := hcomp_cd.toOpenPartialHomeomorph (e ∘ C.disc.extMap) hfd (by simp)
  have hz₀_Φ : z₀ ∈ Φ.source := hcomp_cd.mem_toOpenPartialHomeomorph_source hfd (by simp)
  let Ω : Set Euc4 := Φ.source ∩ C.disc.extMap ⁻¹' e.source
  have hΩ_open : IsOpen Ω := Φ.open_source.inter (e.open_source.preimage C.disc.contMDiff_extMap.continuous)
  obtain ⟨r, hr0, hr_sub⟩ := Metric.isOpen_iff.mp hΩ_open z₀ ⟨hz₀_Φ, hz₀_src⟩
  refine ⟨r / 3, by positivity, fun z₁ hz₁ z₂ hz₂ hEq => ?_⟩
  have hmem (z : Euc4) (hz : ‖(euc4ToEuc2Prod z).1 - (x₀ : Euc2)‖ ≤ r / 3 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r / 3) :
      z ∈ Ω := by
    apply hr_sub; rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖z - z₀‖ ^ 2 = ‖(euc4ToEuc2Prod z).1 - (x₀ : Euc2)‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, euc2_norm_sq_expand, euc2_norm_sq_expand, Fin.sum_univ_four]
      simp only [z₀, p₀, handleToEuc4, euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4_apply_0, mkEuc4_apply_1,
        mkEuc4_apply_2, mkEuc4_apply_3, mkEuc2_apply_0, mkEuc2_apply_1, PiLp.sub_apply, PiLp.zero_apply,
        Real.norm_eq_abs, sq_abs]
      ring
    nlinarith [norm_nonneg (z - z₀), norm_nonneg ((euc4ToEuc2Prod z).1 - (x₀ : Euc2)),
      norm_nonneg (euc4ToEuc2Prod z).2]
  have h1 := hmem z₁ hz₁
  have h2 := hmem z₂ hz₂
  exact Φ.injOn h1.1 h2.1 (by
    change e (C.disc.extMap z₁) = e (C.disc.extMap z₂)
    exact congrArg e hEq)

/-- Prepares a `SmoothCap4D b` whose core hits closed `Z_core` (disjoint from `b`) only at a finite
injective tuple `x_s : Fin m → ClosedD2`, thinning its interior via `step1_cap_thinInterior` and
choosing `r_0 k > 0` so each `closedBall (x_s k) (6 * r_0 k) × ClosedD2` is embedded and inside
`O_hit k`, while the complement of `⋃ k, ball (x_s k) (r_0 k)` avoids `Z_core` completely! -/
theorem step1_cap_prepare_base_hits
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (Z_core : Set M) (hZ_cl : IsClosed Z_core) (hZ_disj_bdy : Disjoint (Set.range b.map) Z_core)
    {m : ℕ} (x_s : Fin m → ClosedD2) (hxs_inj : Function.Injective x_s)
    (hCore_hits : ∀ u : ClosedD2, C.disc.core u ∈ Z_core → ∃ k : Fin m, u = x_s k)
    (O_hit : Fin m → Set M) (hOhit_open : ∀ k, IsOpen (O_hit k))
    (hOhit_mem : ∀ k, C.disc.core (x_s k) ∈ O_hit k)
    (hxs_open : ∀ k, ‖(x_s k : Euc2)‖ < 1) :
    ∃ (r_0 : Fin m → ℝ) (C_th : SmoothCap4D b),
      (∀ k, 0 < r_0 k) ∧
      (∀ k, ‖(x_s k : Euc2)‖ + 6 * r_0 k < 1) ∧
      (Pairwise fun k₁ k₂ => 6 * r_0 k₁ + 6 * r_0 k₂ < ‖(x_s k₁ : Euc2) - (x_s k₂ : Euc2)‖) ∧
      (∀ u : ClosedD2, C_th.disc.core u = C.disc.core u) ∧
      Set.range C_th.disc.framing ⊆ Set.range C.disc.framing ∧
      C_th.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (Set.InjOn C.disc.framing Set.univ → Set.InjOn C_th.disc.framing Set.univ) ∧
      (∀ k, Set.InjOn C_th.disc.extMap
        {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - (x_s k : Euc2)‖ ≤ 6 * r_0 k ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ∧
      (∀ k, C_th.disc.extMap ''
        {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - (x_s k : Euc2)‖ ≤ 6 * r_0 k ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆
        O_hit k) ∧
      Disjoint (C_th.disc.framing '' {p : StandardHandle | ∀ k : Fin m, r_0 k ≤ ‖(p.1 : Euc2) - (x_s k : Euc2)‖})
        Z_core := by
  classical
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  -- Step 1: Collar clearance near `‖u‖ = 1` so `C.disc.framing` avoids `Z_core` on `{1 - δ_col ≤ ‖u‖ ≤ 1}`.
  let K_bdy : Set StandardHandle := {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1}
  have hKbdy_cpt : IsCompact K_bdy :=
    (isClosed_eq (continuous_subtype_val.comp continuous_fst).norm continuous_const).isCompact
  have hKbdy_sub : handleToEuc4 '' K_bdy ⊆ C.disc.extMap ⁻¹' Z_coreᶜ := by
    rintro _ ⟨p, hp1, rfl⟩
    change C.disc.extMap (handleToEuc4 p) ∉ Z_core
    let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
    rw [C.disc.extMap_eq, C.disc.agrees_boundary q]
    exact Set.disjoint_left.mp hZ_disj_bdy ⟨q, rfl⟩
  obtain ⟨r_bdy, hrbdy0, hrbdy_sub⟩ := (hKbdy_cpt.image isEmbedding_handleToEuc4.continuous).exists_thickening_subset_open
    (hZ_cl.isOpen_compl.preimage C.disc.contMDiff_extMap.continuous) hKbdy_sub
  -- Pick `δ_col ∈ (0, 1/4)` smaller than `r_bdy / 4` and `(1 - ‖x_s k‖) / 2` for all `k`.
  have hδ_ex : ∃ δ_col : ℝ, 0 < δ_col ∧ δ_col < 1 / 4 ∧ δ_col < r_bdy / 2 ∧
      ∀ k : Fin m, ‖(x_s k : Euc2)‖ + δ_col < 1 := by
    by_cases hm : m = 0
    · refine ⟨min (1 / 8) (r_bdy / 4), lt_min (by norm_num) (by positivity),
        (min_le_left _ _).trans_lt (by norm_num), (min_le_right _ _).trans_lt (by linarith),
        fun k => absurd k.isLt (by omega)⟩
    · have hNe : (Finset.univ : Finset (Fin m)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
      let gap : ℝ := (Finset.univ : Finset (Fin m)).inf' hNe fun k => (1 - ‖(x_s k : Euc2)‖) / 2
      have hgap0 : 0 < gap := (Finset.lt_inf'_iff hNe).mpr fun k _ => half_pos (by linarith [hxs_open k])
      refine ⟨min (min (1 / 8) (r_bdy / 4)) gap, lt_min (lt_min (by norm_num) (by positivity)) hgap0,
        ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by norm_num),
        ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith), fun k => ?_⟩
      have hle : min (min (1 / 8) (r_bdy / 4)) gap ≤ (1 - ‖(x_s k : Euc2)‖) / 2 :=
        (min_le_right _ _).trans (Finset.inf'_le (f := fun k => (1 - ‖(x_s k : Euc2)‖) / 2) (Finset.mem_univ k))
      linarith [hxs_open k]
  obtain ⟨δ_col, hδ0, hδ4, hδ_rbdy, hxs_col⟩ := hδ_ex
  have hCol_clear : ∀ p : StandardHandle, 1 - δ_col ≤ ‖(p.1 : Euc2)‖ → C.disc.framing p ∉ Z_core := fun p hp => by
    have hp_pos : 0 < ‖(p.1 : Euc2)‖ := by linarith
    let u1 : Euc2 := ‖(p.1 : Euc2)‖⁻¹ • (p.1 : Euc2)
    have hu1 : ‖u1‖ = 1 := by
      dsimp [u1]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp_pos, inv_mul_cancel₀ hp_pos.ne']
    let q : StandardHandle := (⟨u1, mem_closedBall_zero_iff.mpr hu1.le⟩, p.2)
    have hdist : dist (handleToEuc4 p) (handleToEuc4 q) < r_bdy := by
      rw [dist_eq_norm]
      have hsub : handleToEuc4 p - handleToEuc4 q = euc2ProdToEuc4 ((p.1 : Euc2) - u1, 0) := by
        ext i; fin_cases i <;> simp [handleToEuc4, euc2ProdToEuc4, q]
      have hsq : ‖euc2ProdToEuc4 ((p.1 : Euc2) - u1, 0)‖ = ‖(p.1 : Euc2) - u1‖ := by
        have h1 : ‖euc2ProdToEuc4 ((p.1 : Euc2) - u1, 0)‖ ^ 2 = ‖(p.1 : Euc2) - u1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, euc2_norm_sq_expand, Fin.sum_univ_four]
          simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg (euc2ProdToEuc4 ((p.1 : Euc2) - u1, 0)), norm_nonneg ((p.1 : Euc2) - u1)]
      have hpu : (p.1 : Euc2) - u1 = (‖(p.1 : Euc2)‖ - 1) • u1 := by
        rw [sub_smul, one_smul]; dsimp [u1]; rw [smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul]
      rw [hsub, hsq, hpu, norm_smul, Real.norm_eq_abs, hu1, mul_one,
        abs_of_nonpos (by linarith [mem_closedBall_zero_iff.mp p.1.2])]
      linarith
    rw [← C.disc.extMap_eq]
    exact hrbdy_sub (Metric.mem_thickening_iff.mpr ⟨handleToEuc4 q, ⟨q, hu1, rfl⟩, hdist⟩)
  -- Step 2: For each `k`, choose local injectivity radius `δ_inj k` and `O_hit k` radius `δ_O k`.
  choose δ_inj hδinj0 hδinj using fun k => step1_cap_local_injOn_ball C (x_s k)
  have hδO_ex : ∀ k : Fin m, ∃ δ_O : ℝ, 0 < δ_O ∧
      C.disc.extMap '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - (x_s k : Euc2)‖ ≤ δ_O ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ δ_O} ⊆ O_hit k := fun k => by
    let z₀ : Euc4 := euc2ProdToEuc4 ((x_s k : Euc2), 0)
    have hmem : z₀ ∈ C.disc.extMap ⁻¹' O_hit k := by
      change C.disc.extMap (handleToEuc4 (x_s k, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ O_hit k
      rw [C.disc.extMap_eq]; exact hOhit_mem k
    obtain ⟨ε, hε0, hε_sub⟩ := Metric.isOpen_iff.mp
      ((hOhit_open k).preimage C.disc.contMDiff_extMap.continuous) z₀ hmem
    refine ⟨ε / 3, by positivity, ?_⟩
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    apply hε_sub; rw [Metric.mem_ball, dist_eq_norm]
    have hsq : ‖z - z₀‖ ^ 2 = ‖(euc4ToEuc2Prod z).1 - (x_s k : Euc2)‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, euc2_norm_sq_expand, euc2_norm_sq_expand, Fin.sum_univ_four]
      simp only [z₀, euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4_apply_0, mkEuc4_apply_1,
        mkEuc4_apply_2, mkEuc4_apply_3, mkEuc2_apply_0, mkEuc2_apply_1, PiLp.sub_apply, PiLp.zero_apply,
        Real.norm_eq_abs, sq_abs]
      ring
    nlinarith [norm_nonneg (z - z₀), norm_nonneg ((euc4ToEuc2Prod z).1 - (x_s k : Euc2)),
      norm_nonneg (euc4ToEuc2Prod z).2]
  choose δ_O hδO0 hδO using hδO_ex
  -- Step 3: Pick uniform `r_0 k > 0` satisfying `‖x_s k‖ + 6 * r_0 k < 1 - δ_col`, pairwise separation, `6 * r_0 k ≤ min (δ_inj k) (δ_O k)`.
  have hr0_ex : ∀ k : Fin m, ∃ r : ℝ, 0 < r ∧ ‖(x_s k : Euc2)‖ + 6 * r < 1 - δ_col ∧
      6 * r ≤ δ_inj k ∧ 6 * r ≤ δ_O k ∧
      ∀ k' : Fin m, k' ≠ k → 12 * r < ‖(x_s k : Euc2) - (x_s k' : Euc2)‖ := fun k => by
    let S_oth : Finset (Fin m) := Finset.univ.erase k
    have hgap_ex : ∃ g : ℝ, 0 < g ∧ ∀ k' ∈ S_oth, 12 * g < ‖(x_s k : Euc2) - (x_s k' : Euc2)‖ := by
      by_cases hne : S_oth.Nonempty
      · refine ⟨(S_oth.inf' hne fun k' => ‖(x_s k : Euc2) - (x_s k' : Euc2)‖) / 24,
          div_pos ((Finset.lt_inf'_iff hne).mpr fun k' hk' =>
            norm_pos_iff.mpr (sub_ne_zero.mpr fun hEq =>
              (Finset.mem_erase.mp hk').1.symm (hxs_inj (Subtype.ext hEq)))) (by norm_num),
          fun k' hk' => ?_⟩
        have hle := Finset.inf'_le (f := fun k' => ‖(x_s k : Euc2) - (x_s k' : Euc2)‖) hk'
        have hpos : 0 < ‖(x_s k : Euc2) - (x_s k' : Euc2)‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr fun hEq =>
            (Finset.mem_erase.mp hk').1.symm (hxs_inj (Subtype.ext hEq)))
        linarith
      · exact ⟨1, zero_lt_one, fun k' hk' => absurd ⟨k', hk'⟩ hne⟩
    obtain ⟨g, hg0, hg⟩ := hgap_ex
    let r : ℝ := min (min ((1 - δ_col - ‖(x_s k : Euc2)‖) / 12) (min (δ_inj k / 6) (δ_O k / 6))) g
    refine ⟨r, lt_min (lt_min (div_pos (by linarith [hxs_col k]) (by norm_num))
        (lt_min (div_pos (hδinj0 k) (by norm_num)) (div_pos (hδO0 k) (by norm_num)))) hg0,
      by have h1 : r ≤ (1 - δ_col - ‖(x_s k : Euc2)‖) / 12 := (min_le_left _ _).trans (min_le_left _ _)
         linarith [hxs_col k],
      by have h1 : r ≤ δ_inj k / 6 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
         linarith,
      by have h1 : r ≤ δ_O k / 6 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
         linarith,
      fun k' hne => lt_of_le_of_lt (by linarith [min_le_right (min ((1 - δ_col - ‖(x_s k : Euc2)‖) / 12)
        (min (δ_inj k / 6) (δ_O k / 6))) g]) (hg k' (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k'⟩))⟩
  choose r_0 hr0_pos hr0_col hr0_inj hr0_O hr0_sep using hr0_ex
  -- Step 4: Thin interior on `{‖u‖ ≤ 1 - δ_col}` to width `ρ ≤ min (ρ_far, δ_inj k, δ_O k)`.
  let P_far : Set StandardHandle :=
    {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 1 - δ_col ∧ ∀ k : Fin m, r_0 k ≤ ‖(p.1 : Euc2) - (x_s k : Euc2)‖}
  have hPfar_cpt : IsCompact P_far := by
    have hEq : P_far = {p : StandardHandle | ‖(p.1 : Euc2)‖ ≤ 1 - δ_col} ∩
        ⋂ k : Fin m, {p : StandardHandle | r_0 k ≤ ‖(p.1 : Euc2) - (x_s k : Euc2)‖} := by
      ext p; simp [P_far]
    rw [hEq]
    exact ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
      (isClosed_iInter fun k =>
        isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)).isCompact
  obtain ⟨ρ_far, hρfar0, hρfar1, hρfar⟩ := step1_exists_normal_thin_avoid_closed hPfar_cpt
    C.disc.framing.continuous hZ_cl fun p hp hp0 hZ => by
      have hcore : C.disc.framing p = C.disc.core p.1 := by
        change C.disc.framing p = C.disc.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
        congr 1; exact Prod.ext rfl (Subtype.ext hp0)
      rw [hcore] at hZ
      obtain ⟨k, hk⟩ := hCore_hits p.1 hZ
      have hge := hp.2 k; rw [hk, sub_self, norm_zero] at hge; linarith [hr0_pos k]
  have hρ_ex : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ_far ∧ ∀ k : Fin m, ρ ≤ δ_inj k ∧ ρ ≤ δ_O k := by
    by_cases hm : m = 0
    · exact ⟨ρ_far, hρfar0, le_rfl, fun k => absurd k.isLt (by omega)⟩
    · have hNe : (Finset.univ : Finset (Fin m)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hm⟩, Finset.mem_univ _⟩
      let dmin : ℝ := (Finset.univ : Finset (Fin m)).inf' hNe fun k => min (δ_inj k) (δ_O k)
      have hdmin0 : 0 < dmin := (Finset.lt_inf'_iff hNe).mpr fun k _ => lt_min (hδinj0 k) (hδO0 k)
      refine ⟨min ρ_far dmin, lt_min hρfar0 hdmin0, min_le_left _ _, fun k => ?_⟩
      have hle : min ρ_far dmin ≤ min (δ_inj k) (δ_O k) :=
        (min_le_right _ _).trans (Finset.inf'_le (f := fun k => min (δ_inj k) (δ_O k)) (Finset.mem_univ k))
      exact ⟨hle.trans (min_le_left _ _), hle.trans (min_le_right _ _)⟩
  obtain ⟨ρ, hρ0, hρ_far, hρ_d⟩ := hρ_ex
  have hρ1 : ρ ≤ 1 := hρ_far.trans hρfar1
  let a_sq : ℝ := (1 - δ_col) ^ 2
  let d_sq : ℝ := (1 - δ_col / 2) ^ 2 - (1 - δ_col) ^ 2
  have hd_pos : 0 < d_sq := by dsimp only [d_sq]; nlinarith
  let s_th : Euc2 → ℝ := fun u => ρ + (1 - ρ) * Real.smoothTransition ((‖u‖ ^ 2 - a_sq) / d_sq)
  have hsq_cd : ContDiff ℝ ∞ (fun u : Euc2 => ‖u‖ ^ 2) := by
    rw [show (fun u : Euc2 => ‖u‖ ^ 2) = fun u => u 0 ^ 2 + u 1 ^ 2 from funext euc2_norm_sq_expand]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  have hs_cd : ContDiff ℝ ∞ s_th :=
    contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((hsq_cd.sub contDiff_const).div_const d_sq)))
  have hs_pos : ∀ u, 0 < s_th u := fun u => by
    have h0 := Real.smoothTransition.nonneg ((‖u‖ ^ 2 - a_sq) / d_sq); dsimp only [s_th]; nlinarith
  have hs_le1 : ∀ u, s_th u ≤ 1 := fun u => by
    have h1 := Real.smoothTransition.le_one ((‖u‖ ^ 2 - a_sq) / d_sq); dsimp only [s_th]; nlinarith
  have hs_bdy : ∀ u : Euc2, ‖u‖ = 1 → s_th u = 1 := fun u hu => by
    have hge1 : 1 ≤ (‖u‖ ^ 2 - a_sq) / d_sq := by
      rw [le_div_iff₀ hd_pos, one_mul, hu]; dsimp only [a_sq, d_sq]; nlinarith
    dsimp only [s_th]; rw [Real.smoothTransition.one_of_one_le hge1]; ring
  let C_th : SmoothCap4D b := step1_cap_scaleNormal C s_th hs_cd hs_pos hs_le1 hs_bdy
  have hCth_in : ∀ (u v : Euc2), ‖u‖ ≤ 1 - δ_col →
      C_th.disc.extMap (euc2ProdToEuc4 (u, v)) = C.disc.extMap (euc2ProdToEuc4 (u, ρ • v)) := fun u v hu => by
    have hle0 : (‖u‖ ^ 2 - a_sq) / d_sq ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by dsimp only [a_sq]; nlinarith [norm_nonneg u]) hd_pos.le
    have hsu : s_th u = ρ := by dsimp only [s_th]; rw [Real.smoothTransition.zero_of_nonpos hle0, mul_zero, add_zero]
    rw [step1_cap_scaleNormal_extMap, euc4ToEuc2Prod_euc2ProdToEuc4, hsu]
  refine ⟨r_0, C_th, hr0_pos, fun k => by linarith [hr0_col k], ?_,
    step1_cap_scaleNormal_core C s_th hs_cd hs_pos hs_le1 hs_bdy,
    step1_cap_scaleNormal_range_sub C s_th hs_cd hs_pos hs_le1 hs_bdy,
    step1_cap_scaleNormal_open_sub C s_th hs_cd hs_pos hs_le1 hs_bdy,
    step1_cap_scaleNormal_injOn C s_th hs_cd hs_pos hs_le1 hs_bdy,
    ?_, ?_, ?_⟩
  · intro k₁ k₂ hne
    rcases le_total (r_0 k₁) (r_0 k₂) with hle | hle
    · have h := hr0_sep k₂ k₁ hne
      rw [norm_sub_rev] at h; linarith
    · linarith [hr0_sep k₁ k₂ hne.symm]
  · intro k z₁ hz₁ z₂ hz₂ hEq
    have hu_le (z : Euc4) (hz : ‖(euc4ToEuc2Prod z).1 - (x_s k : Euc2)‖ ≤ 6 * r_0 k) :
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ_col := by
      have htri := norm_add_le ((euc4ToEuc2Prod z).1 - (x_s k : Euc2)) (x_s k : Euc2)
      rw [sub_add_cancel] at htri; linarith [hr0_col k]
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂,
      hCth_in _ _ (hu_le z₁ hz₁.1), hCth_in _ _ (hu_le z₂ hz₂.1)] at hEq
    have hz_in (z : Euc4) (hz : ‖(euc4ToEuc2Prod z).1 - (x_s k : Euc2)‖ ≤ 6 * r_0 k ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
        euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ • (euc4ToEuc2Prod z).2) ∈
          {w : Euc4 | ‖(euc4ToEuc2Prod w).1 - (x_s k : Euc2)‖ ≤ δ_inj k ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ δ_inj k} := by
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 - _‖ ≤ _ ∧ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      refine ⟨hz.1.trans (hr0_inj k), ?_⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
      nlinarith [(hρ_d k).1, hz.2]
    have hEq' := hδinj k (hz_in z₁ hz₁) (hz_in z₂ hz₂) hEq
    have h1 : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).1) hEq'
    have h2 : ρ • (euc4ToEuc2Prod z₁).2 = ρ • (euc4ToEuc2Prod z₂).2 := by
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).2) hEq'
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext h1 (smul_right_injective Euc2 hρ0.ne' h2))
  · rintro k _ ⟨z, hz, rfl⟩
    have hu_le : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ_col := by
      have htri := norm_add_le ((euc4ToEuc2Prod z).1 - (x_s k : Euc2)) (x_s k : Euc2)
      rw [sub_add_cancel] at htri; linarith [hr0_col k, hz.1]
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z, hCth_in _ _ hu_le]
    refine hδO k ⟨euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ • (euc4ToEuc2Prod z).2), ?_, rfl⟩
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 - _‖ ≤ _ ∧ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨hz.1.trans (hr0_O k), ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]; nlinarith [(hρ_d k).2, hz.2]
  · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hZ
    by_cases hle : ‖(p.1 : Euc2)‖ ≤ 1 - δ_col
    · rw [← C_th.disc.extMap_eq, handleToEuc4, hCth_in p.1.1 p.2.1 hle] at hZ
      let q : StandardHandle :=
        (p.1, ⟨ρ • p.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
          nlinarith [hρ1, mem_closedBall_zero_iff.mp p.2.2])⟩)
      change C.disc.extMap (handleToEuc4 q) ∈ Z_core at hZ
      rw [C.disc.extMap_eq q] at hZ
      exact hρfar q ⟨hle, hp⟩ (by
        change ‖ρ • p.2.1‖ ≤ ρ_far
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
        nlinarith [hρ_far, mem_closedBall_zero_iff.mp p.2.2]) hZ
    · push Not at hle
      rw [← C_th.disc.extMap_eq, step1_cap_scaleNormal_extMap, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hZ
      let q : StandardHandle :=
        (p.1, ⟨s_th p.1.1 • p.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos p.1.1)]
          nlinarith [hs_pos p.1.1, hs_le1 p.1.1, norm_nonneg p.2.1, mem_closedBall_zero_iff.mp p.2.2])⟩)
      change C.disc.extMap (handleToEuc4 q) ∈ Z_core at hZ
      rw [C.disc.extMap_eq q] at hZ
      exact hCol_clear q hle.le hZ

/-- **3-Zone End-Meridian CoreSurface-Clear Normal Scaling**:
Thins the intermediate annulus `[(257/256) * r_k, r_mid_e]` of `D_e_th` so that the ENTIRE
punctured meridian annulus `{r_k ≤ ‖u‖ ≤ r_mid_e, ‖v‖ ≤ ρ_k} ∪ {r_mid_e ≤ ‖u‖}` avoids `Z_core`,
while agreeing identically with `D_e_th` on `‖u‖ ≤ (257/256) * r_k` (including the seam `‖u‖ = r_k`)
and at `‖u‖ = 1`! -/
theorem step1_thin_meridAnnulus_clear_core
    {K : Set M} {b_e : FramedDiskBoundary M K} (D_e_th : SmoothCap4D b_e)
    {r_k r_mid_e ρ_k : ℝ} (hrk0 : 0 < r_k) (hrke : r_k < r_mid_e / 2) (hrme1 : r_mid_e < 1)
    (hρk0 : 0 < ρ_k) (hρk1 : ρ_k ≤ 1)
    (Z_core : Set M) (hZ_cl : IsClosed Z_core)
    (hUniq_e : ∀ u : ClosedD2, D_e_th.disc.core u ∈ Z_core → u = ⟨0, mem_closedBall_self zero_le_one⟩)
    (hNear : ∀ u v : Euc2, r_k ≤ ‖u‖ → ‖u‖ ≤ (129 / 128 : ℝ) * r_k → ‖v‖ ≤ ρ_k →
      D_e_th.disc.extMap (euc2ProdToEuc4 (u, v)) ∉ Z_core)
    (hFar : ∀ p : StandardHandle, r_mid_e ≤ ‖(p.1 : Euc2)‖ → D_e_th.disc.framing p ∉ Z_core) :
    ∃ D_cl : SmoothCap4D b_e,
      Set.range D_cl.disc.framing ⊆ Set.range D_e_th.disc.framing ∧
      (Set.InjOn D_e_th.disc.framing Set.univ → Set.InjOn D_cl.disc.framing Set.univ) ∧
      (∀ u v : Euc2, ‖u‖ ≤ (257 / 256 : ℝ) * r_k →
        D_cl.disc.extMap (euc2ProdToEuc4 (u, v)) = D_e_th.disc.extMap (euc2ProdToEuc4 (u, v))) ∧
      (∀ p : StandardHandle, ∃ w : ClosedD2, ‖(w : Euc2)‖ ≤ ‖(p.2 : Euc2)‖ ∧
        D_cl.disc.framing p = D_e_th.disc.framing (p.1, w)) ∧
      Disjoint (D_cl.disc.framing '' {p : StandardHandle |
          (r_k ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ ≤ r_mid_e ∧ ‖(p.2 : Euc2)‖ ≤ ρ_k) ∨
          r_mid_e ≤ ‖(p.1 : Euc2)‖})
        Z_core := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let P_mid : Set StandardHandle :=
    {p : StandardHandle | (129 / 128 : ℝ) * r_k ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ ≤ r_mid_e}
  have hPmid_cpt : IsCompact P_mid :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
      (isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const)).isCompact
  obtain ⟨ρ_mid, hρm0, hρm1, hρm⟩ := step1_exists_normal_thin_avoid_closed hPmid_cpt
    D_e_th.disc.framing.continuous hZ_cl fun p hp hp0 hZ => by
      have hcore : D_e_th.disc.framing p = D_e_th.disc.core p.1 := by
        change D_e_th.disc.framing p = D_e_th.disc.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
        congr 1; exact Prod.ext rfl (Subtype.ext hp0)
      rw [hcore] at hZ
      have hu0 := hUniq_e p.1 hZ
      have hlo := hp.1; rw [hu0] at hlo; simp at hlo; linarith
  let t₁ : ℝ := ((257 / 256 : ℝ) * r_k) ^ 2
  let t₂ : ℝ := ((129 / 128 : ℝ) * r_k) ^ 2
  let t₃ : ℝ := r_mid_e ^ 2
  let t₄ : ℝ := ((1 + r_mid_e) / 2) ^ 2
  have ht12 : 0 < t₂ - t₁ := by dsimp only [t₁, t₂]; nlinarith
  have ht34 : 0 < t₄ - t₃ := by dsimp only [t₃, t₄]; nlinarith
  have hsq_cd : ContDiff ℝ ∞ (fun u : Euc2 => ‖u‖ ^ 2) := by
    rw [show (fun u : Euc2 => ‖u‖ ^ 2) = fun u => u 0 ^ 2 + u 1 ^ 2 from funext euc2_norm_sq_expand]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  let dip (u : Euc2) : ℝ :=
    Real.smoothTransition ((‖u‖ ^ 2 - t₁) / (t₂ - t₁)) *
      (1 - Real.smoothTransition ((‖u‖ ^ 2 - t₃) / (t₄ - t₃)))
  let s (u : Euc2) : ℝ := 1 - (1 - ρ_mid) * dip u
  have hs_cd : ContDiff ℝ ∞ s :=
    contDiff_const.sub (contDiff_const.mul
      ((Real.smoothTransition.contDiff.comp ((hsq_cd.sub contDiff_const).div_const (t₂ - t₁))).mul
        (contDiff_const.sub (Real.smoothTransition.contDiff.comp ((hsq_cd.sub contDiff_const).div_const (t₄ - t₃))))))
  have hdip_b (u : Euc2) : 0 ≤ dip u ∧ dip u ≤ 1 := by
    have ha := Real.smoothTransition.nonneg ((‖u‖ ^ 2 - t₁) / (t₂ - t₁))
    have ha1 := Real.smoothTransition.le_one ((‖u‖ ^ 2 - t₁) / (t₂ - t₁))
    have hb := Real.smoothTransition.nonneg ((‖u‖ ^ 2 - t₃) / (t₄ - t₃))
    have hb1 := Real.smoothTransition.le_one ((‖u‖ ^ 2 - t₃) / (t₄ - t₃))
    exact ⟨mul_nonneg ha (by linarith), by nlinarith⟩
  have hs_pos (u : Euc2) : 0 < s u := by dsimp only [s]; nlinarith [(hdip_b u).1, (hdip_b u).2]
  have hs_le1 (u : Euc2) : s u ≤ 1 := by dsimp only [s]; nlinarith [(hdip_b u).1, (hdip_b u).2]
  have hs_bdy (u : Euc2) (hu : ‖u‖ = 1) : s u = 1 := by
    have hge1 : 1 ≤ (‖u‖ ^ 2 - t₃) / (t₄ - t₃) := by
      rw [le_div_iff₀ ht34, one_mul, hu]; dsimp only [t₃, t₄]; nlinarith
    dsimp only [s, dip]; rw [Real.smoothTransition.one_of_one_le hge1]; ring
  let D_cl : SmoothCap4D b_e := step1_cap_scaleNormal D_e_th s hs_cd hs_pos hs_le1 hs_bdy
  refine ⟨D_cl,
    step1_cap_scaleNormal_range_sub D_e_th s hs_cd hs_pos hs_le1 hs_bdy,
    step1_cap_scaleNormal_injOn D_e_th s hs_cd hs_pos hs_le1 hs_bdy,
    ?_, ?_, ?_⟩
  · intro u v hu
    have hle0 : (‖u‖ ^ 2 - t₁) / (t₂ - t₁) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by dsimp only [t₁]; nlinarith [norm_nonneg u]) ht12.le
    have hsu : s u = 1 := by dsimp only [s, dip]; rw [Real.smoothTransition.zero_of_nonpos hle0]; ring
    rw [step1_cap_scaleNormal_extMap, euc4ToEuc2Prod_euc2ProdToEuc4, hsu, one_smul]
  · intro p
    let w : ClosedD2 := ⟨s p.1.1 • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos p.1.1)]
      nlinarith [hs_pos p.1.1, hs_le1 p.1.1, norm_nonneg p.2.1, mem_closedBall_zero_iff.mp p.2.2])⟩
    refine ⟨w, ?_, ?_⟩
    · change ‖s p.1.1 • p.2.1‖ ≤ ‖(p.2 : Euc2)‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos p.1.1)]
      nlinarith [hs_le1 p.1.1, norm_nonneg (p.2 : Euc2)]
    · rw [← D_cl.disc.extMap_eq, step1_cap_scaleNormal_extMap, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact D_e_th.disc.extMap_eq (p.1, w)
  · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hZ
    rw [← D_cl.disc.extMap_eq, step1_cap_scaleNormal_extMap, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hZ
    rcases hp with ⟨hlo, hhi, hv⟩ | hfar
    · by_cases hmid : ‖(p.1 : Euc2)‖ ≤ (129 / 128 : ℝ) * r_k
      · refine hNear p.1.1 (s p.1.1 • p.2.1) hlo hmid ?_ hZ
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos p.1.1)]
        nlinarith [hs_le1 p.1.1, norm_nonneg (p.2 : Euc2)]
      · push Not at hmid
        have h1 : 1 ≤ (‖(p.1 : Euc2)‖ ^ 2 - t₁) / (t₂ - t₁) := by
          rw [le_div_iff₀ ht12, one_mul]; dsimp only [t₁, t₂]; nlinarith
        have h2 : (‖(p.1 : Euc2)‖ ^ 2 - t₃) / (t₄ - t₃) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by dsimp only [t₃]; nlinarith [norm_nonneg (p.1 : Euc2)]) ht34.le
        have hsu : s p.1.1 = ρ_mid := by
          dsimp only [s, dip]
          rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.zero_of_nonpos h2]; ring
        rw [hsu] at hZ
        let q : StandardHandle :=
          (p.1, ⟨ρ_mid • p.2.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρm0]
            nlinarith [hρm1, mem_closedBall_zero_iff.mp p.2.2])⟩)
        change D_e_th.disc.extMap (handleToEuc4 q) ∈ Z_core at hZ
        rw [D_e_th.disc.extMap_eq q] at hZ
        exact hρm q ⟨hmid.le, hhi⟩ (by
          change ‖ρ_mid • p.2.1‖ ≤ ρ_mid
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρm0]
          nlinarith [mem_closedBall_zero_iff.mp p.2.2]) hZ
    · let q : StandardHandle :=
        (p.1, ⟨s p.1.1 • p.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos p.1.1)]
          nlinarith [hs_pos p.1.1, hs_le1 p.1.1, norm_nonneg p.2.1, mem_closedBall_zero_iff.mp p.2.2])⟩)
      change D_e_th.disc.extMap (handleToEuc4 q) ∈ Z_core at hZ
      rw [D_e_th.disc.extMap_eq q] at hZ
      exact hFar q hfar hZ

/-- **3-Zone Start-Cap CoreSurface-Clear Normal Scaling**:
Rescales a prepared cap `C` around `m` pairwise-disjoint interior hits `x_s k` so that:
- On `‖u - x_s k‖ ≤ (257/256) * r_k k`, normal scaling equals `ρ_k k` (matching `φ_tube` at `r_k k`).
- On `‖u - x_s k‖ ≤ r_0 k`, normal scaling is `≤ ρ_k k` (satisfying `BaseTube4D` start-sheet disjointness).
- Outside `⋃ k, ball (x_s k) (r_k k)`, the ENTIRE punctured cap `C_sc` avoids `Z_core`! -/
theorem step1_cap_multiScale_clear_core
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {m : ℕ} (x_s : Fin m → ClosedD2) (r_0 r_k ρ_k : Fin m → ℝ)
    (hr0_pos : ∀ k, 0 < r_0 k) (hrk0 : ∀ k, 0 < r_k k) (hrk_lt : ∀ k, r_k k < r_0 k / 4)
    (hρk0 : ∀ k, 0 < ρ_k k) (hρk1 : ∀ k, ρ_k k ≤ 1)
    (hx_in : ∀ k, ‖(x_s k : Euc2)‖ + 6 * r_0 k < 1)
    (hx_disj : Pairwise fun k₁ k₂ => 6 * r_0 k₁ + 6 * r_0 k₂ < ‖(x_s k₁ : Euc2) - (x_s k₂ : Euc2)‖)
    (Z_core : Set M) (hZ_cl : IsClosed Z_core)
    (hCore_hits : ∀ u : ClosedD2, C.disc.core u ∈ Z_core → ∃ k : Fin m, u = x_s k)
    (hFar : Disjoint (C.disc.framing '' {p : StandardHandle |
      ∀ k : Fin m, r_0 k ≤ ‖(p.1 : Euc2) - (x_s k : Euc2)‖}) Z_core)
    (hNear : ∀ k (u v : Euc2), r_k k ≤ ‖u - (x_s k : Euc2)‖ →
      ‖u - (x_s k : Euc2)‖ ≤ (129 / 128 : ℝ) * r_k k → ‖v‖ ≤ ρ_k k →
      C.disc.extMap (euc2ProdToEuc4 (u, v)) ∉ Z_core) :
    ∃ C_sc : SmoothCap4D b,
      (∀ u : ClosedD2, C_sc.disc.core u = C.disc.core u) ∧
      Set.range C_sc.disc.framing ⊆ Set.range C.disc.framing ∧
      C_sc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      (Set.InjOn C.disc.framing Set.univ → Set.InjOn C_sc.disc.framing Set.univ) ∧
      (∀ k, Set.InjOn C.disc.extMap
          {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - (x_s k : Euc2)‖ ≤ 6 * r_0 k ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} →
        Set.InjOn C_sc.disc.extMap
          {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - (x_s k : Euc2)‖ ≤ 4 * r_k k ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ∧
      (∀ k (u v : Euc2), ‖u - (x_s k : Euc2)‖ ≤ (257 / 256 : ℝ) * r_k k →
        C_sc.disc.extMap (euc2ProdToEuc4 (u, v)) = C.disc.extMap (euc2ProdToEuc4 (u, ρ_k k • v))) ∧
      (∀ (u v : Euc2), ∃ w : Euc2, ‖w‖ ≤ ‖v‖ ∧
        (∀ k : Fin m, ‖u - (x_s k : Euc2)‖ ≤ r_0 k → ‖w‖ ≤ ρ_k k * ‖v‖) ∧
        C_sc.disc.extMap (euc2ProdToEuc4 (u, v)) = C.disc.extMap (euc2ProdToEuc4 (u, w))) ∧
      (∀ (u v : Euc2), (∀ k : Fin m, 6 * r_0 k ≤ ‖u - (x_s k : Euc2)‖) →
        C_sc.disc.extMap (euc2ProdToEuc4 (u, v)) = C.disc.extMap (euc2ProdToEuc4 (u, v))) ∧
      Disjoint (C_sc.disc.framing '' {p : StandardHandle |
          ∀ k : Fin m, r_k k ≤ ‖(p.1 : Euc2) - (x_s k : Euc2)‖})
        Z_core := by
  classical
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hρs2_ex : ∀ k : Fin m, ∃ ρ_s2 : ℝ, 0 < ρ_s2 ∧ ρ_s2 ≤ ρ_k k ∧
      ∀ p : StandardHandle, (129 / 128 : ℝ) * r_k k ≤ ‖(p.1 : Euc2) - (x_s k : Euc2)‖ →
        ‖(p.1 : Euc2) - (x_s k : Euc2)‖ ≤ r_0 k → ‖(p.2 : Euc2)‖ ≤ ρ_s2 →
        C.disc.framing p ∉ Z_core := fun k => by
    let P_mid : Set StandardHandle :=
      {p : StandardHandle | (129 / 128 : ℝ) * r_k k ≤ ‖(p.1 : Euc2) - (x_s k : Euc2)‖ ∧
        ‖(p.1 : Euc2) - (x_s k : Euc2)‖ ≤ r_0 k}
    have hPmid_cpt : IsCompact P_mid :=
      ((isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm).inter
        (isClosed_le ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm continuous_const)).isCompact
    obtain ⟨ρ₁, hρ₁0, _, hρ₁⟩ := step1_exists_normal_thin_avoid_closed hPmid_cpt
      C.disc.framing.continuous hZ_cl fun p hp hp0 hZ => by
        have hcore : C.disc.framing p = C.disc.core p.1 := by
          change C.disc.framing p = C.disc.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
          congr 1; exact Prod.ext rfl (Subtype.ext hp0)
        rw [hcore] at hZ
        obtain ⟨k', hk'⟩ := hCore_hits p.1 hZ
        by_cases hkk : k' = k
        · subst hkk; have hlo := hp.1; rw [hk', sub_self, norm_zero] at hlo; linarith [hrk0 k']
        · have hsep := hx_disj hkk
          have hhi := hp.2; rw [hk'] at hhi; linarith [hr0_pos k, hr0_pos k']
    refine ⟨min ρ₁ (ρ_k k), lt_min hρ₁0 (hρk0 k), min_le_right _ _,
      fun p hlo hhi hv => hρ₁ p ⟨hlo, hhi⟩ (hv.trans (min_le_left _ _))⟩
  choose ρ_s2 hρs20 hρs2_le hρs2 using hρs2_ex
  let t₁ (k : Fin m) : ℝ := ((257 / 256 : ℝ) * r_k k) ^ 2
  let t₂ (k : Fin m) : ℝ := ((129 / 128 : ℝ) * r_k k) ^ 2
  let t₃ (k : Fin m) : ℝ := (r_0 k) ^ 2
  let t₄ (k : Fin m) : ℝ := (6 * r_0 k) ^ 2
  have ht12 (k : Fin m) : 0 < t₂ k - t₁ k := by dsimp only [t₁, t₂]; nlinarith [hrk0 k]
  have ht34 (k : Fin m) : 0 < t₄ k - t₃ k := by dsimp only [t₃, t₄]; nlinarith [hr0_pos k]
  let a_tr (k : Fin m) (u : Euc2) : ℝ :=
    Real.smoothTransition ((‖u - (x_s k : Euc2)‖ ^ 2 - t₁ k) / (t₂ k - t₁ k))
  let b_tr (k : Fin m) (u : Euc2) : ℝ :=
    1 - Real.smoothTransition ((‖u - (x_s k : Euc2)‖ ^ 2 - t₃ k) / (t₄ k - t₃ k))
  let f_k (k : Fin m) (u : Euc2) : ℝ :=
    b_tr k u * ((1 - ρ_k k) + a_tr k u * (ρ_k k - ρ_s2 k))
  let s (u : Euc2) : ℝ := 1 - ∑ k : Fin m, f_k k u
  have hsq_sub_cd (k : Fin m) : ContDiff ℝ ∞ (fun u : Euc2 => ‖u - (x_s k : Euc2)‖ ^ 2) := by
    have hsq : ContDiff ℝ ∞ (fun w : Euc2 => ‖w‖ ^ 2) := by
      rw [show (fun w : Euc2 => ‖w‖ ^ 2) = fun w => w 0 ^ 2 + w 1 ^ 2 from funext euc2_norm_sq_expand]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
    exact hsq.comp (contDiff_id.sub contDiff_const)
  have hs_cd : ContDiff ℝ ∞ s :=
    contDiff_const.sub (ContDiff.sum fun k _ =>
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        (((hsq_sub_cd k).sub contDiff_const).div_const (t₄ k - t₃ k)))).mul
      (contDiff_const.add ((Real.smoothTransition.contDiff.comp
        (((hsq_sub_cd k).sub contDiff_const).div_const (t₂ k - t₁ k))).mul contDiff_const)))
  have hf_zero (k : Fin m) (u : Euc2) (hu : 6 * r_0 k ≤ ‖u - (x_s k : Euc2)‖) : f_k k u = 0 := by
    have hge1 : 1 ≤ (‖u - (x_s k : Euc2)‖ ^ 2 - t₃ k) / (t₄ k - t₃ k) := by
      rw [le_div_iff₀ (ht34 k), one_mul]; dsimp only [t₃, t₄]; nlinarith [hr0_pos k]
    dsimp only [f_k, b_tr]; rw [Real.smoothTransition.one_of_one_le hge1]; ring
  have hfk_bds (k : Fin m) (u : Euc2) : 0 ≤ f_k k u ∧ f_k k u ≤ 1 - ρ_s2 k := by
    have ha0 := Real.smoothTransition.nonneg ((‖u - (x_s k : Euc2)‖ ^ 2 - t₁ k) / (t₂ k - t₁ k))
    have ha1 := Real.smoothTransition.le_one ((‖u - (x_s k : Euc2)‖ ^ 2 - t₁ k) / (t₂ k - t₁ k))
    have hb0 := Real.smoothTransition.nonneg ((‖u - (x_s k : Euc2)‖ ^ 2 - t₃ k) / (t₄ k - t₃ k))
    have hb1 := Real.smoothTransition.le_one ((‖u - (x_s k : Euc2)‖ ^ 2 - t₃ k) / (t₄ k - t₃ k))
    dsimp only [f_k, a_tr, b_tr]
    have hinner_nn : 0 ≤ 1 - ρ_k k + Real.smoothTransition ((‖u - (x_s k : Euc2)‖ ^ 2 - t₁ k) / (t₂ k - t₁ k)) * (ρ_k k - ρ_s2 k) := by
      nlinarith [hρk1 k, hρs2_le k]
    have hinner_le : 1 - ρ_k k + Real.smoothTransition ((‖u - (x_s k : Euc2)‖ ^ 2 - t₁ k) / (t₂ k - t₁ k)) * (ρ_k k - ρ_s2 k) ≤ 1 - ρ_s2 k := by
      nlinarith [hρk1 k, hρs2_le k]
    exact ⟨mul_nonneg (by linarith) hinner_nn, by nlinarith [hρs20 k]⟩
  have hball_disj {k₁ k₂ : Fin m} (hne : k₁ ≠ k₂) (u : Euc2)
      (h1 : ‖u - (x_s k₁ : Euc2)‖ < 6 * r_0 k₁) : 6 * r_0 k₂ ≤ ‖u - (x_s k₂ : Euc2)‖ := by
    have htri := norm_add_le ((x_s k₁ : Euc2) - u) (u - (x_s k₂ : Euc2))
    rw [show (x_s k₁ : Euc2) - u + (u - (x_s k₂ : Euc2)) = (x_s k₁ : Euc2) - (x_s k₂ : Euc2) by abel,
      norm_sub_rev (x_s k₁ : Euc2) u] at htri
    linarith [hx_disj hne]
  have hs_eq_single (k : Fin m) (u : Euc2) (hu : ‖u - (x_s k : Euc2)‖ < 6 * r_0 k) :
      s u = 1 - f_k k u := by
    dsimp only [s]; congr 1
    exact Finset.sum_eq_single k (fun j _ hjk => hf_zero j u (hball_disj hjk.symm u hu))
      (fun h => absurd (Finset.mem_univ k) h)
  have hs_pos (u : Euc2) : 0 < s u := by
    by_cases hEx : ∃ k : Fin m, ‖u - (x_s k : Euc2)‖ < 6 * r_0 k
    · obtain ⟨k, hk⟩ := hEx; rw [hs_eq_single k u hk]; linarith [(hfk_bds k u).2, hρs20 k]
    · push Not at hEx; dsimp only [s]
      rw [Finset.sum_eq_zero fun k _ => hf_zero k u (hEx k), sub_zero]; exact zero_lt_one
  have hs_le1 (u : Euc2) : s u ≤ 1 := by
    have hnn : 0 ≤ ∑ k : Fin m, f_k k u := Finset.sum_nonneg fun k _ => (hfk_bds k u).1
    dsimp only [s]; linarith
  have hs_bdy (u : Euc2) (hu : ‖u‖ = 1) : s u = 1 := by
    dsimp only [s]; rw [Finset.sum_eq_zero fun k _ => hf_zero k u (by
      have htri := norm_add_le (u - (x_s k : Euc2)) (x_s k : Euc2)
      rw [sub_add_cancel, hu] at htri; linarith [hx_in k]), sub_zero]
  let C_sc : SmoothCap4D b := step1_cap_scaleNormal C s hs_cd hs_pos hs_le1 hs_bdy
  have hs_le_ρk (k : Fin m) (u : Euc2) (hu : ‖u - (x_s k : Euc2)‖ ≤ r_0 k) : s u ≤ ρ_k k := by
    rw [hs_eq_single k u (by linarith [hr0_pos k])]
    have hle0 : (‖u - (x_s k : Euc2)‖ ^ 2 - t₃ k) / (t₄ k - t₃ k) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by dsimp only [t₃]; nlinarith [norm_nonneg (u - (x_s k : Euc2))]) (ht34 k).le
    have hb1 : b_tr k u = 1 := by dsimp only [b_tr]; rw [Real.smoothTransition.zero_of_nonpos hle0, sub_zero]
    have ha0 := Real.smoothTransition.nonneg ((‖u - (x_s k : Euc2)‖ ^ 2 - t₁ k) / (t₂ k - t₁ k))
    dsimp only [f_k]; rw [hb1, one_mul]; nlinarith [hρs2_le k]
  refine ⟨C_sc,
    step1_cap_scaleNormal_core C s hs_cd hs_pos hs_le1 hs_bdy,
    step1_cap_scaleNormal_range_sub C s hs_cd hs_pos hs_le1 hs_bdy,
    step1_cap_scaleNormal_open_sub C s hs_cd hs_pos hs_le1 hs_bdy,
    step1_cap_scaleNormal_injOn C s hs_cd hs_pos hs_le1 hs_bdy,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro k hInj z₁ hz₁ z₂ hz₂ hEq
    rw [step1_cap_scaleNormal_extMap, step1_cap_scaleNormal_extMap] at hEq
    have hzin (z : Euc4) (hz : ‖(euc4ToEuc2Prod z).1 - (x_s k : Euc2)‖ ≤ 4 * r_k k ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
        euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, s (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2) ∈
          {w : Euc4 | ‖(euc4ToEuc2Prod w).1 - (x_s k : Euc2)‖ ≤ 6 * r_0 k ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} := by
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 - _‖ ≤ _ ∧ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      refine ⟨by linarith [hrk_lt k, hr0_pos k, hz.1], ?_⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos _)]
      nlinarith [hs_pos (euc4ToEuc2Prod z).1, hs_le1 (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2, hz.2]
    have hEq' := hInj (hzin z₁ hz₁) (hzin z₂ hz₂) hEq
    have h1 : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).1) hEq'
    have h2 : s (euc4ToEuc2Prod z₁).1 • (euc4ToEuc2Prod z₁).2 = s (euc4ToEuc2Prod z₂).1 • (euc4ToEuc2Prod z₂).2 := by
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun w => (euc4ToEuc2Prod w).2) hEq'
    rw [h1] at h2
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
    exact congrArg euc2ProdToEuc4 (Prod.ext h1 (smul_right_injective Euc2 (hs_pos _).ne' h2))
  · intro k u v hu
    have hlt6 : ‖u - (x_s k : Euc2)‖ < 6 * r_0 k := by linarith [hrk_lt k, hrk0 k, hr0_pos k]
    have h1 : (‖u - (x_s k : Euc2)‖ ^ 2 - t₁ k) / (t₂ k - t₁ k) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by dsimp only [t₁]; nlinarith [norm_nonneg (u - (x_s k : Euc2))]) (ht12 k).le
    have h2 : (‖u - (x_s k : Euc2)‖ ^ 2 - t₃ k) / (t₄ k - t₃ k) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by dsimp only [t₃]; nlinarith [hrk_lt k, hrk0 k, norm_nonneg (u - (x_s k : Euc2))]) (ht34 k).le
    have hsu : s u = ρ_k k := by
      rw [hs_eq_single k u hlt6]; dsimp only [f_k, a_tr, b_tr]
      rw [Real.smoothTransition.zero_of_nonpos h1, Real.smoothTransition.zero_of_nonpos h2]; ring
    rw [step1_cap_scaleNormal_extMap, euc4ToEuc2Prod_euc2ProdToEuc4, hsu]
  · intro u v
    refine ⟨s u • v, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos u)]; nlinarith [hs_le1 u, norm_nonneg v]
    · intro k hk
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos u)]
      exact mul_le_mul_of_nonneg_right (hs_le_ρk k u hk) (norm_nonneg v)
    · rw [step1_cap_scaleNormal_extMap, euc4ToEuc2Prod_euc2ProdToEuc4]
  · intro u v hu
    have hsu : s u = 1 := by dsimp only [s]; rw [Finset.sum_eq_zero fun k _ => hf_zero k u (hu k), sub_zero]
    rw [step1_cap_scaleNormal_extMap, euc4ToEuc2Prod_euc2ProdToEuc4, hsu, one_smul]
  · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hZ
    rw [← C_sc.disc.extMap_eq, step1_cap_scaleNormal_extMap, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hZ
    by_cases hEx : ∃ k : Fin m, ‖(p.1 : Euc2) - (x_s k : Euc2)‖ < r_0 k
    · obtain ⟨k, hk⟩ := hEx
      by_cases hmid : ‖(p.1 : Euc2) - (x_s k : Euc2)‖ ≤ (129 / 128 : ℝ) * r_k k
      · refine hNear k p.1.1 (s p.1.1 • p.2.1) (hp k) hmid ?_ hZ
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos p.1.1)]
        nlinarith [hs_pos p.1.1, hs_le_ρk k p.1.1 hk.le, norm_nonneg p.2.1, mem_closedBall_zero_iff.mp p.2.2, hρk0 k]
      · push Not at hmid
        have h1 : 1 ≤ (‖(p.1 : Euc2) - (x_s k : Euc2)‖ ^ 2 - t₁ k) / (t₂ k - t₁ k) := by
          rw [le_div_iff₀ (ht12 k), one_mul]; dsimp only [t₁, t₂]; nlinarith [hrk0 k]
        have h2 : (‖(p.1 : Euc2) - (x_s k : Euc2)‖ ^ 2 - t₃ k) / (t₄ k - t₃ k) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by dsimp only [t₃]; nlinarith [norm_nonneg ((p.1 : Euc2) - (x_s k : Euc2))]) (ht34 k).le
        have hsu : s p.1.1 = ρ_s2 k := by
          rw [hs_eq_single k p.1.1 (by linarith [hr0_pos k])]; dsimp only [f_k, a_tr, b_tr]
          rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.zero_of_nonpos h2]; ring
        rw [hsu] at hZ
        let q : StandardHandle :=
          (p.1, ⟨ρ_s2 k • p.2.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρs20 k)]
            nlinarith [hρs20 k, (hρs2_le k).trans (hρk1 k), norm_nonneg p.2.1, mem_closedBall_zero_iff.mp p.2.2])⟩)
        change C.disc.extMap (handleToEuc4 q) ∈ Z_core at hZ
        rw [C.disc.extMap_eq q] at hZ
        exact hρs2 k q hmid.le hk.le (by
          change ‖ρ_s2 k • p.2.1‖ ≤ ρ_s2 k
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρs20 k)]
          nlinarith [hρs20 k, norm_nonneg p.2.1, mem_closedBall_zero_iff.mp p.2.2]) hZ
    · push Not at hEx
      let q : StandardHandle :=
        (p.1, ⟨s p.1.1 • p.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos p.1.1)]
          nlinarith [hs_pos p.1.1, hs_le1 p.1.1, norm_nonneg p.2.1, mem_closedBall_zero_iff.mp p.2.2])⟩)
      change C.disc.extMap (handleToEuc4 q) ∈ Z_core at hZ
      rw [C.disc.extMap_eq q] at hZ
      exact Set.disjoint_left.mp hFar ⟨q, hEx, rfl⟩ hZ

end Poincare4DModern.Core
