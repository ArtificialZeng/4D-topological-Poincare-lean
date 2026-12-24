import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_01A_FillTransferAndSardShift4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_01B_Sub3V2InterfaceAndReduction4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09B1_CrossGeneric4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SymContract4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` V2 — Module 01B1: Top-Cap Preparation, Pairing Transfer & Single-Cap Clean Step
(`BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_01B1_TopCapPrepAndSingleStep4D`)

Provides the modular single-cap preparation and Obstruction-11A cleanup building blocks for
Stage 0 of `P1AExtraSub3_2_Round2TubedWhitneyDiscsV2_V2` (`M_B0 := W.M_B` unchanged!):

1. **`sub32_thin_cap_avoid_closed`**: normal-thins a `SmoothCap4D b` via `thinNormalMap4D` so its
   4D framing avoids any closed set `L` disjoint from `Set.range D.disc.core ∪ Set.range b.map`,
   fixing `attachingRegion` and preserving `D.disc.core` identically.
2. **`sub32_cap_self_dp_outer_radius`**: extracts `r_self ∈ (3/4, 1)` such that all self-double
   points of `D : SmoothCap4D b` lie strictly inside `{‖u‖ < r_self}`.
3. **`sub32_topCapBdry_pairwise_disjoint`**, **`sub32_topCap_orig_disj_other_bdry`**,
   **`sub32_lf_families`**, and **`sub32_topCap_closedAvoid`**: geometric clearance, pairwise
   boundary disjointness, local finiteness, and closed obstacle packages for `extra05_topCap S2_r1`.
4. **`sub32_hasControlDiameter_thickening`** & **`sub32_c1_pair_transfer_threshold`**:
   exact zero-radius-loss `SwarmFilledPairing` transfer under any `C¹`-small `collarShear`!
5. **`sub32_single_topCap_clean_step`**: executes the 3-pass `C¹`-small `collarShear` pipeline on a
   single top cap `D` against finite previous top caps `E_prev`, finite intersecting `M_B` caps
   `E_MB`, and finite `Z_avoid`:
   - Pass (i): `swarmW09B_disc_make_self_transverse_collar`
   - Pass (ii): `swarmW09B_disc_make_transverse_to_discs_and_avoid_collar` (against `E_prev` & `Z_avoid`)
   - Pass (iii): finite loop of `sub32_single_hit_sard_shift` eliminating all `DP(D) ∩ E_MB` hits!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section CapPrepHelpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma sub32_01b1_extMap_core_eq {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (x : ClosedD2) :
    D.extMap (euc2ProdToEuc4 (x.1, 0)) = D.core x := by
  have h : euc2ProdToEuc4 (x.1, 0) = handleToEuc4 (x, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩) := rfl
  rw [h, D.extMap_eq]; rfl

/-- Normal-thin a `SmoothCap4D b` via `thinNormalMap4D ρ r₀` so its full 4D framing avoids any
closed set `L` disjoint from `Set.range D.disc.core ∪ Set.range b.map`, preserving `core`
identically and fixing `attachingRegion`! -/
theorem sub32_thin_cap_avoid_closed
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {L : Set M} (hL_cl : IsClosed L)
    (hCore_L : Disjoint (Set.range D.disc.core) L)
    (hBdy_L : Disjoint (Set.range b.map) L) :
    ∃ D' : SmoothCap4D b,
      D'.disc.core = D.disc.core ∧
      Set.range D'.disc.framing ⊆ Set.range D.disc.framing ∧
      Disjoint (Set.range D'.disc.framing) L := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  -- Step 1: Compactness of `attachingRegion` gives `r₀ ∈ (1/2, 1)` where `r₀ ≤ ‖p.1‖` avoids `L`.
  let K_att : Set StandardHandle := {p : StandardHandle | ‖(p.1 : Euc 2)‖ = 1}
  have hKatt_cpt : IsCompact K_att :=
    (isClosed_eq (continuous_subtype_val.comp continuous_fst).norm continuous_const).isCompact
  have hKatt_sub : K_att ⊆ D.disc.framing ⁻¹' Lᶜ := by
    intro p hp
    change D.disc.framing p ∉ L
    have hmem : p.1.1 ∈ Metric.sphere (0 : Euc 2) 1 := mem_sphere_zero_iff_norm.mpr hp
    rw [D.disc.agrees_boundary ⟨p, hmem⟩]
    exact Set.disjoint_left.mp hBdy_L ⟨⟨p, hmem⟩, rfl⟩
  obtain ⟨δ_bdy, hδbdy0, hδbdy⟩ :=
    hKatt_cpt.exists_thickening_subset_open (hL_cl.isOpen_compl.preimage D.disc.framing.continuous) hKatt_sub
  let r₀ : ℝ := max (1 / 2) (1 - δ_bdy / 2)
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr₀_lt1 : r₀ < 1 := max_lt (by norm_num) (by linarith)
  have hOuter_avoid : ∀ p : StandardHandle, r₀ ≤ ‖(p.1 : Euc 2)‖ → D.disc.framing p ∉ L := by
    intro p hp
    have hne : (p.1 : Euc 2) ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    let u₁ : Euc 2 := ‖(p.1 : Euc 2)‖⁻¹ • (p.1 : Euc 2)
    have hu₁_norm : ‖u₁‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
    let q : StandardHandle := (⟨u₁, mem_closedBall_zero_iff.mpr hu₁_norm.le⟩, p.2)
    have hq_att : q ∈ K_att := hu₁_norm
    have hdist : dist p q < δ_bdy := by
      have h1 : dist p.1 q.1 = |1 - ‖(p.1 : Euc 2)‖| := by
        rw [Subtype.dist_eq, dist_eq_norm]
        have hdiff : (p.1 : Euc 2) - u₁ = (1 - ‖(p.1 : Euc 2)‖⁻¹) • (p.1 : Euc 2) := by
          dsimp only [u₁]; rw [sub_smul, one_smul]
        rw [hdiff, norm_smul, Real.norm_eq_abs]
        have hn_pos : 0 < ‖(p.1 : Euc 2)‖ := norm_pos_iff.mpr hne
        have hmul : |1 - ‖(p.1 : Euc 2)‖⁻¹| * ‖(p.1 : Euc 2)‖ = |‖(p.1 : Euc 2)‖ - 1| := by
          have h1' : (1 - ‖(p.1 : Euc 2)‖⁻¹) * ‖(p.1 : Euc 2)‖ = ‖(p.1 : Euc 2)‖ - 1 := by
            rw [sub_mul, one_mul, inv_mul_cancel₀ hn_pos.ne']
          rw [← h1', abs_mul, abs_of_pos hn_pos]
        rw [hmul, abs_sub_comm]
      have h2 : dist p q = max (dist p.1 q.1) (dist p.2 q.2) := rfl
      rw [h2, dist_self, max_eq_left dist_nonneg, h1,
        abs_of_nonneg (sub_nonneg.mpr (mem_closedBall_zero_iff.mp p.1.2))]
      have hge : 1 - δ_bdy / 2 ≤ ‖(p.1 : Euc 2)‖ := (le_max_right _ _).trans hp
      linarith
    exact hδbdy (Metric.mem_thickening_iff.mpr ⟨q, hq_att, hdist⟩)
  -- Step 2: Compactness of `ClosedD2 × {0}` gives `ρ ∈ (0, 1]` where `‖v‖ ≤ ρ` avoids `L`.
  let K_core : Set StandardHandle := {p : StandardHandle | (p.2 : Euc 2) = 0}
  have hKcore_cpt : IsCompact K_core :=
    (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).isCompact
  have hKcore_sub : K_core ⊆ D.disc.framing ⁻¹' Lᶜ := by
    intro p hp
    change D.disc.framing p ∉ L
    have hp0 : p.2 = ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩ := Subtype.ext hp
    have hEq : D.disc.framing p = D.disc.core p.1 := by
      change D.disc.framing (p.1, p.2) = D.disc.framing (p.1, ⟨0, _⟩); rw [hp0]
    rw [hEq]
    exact Set.disjoint_left.mp hCore_L ⟨p.1, rfl⟩
  obtain ⟨δ_core, hδcore0, hδcore⟩ :=
    hKcore_cpt.exists_thickening_subset_open (hL_cl.isOpen_compl.preimage D.disc.framing.continuous) hKcore_sub
  let ρ : ℝ := min 1 (δ_core / 2)
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (half_pos hδcore0)
  have hρ_le1 : ρ ≤ 1 := min_le_left _ _
  have hInner_avoid : ∀ p : StandardHandle, ‖(p.2 : Euc 2)‖ ≤ ρ → D.disc.framing p ∉ L := by
    intro p hp
    let q : StandardHandle := (p.1, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩)
    have hdist : dist p q < δ_core := by
      have h2 : dist p q = max (dist p.1 q.1) (dist p.2 q.2) := rfl
      rw [h2, dist_self, max_eq_right dist_nonneg, Subtype.dist_eq, dist_zero_right]
      exact lt_of_le_of_lt (hp.trans (min_le_right _ _)) (by linarith)
    exact hδcore (Metric.mem_thickening_iff.mpr ⟨q, rfl, hdist⟩)
  -- Step 3: Build `D'` by precomposing `D.disc.extMap` with `thinNormalMap4D ρ r₀`.
  let mapH : StandardHandle → StandardHandle := fun p =>
    let s := thinNormalScale ρ r₀ ‖(p.1 : Euc 2)‖
    (p.1, ⟨s • p.2.1, mem_closedBall_zero_iff.mpr (by
      have hs := thinNormalScale_bounds (r₀ := r₀) hρ_le1 ‖(p.1 : Euc 2)‖
      rw [norm_smul, Real.norm_of_nonneg (hρ_pos.le.trans hs.1)]
      exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans
        (by simpa using mem_closedBall_zero_iff.mp p.2.2))⟩)
  have hmapH_eq : ∀ p : StandardHandle, thinNormalMap4D ρ r₀ (handleToEuc4 p) = handleToEuc4 (mapH p) := fun p => by
    unfold thinNormalMap4D handleToEuc4 mapH
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hmapH_cont : Continuous mapH := by
    have hnorm : Continuous (fun p : StandardHandle => ‖(p.1 : Euc 2)‖) :=
      (continuous_subtype_val.comp continuous_fst).norm
    have hsc : Continuous (fun p : StandardHandle => thinNormalScale ρ r₀ ‖(p.1 : Euc 2)‖) :=
      (contDiff_thinNormalScale ρ r₀).continuous.comp hnorm
    exact continuous_fst.prodMk ((hsc.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  have hmapH_inj : Function.Injective mapH := fun a b hEq => by
    have hT : thinNormalMap4D ρ r₀ (handleToEuc4 a) = thinNormalMap4D ρ r₀ (handleToEuc4 b) := by
      rw [hmapH_eq a, hmapH_eq b, hEq]
    have hH : handleToEuc4 a = handleToEuc4 b := by
      have := congrArg (thinNormalInv4D ρ r₀) hT
      rwa [thinNormalMap4D_leftInv hρ_pos hρ_le1, thinNormalMap4D_leftInv hρ_pos hρ_le1] at this
    exact isEmbedding_handleToEuc4.injective hH
  have hE_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (D.disc.extMap ∘ thinNormalMap4D ρ r₀) :=
    D.disc.contMDiff_extMap.comp (contDiff_thinNormalMap4D hr₀_pos hr₀_lt1).contMDiff
  have hfr_cont : Continuous (fun p : StandardHandle => D.disc.extMap (thinNormalMap4D ρ r₀ (handleToEuc4 p))) :=
    hE_cd.continuous.comp isEmbedding_handleToEuc4.continuous
  let disc' : CInfFramedDisc b := {
    framing := ⟨fun p => D.disc.extMap (thinNormalMap4D ρ r₀ (handleToEuc4 p)), hfr_cont⟩
    agrees_boundary := fun p => by
      change D.disc.extMap (thinNormalMap4D ρ r₀ (handleToEuc4 p.1)) = b.map p
      rw [thinNormalMap4D_eq_id_of_ge hr₀_lt1 (by
        rw [euc4ToEuc2Prod_handleToEuc4, mem_sphere_zero_iff_norm.mp p.2]; linarith),
        D.disc.extMap_eq, D.disc.agrees_boundary p]
    disjoint_K := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ hK
      change D.disc.extMap (thinNormalMap4D ρ r₀ (handleToEuc4 p)) ∈ K at hK
      rw [hmapH_eq p, D.disc.extMap_eq] at hK
      exact Set.disjoint_left.mp D.disc.disjoint_K ⟨mapH p, rfl⟩ hK
    locally_injective := fun p => by
      obtain ⟨U, hUp, hUinj⟩ := D.disc.locally_injective (mapH p)
      refine ⟨mapH ⁻¹' U, hmapH_cont.continuousAt.preimage_mem_nhds hUp, fun a ha b hb hEq => ?_⟩
      change D.disc.extMap (thinNormalMap4D ρ r₀ (handleToEuc4 a)) =
        D.disc.extMap (thinNormalMap4D ρ r₀ (handleToEuc4 b)) at hEq
      rw [hmapH_eq a, hmapH_eq b, D.disc.extMap_eq, D.disc.extMap_eq] at hEq
      exact hmapH_inj (hUinj ha hb hEq)
    extMap := D.disc.extMap ∘ thinNormalMap4D ρ r₀
    contMDiff_extMap := hE_cd
    extMap_eq := fun _ => rfl }
  have hbij' : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (disc'.extMap (handleToEuc4 p)) ∘ disc'.extMap) (handleToEuc4 p)) := fun p => by
    have hD_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ D.disc.extMap (handleToEuc4 (mapH p)) :=
      D.disc.contMDiff_extMap.contMDiffAt
    have hT_diff : DifferentiableAt ℝ (thinNormalMap4D ρ r₀) (handleToEuc4 p) :=
      (contDiff_thinNormalMap4D hr₀_pos hr₀_lt1).differentiable (by simp) (handleToEuc4 p)
    have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (D.disc.extMap (handleToEuc4 (mapH p)))) (D.disc.extMap (handleToEuc4 (mapH p))) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    have h1_diff : DifferentiableAt ℝ (chartAt Euc4 (D.disc.extMap (handleToEuc4 (mapH p))) ∘ D.disc.extMap)
        (handleToEuc4 (mapH p)) :=
      (contMDiffAt_iff_contDiffAt.mp (hch.comp _ hD_at)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (D.disc.extMap (thinNormalMap4D ρ r₀ (handleToEuc4 p))) ∘
      D.disc.extMap) ∘ thinNormalMap4D ρ r₀) (handleToEuc4 p))
    rw [fderiv_comp (handleToEuc4 p) (by rwa [hmapH_eq p]) hT_diff, hmapH_eq p]
    exact (D.bij_fderiv (mapH p)).comp (thinNormalMap4D_bijective_fderiv hρ_pos hρ_le1 hr₀_pos hr₀_lt1 _)
  let D' : SmoothCap4D b := {
    disc := disc'
    bij_fderiv := hbij'
    open_disj_bdy := by
      refine D.open_disj_bdy.mono_left ?_
      rintro _ ⟨p, hp, rfl⟩
      change D.disc.extMap (thinNormalMap4D ρ r₀ (handleToEuc4 p)) ∈ _
      rw [hmapH_eq p, D.disc.extMap_eq]
      exact ⟨mapH p, hp, rfl⟩ }
  have hcore_eq : D'.disc.core = D.disc.core := by
    ext u
    change D.disc.extMap (thinNormalMap4D ρ r₀ (handleToEuc4 (u, ⟨0, _⟩))) = D.disc.framing (u, ⟨0, _⟩)
    rw [← D.disc.extMap_eq]
    congr 1; exact thinNormalMap4D_core u.1
  have hsub_fr : Set.range D'.disc.framing ⊆ Set.range D.disc.framing := by
    rintro _ ⟨p, rfl⟩
    change D.disc.extMap (thinNormalMap4D ρ r₀ (handleToEuc4 p)) ∈ _
    rw [hmapH_eq p, D.disc.extMap_eq]; exact ⟨mapH p, rfl⟩
  have hdisj_L : Disjoint (Set.range D'.disc.framing) L := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hmem
    change D.disc.extMap (thinNormalMap4D ρ r₀ (handleToEuc4 p)) ∈ L at hmem
    rw [hmapH_eq p, D.disc.extMap_eq] at hmem
    by_cases hp : r₀ ≤ ‖(p.1 : Euc 2)‖
    · exact hOuter_avoid (mapH p) hp hmem
    · have hsc : thinNormalScale ρ r₀ ‖(p.1 : Euc 2)‖ = ρ :=
        thinNormalScale_eq_rho hr₀_lt1 (le_of_not_ge hp)
      have hv : ‖((mapH p).2 : Euc 2)‖ ≤ ρ := by
        change ‖thinNormalScale ρ r₀ ‖(p.1 : Euc 2)‖ • (p.2 : Euc 2)‖ ≤ ρ
        rw [hsc, norm_smul, Real.norm_of_nonneg hρ_pos.le]
        exact mul_le_of_le_one_right hρ_pos.le (mem_closedBall_zero_iff.mp p.2.2)
      exact hInner_avoid (mapH p) hv hmem
  exact ⟨D', hcore_eq, hsub_fr, hdisj_L⟩

/-- Every `SmoothCap4D b` has all self-double points strictly inside `{‖u‖ < r_self}` for some
`r_self ∈ (3/4, 1)` (by local injectivity of `D.disc.extMap` + `D.open_disj_bdy` + `b.isEmbedding`). -/
theorem sub32_cap_self_dp_outer_radius
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b) :
    ∃ r_self : ℝ, 3 / 4 < r_self ∧ r_self < 1 ∧
      ∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y →
        ‖x.1‖ < r_self ∧ ‖y.1‖ < r_self := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  obtain ⟨δ_inj, hδinj0, ε_inj, hεinj0, hinj⟩ := disc_uniform_local_inj D.disc D.bij_fderiv
  let S_dp : Set (ClosedD2 × ClosedD2) :=
    {p : ClosedD2 × ClosedD2 | δ_inj ≤ ‖p.1.1 - p.2.1‖ ∧ D.disc.core p.1 = D.disc.core p.2}
  have hSdp_cpt : IsCompact S_dp :=
    ((isClosed_le continuous_const
      ((continuous_subtype_val.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd)).norm).inter
      (isClosed_eq (D.disc.core.continuous.comp continuous_fst)
        (D.disc.core.continuous.comp continuous_snd))).isCompact
  have hdp_lt1 : ∀ p ∈ S_dp, ‖p.1.1‖ < 1 := by
    rintro ⟨x, y⟩ ⟨hd, hEq⟩
    have hxy_ne : x ≠ y := fun h => by
      subst h; simp only [sub_self, norm_zero] at hd; linarith
    by_contra hx1
    have hx_sph : ‖x.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp x.2) (le_of_not_gt hx1)
    let px : attachingRegion :=
      ⟨(x, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), mem_sphere_zero_iff_norm.mpr hx_sph⟩
    have hx_bdy : D.disc.core x = b.map px := D.disc.agrees_boundary px
    by_cases hy1 : ‖y.1‖ < 1
    · exact Set.disjoint_left.mp D.open_disj_bdy
        ⟨(y, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), mem_ball_zero_iff.mpr hy1, rfl⟩
        ⟨px, hx_bdy.symm.trans hEq⟩
    · have hy_sph : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) (le_of_not_gt hy1)
      let py : attachingRegion :=
        ⟨(y, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), mem_sphere_zero_iff_norm.mpr hy_sph⟩
      have hpeq : px = py := b.isEmbedding.injective (hx_bdy.symm.trans (hEq.trans (D.disc.agrees_boundary py)))
      exact hxy_ne (congrArg (fun a : attachingRegion => a.1.1) hpeq)
  have hdp_in_Sdp : ∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y → (x, y) ∈ S_dp := by
    intro x y hne hEq
    refine ⟨?_, hEq⟩
    by_contra hlt; push Not at hlt
    have hneq := hinj (fun _ => 0) contDiff_const (fun _ _ => by simpa using hεinj0)
      (fun _ _ => by rw [fderiv_const_apply]; simpa using hεinj0) x y hlt hne
    rw [sub32_01b1_extMap_core_eq D.disc x, sub32_01b1_extMap_core_eq D.disc y] at hneq
    exact hneq hEq
  by_cases hne : S_dp.Nonempty
  · let fNorm : ClosedD2 × ClosedD2 → ℝ := fun p => ‖p.1.1‖
    have hfNorm_cont : Continuous fNorm := (continuous_subtype_val.comp continuous_fst).norm
    obtain ⟨pmax, hpmax_mem, hpmax⟩ := hSdp_cpt.exists_isMaxOn hne hfNorm_cont.continuousOn
    have hm_lt1 : ‖pmax.1.1‖ < 1 := hdp_lt1 pmax hpmax_mem
    let r_self : ℝ := max (7 / 8) ((‖pmax.1.1‖ + 1) / 2)
    refine ⟨r_self, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_lt (by norm_num) (by linarith), fun x y hxy hEq => ?_⟩
    have h1 : fNorm (x, y) ≤ fNorm pmax := hpmax (hdp_in_Sdp x y hxy hEq)
    have h2 : fNorm (y, x) ≤ fNorm pmax := hpmax (hdp_in_Sdp y x hxy.symm hEq.symm)
    dsimp only [fNorm] at h1 h2
    have hlt : ‖pmax.1.1‖ < r_self := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    exact ⟨lt_of_le_of_lt h1 hlt, lt_of_le_of_lt h2 hlt⟩
  · refine ⟨7 / 8, by norm_num, by norm_num, fun x y hxy hEq => ?_⟩
    exact False.elim (hne ⟨(x, y), hdp_in_Sdp x y hxy hEq⟩)

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Open thickening of a compact set preserves `HasControlDiameter r η` (zero `ProperSpace` needed). -/
theorem sub32_hasControlDiameter_thickening
    {r : M → HalfLine} (hr : Continuous r) (η : ControlRadius)
    {A : Set M} (hA_cpt : IsCompact A) (hA_small : HasControlDiameter r η A) :
    ∃ δ : ℝ, 0 < δ ∧ HasControlDiameter r η (Metric.thickening δ A) := by
  let U : Set (M × M) := {p : M × M | dist (r p.1) (r p.2) < η (r p.1)}
  have hU_open : IsOpen U :=
    isOpen_lt ((hr.comp continuous_fst).dist (hr.comp continuous_snd))
      ((η.continuous_toFun.comp hr).comp continuous_fst)
  have hsub : A ×ˢ A ⊆ U := fun p hp => hA_small p.1 hp.1 p.2 hp.2
  obtain ⟨δ, hδ0, hδ⟩ := (hA_cpt.prod hA_cpt).exists_thickening_subset_open hU_open hsub
  refine ⟨δ, hδ0, fun x hx y hy => ?_⟩
  obtain ⟨a, haA, hxa⟩ := Metric.mem_thickening_iff.mp hx
  obtain ⟨b, hbA, hyb⟩ := Metric.mem_thickening_iff.mp hy
  have hxy_th : (x, y) ∈ Metric.thickening δ (A ×ˢ A) :=
    Metric.mem_thickening_iff.mpr ⟨(a, b), ⟨haA, hbA⟩, max_lt hxa hyb⟩
  exact hδ hxy_th

/-- On any `SmoothModelSurfaceStage4D`, `basisA j` and `basisB j` are disjoint. -/
lemma sub32_basisA_disj_basisB
    {K : Set M} {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) :
    Disjoint (Set.range (S.toThickened.basisA j).map) (Set.range (S.toThickened.basisB j).map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hqEq⟩
  have hEqT : S.torusMap j (torusBasisAMap p) = S.torusMap j (torusBasisBMap q) := by
    rw [← S.basisA_eq j p, ← S.basisB_eq j q, hqEq]
  have hp_mem : torusBasisAMap p ∈ modelPuncturedTorus4D := (torusBasis_mem_and_not_bdry.1 p).1
  have hq_mem : torusBasisBMap q ∈ modelPuncturedTorus4D := (torusBasis_mem_and_not_bdry.2 q).1
  have hEqM := S.injOn_torus j hp_mem hq_mem hEqT
  have hnorm_eq := congrArg (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) hEqM
  simp only [torusBasisAMap, torusBasisBMap, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4,
    norm_smul, Real.norm_eq_abs, norm_rotAngle2D, norm_torusAntiE0,
    mem_sphere_zero_iff_norm.mp p.2, mul_one] at hnorm_eq
  have hcp : 0 < Real.cos ((1/8 : ℝ) * (p.1.2 : Euc 2) 1) := Real.cos_pos_of_mem_Ioo <| by
    have h1 : |(p.1.2 : Euc 2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, Real.pi_gt_d2]
  have hcq : 0 < Real.cos ((1/8 : ℝ) * (q.1.2 : Euc 2) 1) := Real.cos_pos_of_mem_Ioo <| by
    have h1 : |(q.1.2 : Euc 2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    constructor <;> linarith [(abs_le.mp h1).1, (abs_le.mp h1).2, Real.pi_gt_d2]
  have hvp : (rotAngle2D ((1/8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0) 0 = Real.cos ((1/8 : ℝ) * (p.1.2 : Euc 2) 1) := by
    simp [rotAngle2D, torusBaseE0]
  have hvq : (rotAngle2D ((1/8 : ℝ) * (q.1.2 : Euc 2) 1) torusAntiE0) 0 = -Real.cos ((1/8 : ℝ) * (q.1.2 : Euc 2) 1) := by
    simp [rotAngle2D, torusAntiE0]
  rw [hvp, hvq, abs_of_pos (by linarith), abs_of_pos (by linarith [Real.cos_le_one ((1/8 : ℝ) * (q.1.2 : Euc 2) 1)])] at hnorm_eq
  linarith

end CapPrepHelpers

section Stage2TopCapGeometry

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

lemma sub32_topCapBdry_sub_body
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (t : Extra05TopCapIdx S2_r1) :
    Set.range (extra05_topCapBdry S2_r1 t).map ⊆
      (if t.2.2.1 then (S2_r1.GB t.1 t.2.1).bodyCarrier else (S2_r1.GA t.1 t.2.1).bodyCarrier) := by
  rcases t with ⟨l, j, b1, b2, i⟩
  cases b1 <;> cases b2 <;> dsimp [extra05_topCapBdry]
  · exact ((S2_r1.GA l j).stage.toThickened.basisA_subset i).trans (subset_union_left.trans subset_union_left)
  · exact ((S2_r1.GA l j).stage.toThickened.basisB_subset i).trans (subset_union_left.trans subset_union_left)
  · exact ((S2_r1.GB l j).stage.toThickened.basisA_subset i).trans (subset_union_left.trans subset_union_left)
  · exact ((S2_r1.GB l j).stage.toThickened.basisB_subset i).trans (subset_union_left.trans subset_union_left)

/-- All Stage-2 top-cap attaching boundaries `extra05_topCapBdry S2_r1 t` are pairwise disjoint! -/
lemma sub32_topCapBdry_pairwise_disjoint
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch) :
    Pairwise fun t₁ t₂ : Extra05TopCapIdx S2_r1 =>
      Disjoint (Set.range (extra05_topCapBdry S2_r1 t₁).map)
        (Set.range (extra05_topCapBdry S2_r1 t₂).map) := by
  intro t₁ t₂ hne
  rcases t₁ with ⟨l₁, j₁, b1₁, b2₁, i₁⟩
  rcases t₂ with ⟨l₂, j₂, b1₂, b2₂, i₂⟩
  let x₁ : Σ k : Qv.Q.S.κ, Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus :=
    ⟨l₁, if b1₁ then Sum.inr j₁ else Sum.inl j₁⟩
  let x₂ : Σ k : Qv.Q.S.κ, Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus :=
    ⟨l₂, if b1₂ then Sum.inr j₂ else Sum.inl j₂⟩
  by_cases hx : x₁ = x₂
  · have hl : l₁ = l₂ := congrArg Sigma.fst hx
    subst hl
    have h2 : (if b1₁ then Sum.inr j₁ else Sum.inl j₁) = (if b1₂ then Sum.inr j₂ else Sum.inl j₂) := by
      simpa [x₁, x₂] using hx
    cases b1₁ <;> cases b1₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at h2
    · subst h2
      by_cases hi : i₁ = i₂
      · subst hi
        cases b2₁ <;> cases b2₂
        · exact False.elim (hne rfl)
        · exact sub32_basisA_disj_basisB (S2_r1.GA l₁ j₁).stage i₁
        · exact (sub32_basisA_disj_basisB (S2_r1.GA l₁ j₁).stage i₁).symm
        · exact False.elim (hne rfl)
      · have hpw := (S2_r1.GA l₁ j₁).stage.torus_pw_disjoint hi
        cases b2₁ <;> cases b2₂ <;>
          exact hpw.mono
            (by first | exact ((S2_r1.GA l₁ j₁).stage.basisA_subset_bdry i₁).trans sdiff_subset
                      | exact ((S2_r1.GA l₁ j₁).stage.basisB_subset_bdry i₁).trans sdiff_subset)
            (by first | exact ((S2_r1.GA l₁ j₁).stage.basisA_subset_bdry i₂).trans sdiff_subset
                      | exact ((S2_r1.GA l₁ j₁).stage.basisB_subset_bdry i₂).trans sdiff_subset)
    · subst h2
      by_cases hi : i₁ = i₂
      · subst hi
        cases b2₁ <;> cases b2₂
        · exact False.elim (hne rfl)
        · exact sub32_basisA_disj_basisB (S2_r1.GB l₁ j₁).stage i₁
        · exact (sub32_basisA_disj_basisB (S2_r1.GB l₁ j₁).stage i₁).symm
        · exact False.elim (hne rfl)
      · have hpw := (S2_r1.GB l₁ j₁).stage.torus_pw_disjoint hi
        cases b2₁ <;> cases b2₂ <;>
          exact hpw.mono
            (by first | exact ((S2_r1.GB l₁ j₁).stage.basisA_subset_bdry i₁).trans sdiff_subset
                      | exact ((S2_r1.GB l₁ j₁).stage.basisB_subset_bdry i₁).trans sdiff_subset)
            (by first | exact ((S2_r1.GB l₁ j₁).stage.basisA_subset_bdry i₂).trans sdiff_subset
                      | exact ((S2_r1.GB l₁ j₁).stage.basisB_subset_bdry i₂).trans sdiff_subset)
  · have hdisj := S2_r1.branchBodiesDisjoint_global hx
    have h1 := sub32_topCapBdry_sub_body S2_r1 ⟨l₁, j₁, b1₁, b2₁, i₁⟩
    have h2 := sub32_topCapBdry_sub_body S2_r1 ⟨l₂, j₂, b1₂, b2₂, i₂⟩
    cases b1₁ <;> cases b1₂ <;> simpa [x₁, x₂] using hdisj.mono h1 h2

/-- Every original Stage-2 top-cap core `extra05_topCap S2_r1 t₁` avoids every OTHER top-cap
attaching boundary `extra05_topCapBdry S2_r1 t₂` (`t₁ ≠ t₂`). -/
lemma sub32_topCap_orig_disj_other_bdry
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    {t₁ t₂ : Extra05TopCapIdx S2_r1} (hne : t₁ ≠ t₂) :
    Disjoint (Set.range (extra05_topCap S2_r1 t₁).disc.core)
      (Set.range (extra05_topCapBdry S2_r1 t₂).map) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, rfl⟩ hb₂
  by_cases hu : ‖(u : Euc 2)‖ < 1
  · have hopen_mem : (extra05_topCap S2_r1 t₁).disc.core u ∈
        Sum.elim (fun j => (S2_r1.GA t₁.1 j).openCapsCarrier)
          (fun j => (S2_r1.GB t₁.1 j).openCapsCarrier)
          (if t₁.2.2.1 then Sum.inr t₁.2.1 else Sum.inl t₁.2.1) := by
      rcases t₁ with ⟨l₁, j₁, b1₁, b2₁, i₁⟩
      cases b1₁ <;> cases b2₁ <;> dsimp [extra05_topCap]
      · exact Or.inl (Set.mem_iUnion.mpr ⟨i₁, ⟨(u, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), mem_ball_zero_iff.mpr hu, rfl⟩⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨i₁, ⟨(u, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), mem_ball_zero_iff.mpr hu, rfl⟩⟩)
      · exact Or.inl (Set.mem_iUnion.mpr ⟨i₁, ⟨(u, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), mem_ball_zero_iff.mpr hu, rfl⟩⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨i₁, ⟨(u, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), mem_ball_zero_iff.mpr hu, rfl⟩⟩)
    have hbody_mem : (extra05_topCap S2_r1 t₁).disc.core u ∈
        (S1.T t₂.1).stage.toThickened.thickening ∪
          (⋃ j, (S2_r1.GA t₂.1 j).bodyCarrier) ∪ (⋃ j, (S2_r1.GB t₂.1 j).bodyCarrier) := by
      have hb := sub32_topCapBdry_sub_body S2_r1 t₂ hb₂
      rcases t₂ with ⟨l₂, j₂, b1₂, b2₂, i₂⟩
      cases b1₂
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j₂, hb⟩))
      · exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, hb⟩)
    exact Set.disjoint_left.mp
      (S2_r1.openCapsAvoidAllBodies t₁.1 t₂.1 (if t₁.2.2.1 then Sum.inr t₁.2.1 else Sum.inl t₁.2.1))
      hopen_mem hbody_mem
  · have hu1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (le_of_not_gt hu)
    let p : attachingRegion := ⟨(u, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
    have hb₁ : (extra05_topCap S2_r1 t₁).disc.core u ∈ Set.range (extra05_topCapBdry S2_r1 t₁).map :=
      ⟨p, ((extra05_topCap S2_r1 t₁).disc.agrees_boundary p).symm⟩
    exact Set.disjoint_left.mp (sub32_topCapBdry_pairwise_disjoint S2_r1 hne) hb₁ hb₂

/-- Local finiteness of `M_B`, Stage-1/2 bodies, and Stage-2 top caps from `P.proper_r` + `hSmall`. -/
lemma sub32_lf_families
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (M_B : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)))
    (hMB_small : ∀ k, HasControlDiameter r η_r1 (Set.range (M_B k).disc.framing))
    (topCap : ∀ t : Extra05TopCapIdx S2_r1, SmoothCap4D (extra05_topCapBdry S2_r1 t))
    (hTop_small : ∀ t, HasControlDiameter r η_r1 (Set.range (topCap t).disc.framing)) :
    LocallyFinite (fun k : Qv.Q.S.κ => Set.range (M_B k).disc.framing) ∧
    LocallyFinite (fun k : Qv.Q.S.κ =>
      (S1.T k).stage.toThickened.thickening ∪
      (⋃ j, (S2_r1.GA k j).bodyCarrier) ∪ (⋃ j, (S2_r1.GB k j).bodyCarrier)) ∧
    LocallyFinite (fun t : Extra05TopCapIdx S2_r1 => Set.range (topCap t).disc.framing) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  let p₀ : attachingRegion :=
    ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
  have hMB_lf : LocallyFinite (fun k : Qv.Q.S.κ => Set.range (M_B k).disc.framing) := by
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.transverse_lf ?_
    intro R
    obtain ⟨L, _, hL⟩ := exists_bound_controlRadius_on_Iic η_r1 R
    refine ⟨R + L, fun k x hx hxr => ?_⟩
    let y : M := (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map p₀
    have hy_MB : y ∈ Set.range (M_B k).disc.framing := ⟨p₀.1, (M_B k).disc.agrees_boundary p₀⟩
    have hy_car : y ∈ (Qv.Q.transverseSurface k).carrier :=
      Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.basisB_subset _ ⟨p₀, rfl⟩))
    have hd : |(r x).1 - (r y).1| ≤ L := by
      simpa [Subtype.dist_eq, Real.dist_eq] using (hMB_small k x hx y hy_MB).le.trans (hL _ hxr)
    exact ⟨y, hy_car, by linarith [(abs_le.mp hd).1]⟩
  let bodyK (k : Qv.Q.S.κ) : Set M :=
    (S1.T k).stage.toThickened.thickening ∪
      (⋃ j, (S2_r1.GA k j).bodyCarrier) ∪ (⋃ j, (S2_r1.GB k j).bodyCarrier)
  let topK (k : Qv.Q.S.κ) : Set M :=
    ⋃ t : {t : Extra05TopCapIdx S2_r1 // t.1 = k}, Set.range (topCap t.1).disc.framing
  have hBT_lf : LocallyFinite (fun k : Qv.Q.S.κ => bodyK k ∪ topK k) := by
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.S.whitney_lf ?_
    intro R
    obtain ⟨L₁, hL1_nn, hL1⟩ := exists_bound_controlRadius_on_Iic η_r1 R
    obtain ⟨L₂, hL2_nn, hL2⟩ := exists_bound_controlRadius_on_Iic η_branch (R + L₁)
    obtain ⟨L₃, hL3_nn, hL3⟩ := exists_bound_controlRadius_on_Iic (stage4CapSepRadius_A3 η) (R + L₁ + L₂)
    refine ⟨R + L₁ + L₂ + L₃, fun k x hx hxr => ?_⟩
    let y : M := (Qv.Q.S.b_W k).map p₀
    have hy_w : y ∈ Set.range (Qv.Q.S.whitney k).framing := ⟨p₀.1, (Qv.Q.S.whitney k).agrees_boundary p₀⟩
    have hy_s1 : y ∈ (S1.T k).stage.toThickened.thickening := (S1.T k).stage.toThickened.bdry_subset ⟨p₀, rfl⟩
    have hFromS1 : ∀ w ∈ (S1.T k).stage.toThickened.thickening, (r w).1 ≤ R + L₁ + L₂ →
        (r y).1 ≤ R + L₁ + L₂ + L₃ := fun w hw hwr => by
      have hd : |(r w).1 - (r y).1| ≤ L₃ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using (S1.stage1_small_capSep k w hw y hy_s1).le.trans (hL3 _ hwr)
      linarith [(abs_le.mp hd).1]
    have hFromGA : ∀ (j : Fin (S1.T k).stage.toThickened.genus) (z : M),
        z ∈ (S2_r1.GA k j).bodyCarrier → (r z).1 ≤ R + L₁ → (r y).1 ≤ R + L₁ + L₂ + L₃ := fun j z hz hzr => by
      let w : M := ((S1.T k).stage.toThickened.basisA j).map p₀
      have hw_s1 : w ∈ (S1.T k).stage.toThickened.thickening := (S1.T k).stage.toThickened.basisA_subset j ⟨p₀, rfl⟩
      have hw_G : w ∈ (S2_r1.GA k j).bodyCarrier :=
        ((S2_r1.GA k j).stage.toThickened.bdry_subset.trans (subset_union_left.trans subset_union_left)) ⟨p₀, rfl⟩
      have hd : |(r z).1 - (r w).1| ≤ L₂ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using
          (S2_r1.branchSmall k (.inl j) z (Or.inl hz) w (Or.inl hw_G)).le.trans (hL2 _ hzr)
      exact hFromS1 w hw_s1 (by linarith [(abs_le.mp hd).1])
    have hFromGB : ∀ (j : Fin (S1.T k).stage.toThickened.genus) (z : M),
        z ∈ (S2_r1.GB k j).bodyCarrier → (r z).1 ≤ R + L₁ → (r y).1 ≤ R + L₁ + L₂ + L₃ := fun j z hz hzr => by
      let w : M := ((S1.T k).stage.toThickened.basisB j).map p₀
      have hw_s1 : w ∈ (S1.T k).stage.toThickened.thickening := (S1.T k).stage.toThickened.basisB_subset j ⟨p₀, rfl⟩
      have hw_G : w ∈ (S2_r1.GB k j).bodyCarrier :=
        ((S2_r1.GB k j).stage.toThickened.bdry_subset.trans (subset_union_left.trans subset_union_left)) ⟨p₀, rfl⟩
      have hd : |(r z).1 - (r w).1| ≤ L₂ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using
          (S2_r1.branchSmall k (.inr j) z (Or.inl hz) w (Or.inl hw_G)).le.trans (hL2 _ hzr)
      exact hFromS1 w hw_s1 (by linarith [(abs_le.mp hd).1])
    refine ⟨y, hy_w, ?_⟩
    rcases hx with ((hxS1 | hxGA) | hxGB) | hxTop
    · exact hFromS1 x hxS1 (by linarith)
    · rcases Set.mem_iUnion.mp hxGA with ⟨j, hj⟩; exact hFromGA j x hj (by linarith)
    · rcases Set.mem_iUnion.mp hxGB with ⟨j, hj⟩; exact hFromGB j x hj (by linarith)
    · rcases Set.mem_iUnion.mp hxTop with ⟨⟨t, rfl⟩, ht⟩
      let z : M := (extra05_topCapBdry S2_r1 t).map p₀
      have hz_top : z ∈ Set.range (topCap t).disc.framing := ⟨p₀.1, (topCap t).disc.agrees_boundary p₀⟩
      have hd : |(r x).1 - (r z).1| ≤ L₁ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using (hTop_small t x ht z hz_top).le.trans (hL1 _ hxr)
      have hzr : (r z).1 ≤ R + L₁ := by linarith [(abs_le.mp hd).1]
      have hz_body := sub32_topCapBdry_sub_body S2_r1 t ⟨p₀, rfl⟩
      rcases t with ⟨k', j, b1, b2, i⟩
      cases b1
      · exact hFromGA j z hz_body hzr
      · exact hFromGB j z hz_body hzr
  have hBody_lf : LocallyFinite bodyK := hBT_lf.subset fun _ => subset_union_left
  have hTop_lf : LocallyFinite (fun t : Extra05TopCapIdx S2_r1 => Set.range (topCap t).disc.framing) := by
    intro x
    obtain ⟨U, hU_nhds, hU_fin⟩ := hBT_lf x
    let fiber (k : Qv.Q.S.κ) : Type :=
      Σ (j : Fin (S1.T k).stage.toThickened.genus) (b1 b2 : Bool),
        Fin (if b1 then (S2_r1.GB k j).stage.toThickened.genus else (S2_r1.GA k j).stage.toThickened.genus)
    have hfib_fin (k : Qv.Q.S.κ) : Finite (fiber k) := inferInstance
    let S_idx : Set (Extra05TopCapIdx S2_r1) :=
      ⋃ k ∈ {k : Qv.Q.S.κ | ((bodyK k ∪ topK k) ∩ U).Nonempty},
        (fun f : fiber k => (⟨k, f.1, f.2.1, f.2.2.1, f.2.2.2⟩ : Extra05TopCapIdx S2_r1)) '' Set.univ
    have hS_fin : S_idx.Finite := hU_fin.biUnion fun k _ => (Set.finite_univ (α := fiber k)).image _
    refine ⟨U, hU_nhds, hS_fin.subset ?_⟩
    rintro ⟨k, j, b1, b2, i⟩ ⟨y, hyT, hyU⟩
    refine Set.mem_biUnion ⟨y, Or.inr (Set.mem_iUnion.mpr ⟨⟨⟨k, j, b1, b2, i⟩, rfl⟩, hyT⟩), hyU⟩ ?_
    exact ⟨⟨j, b1, b2, i⟩, Set.mem_univ _, rfl⟩
  exact ⟨hMB_lf, hBody_lf, hTop_lf⟩

/-- Closed obstacle preserving all 6 `hTop0_*` clearances (`hTop0_ownBranch`, `hTop0_otherOwn`,
`hTop0_foreignBody`, `hTop0_ownCollar`, `hTop0_foreignCollar`, `hTop0_clear_neckSlab`) for top cap `t`. -/
def sub32TopCapObs
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (t : Extra05TopCapIdx S2_r1) : Set M :=
  (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening ∪
    (⋃ j, (S2_r1.GA m j).bodyCarrier) ∪ (⋃ j, (S2_r1.GB m j).bodyCarrier)) ∪
  ((Qv.Q.S.outerCollar t.1).collarMap '' outerCollarClosedHalf) ∪
  (⋃ m : {m : Qv.Q.S.κ // m ≠ t.1}, Set.range (Qv.Q.S.outerCollar m.1).collarMap) ∪
  (⋃ k : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)

lemma sub32TopCapObs_isClosed
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (hBody_lf : LocallyFinite (fun k : Qv.Q.S.κ =>
      (S1.T k).stage.toThickened.thickening ∪
      (⋃ j, (S2_r1.GA k j).bodyCarrier) ∪ (⋃ j, (S2_r1.GB k j).bodyCarrier)))
    (t : Extra05TopCapIdx S2_r1) :
    IsClosed (sub32TopCapObs Qv hLift S1 S2_r1 t) := by
  have hS1_cl (m : Qv.Q.S.κ) : IsClosed ((S1.T m).stage.toThickened.thickening) :=
    (S1.T m).stage.toThickened.isCompact_thickening.isClosed
  have hG_cl : ∀ {K_o : Set M} {b : FramedDiskBoundary M K_o} (G : SmoothModelGrope4D b 1),
      IsClosed G.bodyCarrier := fun G => (SmoothModelGrope4D.isCompact_bodyCarrier G).isClosed
  have h1 : IsClosed (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening ∪
      (⋃ j, (S2_r1.GA m j).bodyCarrier) ∪ (⋃ j, (S2_r1.GB m j).bodyCarrier)) :=
    hBody_lf.isClosed_iUnion fun m =>
      ((hS1_cl m).union (isClosed_iUnion_of_finite fun j => hG_cl (S2_r1.GA m j))).union
        (isClosed_iUnion_of_finite fun j => hG_cl (S2_r1.GB m j))
  have h2 : IsClosed ((Qv.Q.S.outerCollar t.1).collarMap '' outerCollarClosedHalf) :=
    (isCompact_outerCollarClosedHalf.image (Qv.Q.S.outerCollar t.1).isEmbedding.continuous).isClosed
  have : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have h3 : IsClosed (⋃ m : {m : Qv.Q.S.κ // m ≠ t.1}, Set.range (Qv.Q.S.outerCollar m.1).collarMap) :=
    (Qv.Q.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun m =>
      (isCompact_range (Qv.Q.S.outerCollar m.1).isEmbedding.continuous).isClosed
  exact ((h1.union h2).union h3).union (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1

lemma sub32TopCapObs_orig_avoid
    {η η_branch η_r1 η_body : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (W : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2_r1)
    (t : Extra05TopCapIdx S2_r1) (u : ClosedD2) (hu : ‖u.1‖ < 1) :
    (extra05_topCap S2_r1 t).disc.core u ∉ sub32TopCapObs Qv hLift S1 S2_r1 t := by
  have hopen_mem : (extra05_topCap S2_r1 t).disc.core u ∈
      Sum.elim (fun j => (S2_r1.GA t.1 j).openCapsCarrier)
        (fun j => (S2_r1.GB t.1 j).openCapsCarrier)
        (if t.2.2.1 then Sum.inr t.2.1 else Sum.inl t.2.1) := by
    rcases t with ⟨l, j, b1, b2, i⟩
    cases b1 <;> cases b2 <;> dsimp [extra05_topCap]
    · exact Or.inl (Set.mem_iUnion.mpr ⟨i, ⟨(u, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), mem_ball_zero_iff.mpr hu, rfl⟩⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨(u, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), mem_ball_zero_iff.mpr hu, rfl⟩⟩)
    · exact Or.inl (Set.mem_iUnion.mpr ⟨i, ⟨(u, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), mem_ball_zero_iff.mpr hu, rfl⟩⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨(u, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), mem_ball_zero_iff.mpr hu, rfl⟩⟩)
  rintro (((hB | hOC) | hFC) | hNS)
  · rcases Set.mem_iUnion.mp hB with ⟨m, hm⟩
    exact Set.disjoint_left.mp
      (S2_r1.openCapsAvoidAllBodies t.1 m (if t.2.2.1 then Sum.inr t.2.1 else Sum.inl t.2.1))
      hopen_mem hm
  · exact Set.disjoint_left.mp
      (S2_r1.branchOwnCollar t.1 (if t.2.2.1 then Sum.inr t.2.1 else Sum.inl t.2.1))
      (by rcases t with ⟨l, j, b1, b2, i⟩; cases b1 <;> exact Or.inr hopen_mem) hOC
  · rcases Set.mem_iUnion.mp hFC with ⟨⟨m, hmt⟩, hm⟩
    exact Set.disjoint_left.mp
      (S2_r1.branchForeignCollar t.1 m hmt.symm (if t.2.2.1 then Sum.inr t.2.1 else Sum.inl t.2.1))
      (by rcases t with ⟨l, j, b1, b2, i⟩; cases b1 <;> exact Or.inr hopen_mem) hm
  · rcases Set.mem_iUnion.mp hNS with ⟨k, hk⟩
    exact Set.disjoint_left.mp (W.hTop_clear_neckSlab k t) ⟨u, rfl⟩ hk

end Stage2TopCapGeometry

section C1PairTransferAndSingleStep

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma sub32_01b1_compact_closed_avoid
    {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {F : A × Euc 2 → M} (hF : Continuous F)
    {C : Set M} (hC : IsClosed C) (h0 : ∀ a : A, F (a, 0) ∉ C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a : A) (v : Euc 2), ‖v‖ < ε → F (a, v) ∉ C := by
  have hopen : IsOpen (F ⁻¹' Cᶜ) := hC.isOpen_compl.preimage hF
  have hsub : (Set.univ : Set A) ×ˢ ({(0 : Euc 2)} : Set (Euc 2)) ⊆ F ⁻¹' Cᶜ := by
    rintro ⟨a, v⟩ ⟨_, hv⟩; have hv0 : v = 0 := hv; subst hv0; exact h0 a
  obtain ⟨U, V, hU, hV, hAU, h0V, hUV⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton hopen hsub
  obtain ⟨ε, hε0, hball⟩ := Metric.isOpen_iff.mp hV (0 : Euc 2) (h0V rfl)
  refine ⟨ε, hε0, fun a v hv => hUV ⟨hAU (Set.mem_univ a), hball (by simpa [Metric.mem_ball, dist_zero_right] using hv)⟩⟩

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma sub32_01b1_compact_dist_small
    {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {F : A × Euc 2 → M} (hF : Continuous F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a : A) (v : Euc 2), ‖v‖ < ε → dist (F (a, v)) (F (a, 0)) < δ := by
  let U : Set (A × Euc 2) := {p | dist (F p) (F (p.1, 0)) < δ}
  have hU : IsOpen U := isOpen_lt (hF.dist (hF.comp (continuous_fst.prodMk continuous_const))) continuous_const
  have hsub : (Set.univ : Set A) ×ˢ ({(0 : Euc 2)} : Set (Euc 2)) ⊆ U := by
    rintro ⟨a, v⟩ ⟨_, hv⟩; have hv0 : v = 0 := hv; subst hv0; simp [U, hδ]
  obtain ⟨W, V, _, hV, hAW, h0V, hWV⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton hU hsub
  obtain ⟨ε, hε0, hball⟩ := Metric.isOpen_iff.mp hV (0 : Euc 2) (h0V rfl)
  refine ⟨ε, hε0, fun a v hv => hWV ⟨hAW (Set.mem_univ a), hball (by simpa [Metric.mem_ball, dist_zero_right] using hv)⟩⟩

private lemma sub32_01b1_quant_stab_left
    (orient : SmoothOrientation4D M)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (D : SmoothCap4D b₁) (E : SmoothCap4D b₂)
    (hInner : ∀ (x y : ClosedD2), D.disc.core x = E.disc.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1)
    (hTransv : ∀ (x y : ClosedD2), D.disc.core x = E.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D E.disc) x.1 y.1 ≠ 0)
    {τ : ℝ} (hτ : 0 < τ) :
    {p : ClosedD2 × ClosedD2 | D.disc.core p.1 = E.disc.core p.2}.Finite ∧
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {R r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
        (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
        (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
        (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4),
        (∀ u : Euc 2, ‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε) →
        let D' := D.collarShear hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd
        ∃ e : {p : ClosedD2 × ClosedD2 | D.disc.core p.1 = E.disc.core p.2} ≃
            {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = E.disc.core p.2},
          ∀ p,
            ‖(e p).1.1.1 - p.1.1.1‖ < τ ∧
            ‖(e p).1.2.1 - p.1.2.1‖ < τ ∧
            manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D E.disc)
              (e p).1.1.1 (e p).1.2.1 =
            manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D E.disc)
              p.1.1.1 p.1.2.1 := by
  obtain ⟨hFin, ε, hε0, hst⟩ :=
    sub32_quant_transverse_stability_disc_pair orient D.disc E.disc le_rfl le_rfl
      D.bij_fderiv E.bij_fderiv hInner hTransv hτ
  refine ⟨hFin, ε, hε0, fun {R r₀} hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hφ_lt => ?_⟩
  let D' := D.collarShear hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd
  let D₁' := collarShearDisc D.disc hr₀_pos (hr₀_lt.trans_le hR_le) le_rfl φ hφ_cd hφ_supp hφ_bd D.bij_fderiv
  let D₂' := collarShearDisc E.disc (r₀ := 1 / 2) (R := 1) (by norm_num) (by norm_num) le_rfl
    (fun _ => 0) contDiff_const (fun _ _ => rfl) (fun _ => by norm_num) E.bij_fderiv
  obtain ⟨_, e0, he0⟩ := hst hr₀_pos (hr₀_lt.trans_le hR_le) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    φ (fun _ => 0) hφ_cd contDiff_const hφ_supp (fun _ _ => rfl) hφ_bd (fun _ => by norm_num)
    hφ_lt (fun _ => by simp [hε0])
  have hD1_core : ∀ x : ClosedD2, D₁'.core x = D'.disc.core x := fun x => by
    dsimp only [D', D₁', SmoothCap4D.collarShear]
    rw [collarShearDisc_core_eq D.disc hr₀_pos (hr₀_lt.trans_le hR_le) le_rfl φ hφ_cd hφ_supp hφ_bd D.bij_fderiv x,
      collarShearDisc_core_eq D.disc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd D.bij_fderiv x]
  have hD2_core : ∀ y : ClosedD2, D₂'.core y = E.disc.core y := fun y => by
    dsimp only [D₂']
    rw [collarShearDisc_core_eq E.disc (by norm_num) (by norm_num) le_rfl _ contDiff_const _ _ E.bij_fderiv y,
      sub32_01b1_extMap_core_eq E.disc y]
  have hD1_map : discCoreMap4D D₁' = discCoreMap4D D'.disc := by
    funext u
    dsimp only [D', D₁', SmoothCap4D.collarShear]
    rw [collarShearDisc_discCoreMap4D_eq D.disc hr₀_pos (hr₀_lt.trans_le hR_le) le_rfl φ hφ_cd hφ_supp hφ_bd D.bij_fderiv,
      collarShearDisc_discCoreMap4D_eq D.disc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd D.bij_fderiv]
  have hD2_map : discCoreMap4D D₂' = discCoreMap4D E.disc := by
    funext u
    dsimp only [D₂']
    rw [collarShearDisc_discCoreMap4D_eq E.disc (by norm_num) (by norm_num) le_rfl _ contDiff_const _ _ E.bij_fderiv]
    rfl
  let eCongr : {p : ClosedD2 × ClosedD2 | D₁'.core p.1 = D₂'.core p.2} ≃
      {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = E.disc.core p.2} :=
    { toFun := fun q => ⟨q.1, by
        change D'.disc.core q.1.1 = E.disc.core q.1.2
        rw [← hD1_core, ← hD2_core]; exact q.2⟩
      invFun := fun q => ⟨q.1, by
        change D₁'.core q.1.1 = D₂'.core q.1.2
        rw [hD1_core, hD2_core]; exact q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e := e0.trans eCongr
  refine ⟨e, fun p => ?_⟩
  have h := he0 p
  refine ⟨by simpa [e, eCongr, Subtype.dist_eq, dist_eq_norm] using h.1,
    by simpa [e, eCongr, Subtype.dist_eq, dist_eq_norm] using h.2.1, ?_⟩
  have h22 : manifoldTransverseSign4D orient (discCoreMap4D D₁') (discCoreMap4D D₂')
      (e0 p).1.1.1 (e0 p).1.2.1 =
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D E.disc) p.1.1.1 p.1.2.1 :=
    h.2.2
  rw [hD1_map, hD2_map] at h22
  exact h22

/-- **Zero-Radius-Loss `C¹` `SwarmFilledPairing` Transfer Threshold**:
Given `D : SmoothCap4D b₁`, `E : SmoothCap4D b₂`, `r_hit ∈ (0, 1/2)`, a closed obstacle `Z_obs`,
and a `SwarmFilledPairing` at radius `η_pair` where every hit has `‖u‖ < r_hit ∧ ‖v‖ < 1/2` and is
transverse, returns `ε_tr > 0` such that EVERY `C¹`-small `collarShear` `D'` (`‖φ‖ < ε_tr`,
`‖fderiv φ‖ < ε_tr`) supported inside `ball 0 R` (`R ≤ 1`) admits a transferred `SwarmFilledPairing`
at the **EXACT SAME RADIUS `η_pair`** avoiding `Z_obs`, with every hit still in `‖u‖ < r_hit ∧ ‖v‖ < 1/2`
and transverse! -/
theorem sub32_c1_pair_transfer_threshold
    {r : M → HalfLine} (hr : Continuous r) (orient : SmoothOrientation4D M)
    (η_pair : ControlRadius) {Z_obs : Set M} (hZ_cl : IsClosed Z_obs)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (D : SmoothCap4D b₁) (E : SmoothCap4D b₂)
    {r_hit : ℝ} (hrhit0 : 0 < r_hit) (hrhit_lt : r_hit < 1 / 2)
    (hHit_in : ∀ u v : ClosedD2, D.disc.core u = E.disc.core v → ‖u.1‖ < r_hit ∧ ‖v.1‖ < 1 / 2)
    (hHit_tr : ∀ u v : ClosedD2, D.disc.core u = E.disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D E.disc) u.1 v.1)
    (pair : SwarmV5.SwarmFilledPairing r η_pair Z_obs D.disc.core E.disc.core
      {p : ClosedD2 × ClosedD2 | D.disc.core p.1 = E.disc.core p.2}
      (fun p => manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D E.disc) p.1.1 p.2.1)) :
    ∃ ε_tr : ℝ, 0 < ε_tr ∧
      ∀ {R r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
        (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
        (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
        (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4),
        (∀ u : Euc 2, ‖φ u‖ < ε_tr ∧ ‖fderiv ℝ φ u‖ < ε_tr) →
        let D' := D.collarShear hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd
        (∀ u v : ClosedD2, D'.disc.core u = E.disc.core v → ‖u.1‖ < r_hit ∧ ‖v.1‖ < 1 / 2) ∧
        (∀ u v : ClosedD2, D'.disc.core u = E.disc.core v →
          IsManifoldTransverseAt 4 (discCoreMap4D D'.disc) (discCoreMap4D E.disc) u.1 v.1) ∧
        Nonempty (SwarmV5.SwarmFilledPairing r η_pair Z_obs D'.disc.core E.disc.core
          {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = E.disc.core p.2}
          (fun p => manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D E.disc) p.1.1 p.2.1)) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let S := {p : ClosedD2 × ClosedD2 | D.disc.core p.1 = E.disc.core p.2}
  have hS_fin : S.Finite := pair.finite
  let _ : Fintype S := hS_fin.fintype
  -- For each `p : S`, get fill-transfer threshold `ε_loop p > 0` and endpoint/C0 threshold `δ_p p > 0`!
  have hEach_fill : ∀ p : S, ∃ (D₀ : C(ClosedD2, M)) (δ_rad ε_loop δ_c0 δ_pt : ℝ),
      (∀ z : BoundaryS1, D₀ (boundaryS1ToD2 z) =
        whitneySegLoop D.disc.core E.disc.core p.1.1 (pair.inv p).1.1 p.1.2 (pair.inv p).1.2
          (pair.hit p) (pair.hit (pair.inv p)) z) ∧
      Disjoint (Set.range D₀) Z_obs ∧
      0 < δ_rad ∧ HasControlDiameter r η_pair (Metric.thickening δ_rad (Set.range D₀)) ∧
      0 < ε_loop ∧ 0 < δ_c0 ∧ 0 < δ_pt ∧
      (∀ γ₁ : C(BoundaryS1, M),
        (∀ z : BoundaryS1, dist (γ₁ z) (D₀ (boundaryS1ToD2 z)) < ε_loop) →
        ∃ D₁ : C(ClosedD2, M),
          (∀ z : BoundaryS1, D₁ (boundaryS1ToD2 z) = γ₁ z) ∧
          Set.range D₁ ⊆ Set.range D₀ ∪ (Metric.thickening δ_rad (Set.range D₀) ∩ Z_obsᶜ)) ∧
      (∀ (f₁ : C(ClosedD2, M)) (u₁ u₂ v₁ v₂ : ClosedD2)
          (h1 : f₁ u₁ = E.disc.core v₁) (h2 : f₁ u₂ = E.disc.core v₂),
        (∀ x : ClosedD2, dist (f₁ x) (D.disc.core x) < δ_c0) →
        ‖u₁.1 - p.1.1.1‖ < δ_pt → ‖u₂.1 - (pair.inv p).1.1.1‖ < δ_pt →
        ‖v₁.1 - p.1.2.1‖ < δ_pt → ‖v₂.1 - (pair.inv p).1.2.1‖ < δ_pt →
        ∀ z : BoundaryS1,
          dist (whitneySegLoop f₁ E.disc.core u₁ u₂ v₁ v₂ h1 h2 z)
            (D₀ (boundaryS1ToD2 z)) < ε_loop) := by
    intro p
    obtain ⟨D₀, hD₀_bdy, hD₀_disj, hD₀_small⟩ := pair.fill p
    obtain ⟨δ_rad, hδrad0, hδrad_diam⟩ :=
      sub32_hasControlDiameter_thickening hr η_pair (isCompact_range D₀.continuous) hD₀_small
    let W_op : Set M := Metric.thickening δ_rad (Set.range D₀) ∩ Z_obsᶜ
    have hWop_open : IsOpen W_op := Metric.isOpen_thickening.inter hZ_cl.isOpen_compl
    let γ₀ : C(BoundaryS1, M) := ⟨fun z => D₀ (boundaryS1ToD2 z), D₀.continuous.comp continuous_boundaryS1ToD2⟩
    have hγ₀_W : ∀ z : BoundaryS1, γ₀ z ∈ W_op := fun z =>
      ⟨Metric.self_subset_thickening hδrad0 _ ⟨boundaryS1ToD2 z, rfl⟩,
       Set.disjoint_left.mp hD₀_disj ⟨boundaryS1ToD2 z, rfl⟩⟩
    obtain ⟨ε_loop, hεloop0, hfill⟩ :=
      sub32_fill_transfer_of_close_loop hr hWop_open γ₀ hγ₀_W D₀ (fun _ => rfl)
    obtain ⟨δ_loop, hδloop0, hseg⟩ :=
      sub32_whitneySegLoop_close_of_pert D.disc.core E.disc.core hεloop0
    refine ⟨D₀, δ_rad, ε_loop, δ_loop, δ_loop, hD₀_bdy, hD₀_disj, hδrad0, hδrad_diam,
      hεloop0, hδloop0, hδloop0, hfill, fun f₁ u₁ u₂ v₁ v₂ h1 h2 hfc0 hu1 hu2 hv1 hv2 z => ?_⟩
    rw [hD₀_bdy z]
    exact hseg f₁ E.disc.core p.1.1 (pair.inv p).1.1 p.1.2 (pair.inv p).1.2 u₁ u₂ v₁ v₂
      (pair.hit p) (pair.hit (pair.inv p)) h1 h2 hfc0 (fun _ => by simp [hδloop0])
      (by simpa [Subtype.dist_eq, dist_eq_norm] using hu1)
      (by simpa [Subtype.dist_eq, dist_eq_norm] using hu2)
      (by simpa [Subtype.dist_eq, dist_eq_norm] using hv1)
      (by simpa [Subtype.dist_eq, dist_eq_norm] using hv2) z
  choose D₀ δ_rad ε_loop δ_c0 δ_pt hD₀_bdy hD₀_disj hδrad0 hδrad_diam hεloop0 hδc00 hδpt0 hfill hseg using hEach_fill
  -- Take a uniform positive bound `δ_pt_min`, `δ_c0_min`, `δ_rad_in` over finite `S`!
  let δ_pt_min : ℝ :=
    if hne : (Finset.univ : Finset S).Nonempty then
      (Finset.univ : Finset S).inf' hne fun p =>
        min (δ_pt p) (min (r_hit - ‖p.1.1.1‖) (1 / 2 - ‖p.1.2.1‖))
    else 1 / 4
  have hδpt_min0 : 0 < δ_pt_min := by
    dsimp only [δ_pt_min]
    split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun p _ =>
        lt_min (hδpt0 p) (lt_min (by linarith [(hHit_in p.1.1 p.1.2 p.2).1])
          (by linarith [(hHit_in p.1.1 p.1.2 p.2).2]))
    · norm_num
  let δ_c0_min : ℝ :=
    if hne : (Finset.univ : Finset S).Nonempty then
      (Finset.univ : Finset S).inf' hne fun p => δ_c0 p
    else 1 / 4
  have hδc0_min0 : 0 < δ_c0_min := by
    dsimp only [δ_c0_min]
    split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun p _ => hδc00 p
    · norm_num
  -- Get quantitative `C¹` stability threshold `ε_st` for `(D, E)` at `δ_pt_min`!
  obtain ⟨_, ε_st, hεst0, hst⟩ :=
    sub32_01b1_quant_stab_left orient D E
      (fun u v h => ⟨(hHit_in u v h).1.trans (by linarith), (hHit_in u v h).2.trans (by norm_num)⟩)
      (fun u v h => (manifoldTransverseSign4D_ne_zero_iff_transverse orient
        (by simpa [discCoreMap4D_eq_core] using h)).mpr (hHit_tr u v h))
      hδpt_min0
  -- Get `C⁰` shear radius `ε_c0` ensuring `dist (D.extMap (u, v)) (D.core u) < δ_c0_min`!
  obtain ⟨ε_c0, hεc00, hεc0⟩ :=
    sub32_01b1_compact_dist_small (A := ClosedD2)
      (F := fun q : ClosedD2 × Euc 2 => D.disc.extMap (euc2ProdToEuc4 (q.1.1, q.2)))
      (D.disc.contMDiff_extMap.continuous.comp
        (euc2ProdToEuc4CLM.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
      hδc0_min0
  let ε_tr : ℝ := min ε_st ε_c0
  refine ⟨ε_tr, lt_min hεst0 hεc00, fun {R r₀} hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hφ_lt => ?_⟩
  let D' := D.collarShear hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd
  have hD'_core : ∀ x : ClosedD2, D'.disc.core x = D.disc.extMap (euc2ProdToEuc4 (x.1, φ x.1)) :=
    fun x => collarShearDisc_core_eq D.disc hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd D.bij_fderiv x
  have hφ_st : ∀ u : Euc 2, ‖φ u‖ < ε_st ∧ ‖fderiv ℝ φ u‖ < ε_st := fun u =>
    ⟨(hφ_lt u).1.trans_le (min_le_left _ _), (hφ_lt u).2.trans_le (min_le_left _ _)⟩
  have hD'_c0 : ∀ x : ClosedD2, dist (D'.disc.core x) (D.disc.core x) < δ_c0_min := fun x => by
    rw [hD'_core x, ← sub32_01b1_extMap_core_eq D.disc x]
    exact hεc0 x (φ x.1) ((hφ_lt x.1).1.trans_le (min_le_right _ _))
  obtain ⟨e, he⟩ := hst hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd hφ_st
  have he_close : ∀ p : S, ‖(e p).1.1.1 - p.1.1.1‖ < δ_pt_min ∧ ‖(e p).1.2.1 - p.1.2.1‖ < δ_pt_min :=
    fun p => ⟨(he p).1, (he p).2.1⟩
  have he_sgn : ∀ p : S, manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D E.disc)
      (e p).1.1.1 (e p).1.2.1 =
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D E.disc) p.1.1.1 p.1.2.1 :=
    fun p => (he p).2.2
  have hHit_in' : ∀ u v : ClosedD2, D'.disc.core u = E.disc.core v → ‖u.1‖ < r_hit ∧ ‖v.1‖ < 1 / 2 := by
    intro u v hEq
    let q : {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = E.disc.core p.2} := ⟨(u, v), hEq⟩
    let p : S := e.symm q
    have hpe : e p = q := e.apply_symm_apply q
    have hcl := he_close p
    rw [hpe] at hcl
    have hle : δ_pt_min ≤ min (r_hit - ‖p.1.1.1‖) (1 / 2 - ‖p.1.2.1‖) := by
      dsimp only [δ_pt_min]
      have hne : (Finset.univ : Finset S).Nonempty := ⟨p, Finset.mem_univ p⟩
      split_ifs
      exact (Finset.inf'_le (f := fun a : S => min (δ_pt a) (min (r_hit - ‖a.1.1.1‖) (1 / 2 - ‖a.1.2.1‖)))
        (Finset.mem_univ p)).trans (min_le_right _ _)
    have h1 := norm_add_le p.1.1.1 (u.1 - p.1.1.1); simp only [add_sub_cancel] at h1
    have h2 := norm_add_le p.1.2.1 (v.1 - p.1.2.1); simp only [add_sub_cancel] at h2
    exact ⟨by linarith [hcl.1, hle.trans (min_le_left _ _)],
           by linarith [hcl.2, hle.trans (min_le_right _ _)]⟩
  have hHit_tr' : ∀ u v : ClosedD2, D'.disc.core u = E.disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D D'.disc) (discCoreMap4D E.disc) u.1 v.1 := by
    intro u v hEq
    let q : {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = E.disc.core p.2} := ⟨(u, v), hEq⟩
    let p : S := e.symm q
    have hpe : e p = q := e.apply_symm_apply q
    have hsgn := he_sgn p; rw [hpe] at hsgn
    have hne0 : manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D E.disc) u.1 v.1 ≠ 0 := by
      rw [hsgn]
      have hpEq : discCoreMap4D D.disc p.1.1.1 = discCoreMap4D E.disc p.1.2.1 := by
        rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact p.2
      exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hpEq).mpr (hHit_tr p.1.1 p.1.2 p.2)
    have hqEq : discCoreMap4D D'.disc u.1 = discCoreMap4D E.disc v.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hqEq).mp hne0
  let S' := {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = E.disc.core p.2}
  have hS'_fin : S'.Finite := by
    have : Finite S' := Finite.of_equiv S e
    exact Set.toFinite S'
  let inv' : S' → S' := fun q => e (pair.inv (e.symm q))
  refine ⟨hHit_in', hHit_tr', ⟨{
    finite := hS'_fin
    inv := inv'
    involutive := fun q => by dsimp only [inv']; rw [e.symm_apply_apply, pair.involutive, e.apply_symm_apply]
    no_fixed := fun q h => pair.no_fixed (e.symm q) (e.injective (by simpa [inv'] using h))
    sign_abs := fun q => by
      have hs := he_sgn (e.symm q); rw [e.apply_symm_apply] at hs
      rw [hs]; exact pair.sign_abs (e.symm q)
    opposite := fun q => by
      have h1 := he_sgn (pair.inv (e.symm q))
      have h2 := he_sgn (e.symm q); rw [e.apply_symm_apply] at h2
      change manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D E.disc)
          (e (pair.inv (e.symm q))).1.1.1 (e (pair.inv (e.symm q))).1.2.1 = _
      rw [h1, h2]; exact pair.opposite (e.symm q)
    hit := fun q => q.2
    fill := fun q => by
      let p : S := e.symm q
      have hne : (Finset.univ : Finset S).Nonempty := ⟨p, Finset.mem_univ p⟩
      have hδc0_le : δ_c0_min ≤ δ_c0 p := by
        dsimp only [δ_c0_min]; split_ifs
        exact Finset.inf'_le (f := fun a : S => δ_c0 a) (Finset.mem_univ p)
      have hδpt_le : δ_pt_min ≤ δ_pt p := by
        dsimp only [δ_pt_min]; split_ifs
        exact (Finset.inf'_le (f := fun a : S => min (δ_pt a) (min (r_hit - ‖a.1.1.1‖) (1 / 2 - ‖a.1.2.1‖)))
          (Finset.mem_univ p)).trans (min_le_left _ _)
      have hq_eq : e p = q := e.apply_symm_apply q
      have hcl1 := he_close p; rw [hq_eq] at hcl1
      have hcl2 := he_close (pair.inv p)
      let γ₁ : C(BoundaryS1, M) :=
        whitneySegLoop D'.disc.core E.disc.core q.1.1 (inv' q).1.1 q.1.2 (inv' q).1.2 q.2 (inv' q).2
      have hγ_close : ∀ z : BoundaryS1, dist (γ₁ z) (D₀ p (boundaryS1ToD2 z)) < ε_loop p := fun z =>
        hseg p D'.disc.core q.1.1 (inv' q).1.1 q.1.2 (inv' q).1.2 q.2 (inv' q).2
          (fun x => (hD'_c0 x).trans_le hδc0_le)
          (hcl1.1.trans_le hδpt_le) (hcl2.1.trans_le hδpt_le)
          (hcl1.2.trans_le hδpt_le) (hcl2.2.trans_le hδpt_le) z
      obtain ⟨D₁, hD₁_bdy, hD₁_sub⟩ := hfill p γ₁ hγ_close
      refine ⟨D₁, hD₁_bdy, ?_, ?_⟩
      · rw [Set.disjoint_left]
        intro y hy hZ
        rcases hD₁_sub hy with h0 | ⟨_, hnotZ⟩
        · exact Set.disjoint_left.mp (hD₀_disj p) h0 hZ
        · exact hnotZ hZ
      · intro x hx y hy
        exact hδrad_diam p x
          (by rcases hD₁_sub hx with h0 | ⟨h1, _⟩; exact Metric.self_subset_thickening (hδrad0 p) _ h0; exact h1)
          y
          (by rcases hD₁_sub hy with h0 | ⟨h1, _⟩; exact Metric.self_subset_thickening (hδrad0 p) _ h0; exact h1)
  }⟩⟩

/-- Pass (ii.5) helper: given a self-transverse cap `D2` avoiding `ClosedAvoid ∪ Z_avoid` inside `R`,
returns a `C¹`-small `collarShear` (`< ε_bound`, supported inside `ball 0 (1/2)`) making `D2w`
transverse on `closedBall 0 r_hit` to every `E_W l` on `closedBall 0 (1/2)` (hence finitely many
hits!), while preserving `doublePoints.Finite`, centrality inside `R`, `ClosedAvoid`, and `Z_avoid`. -/
private lemma sub32_01b1_pass25_whitney_transv
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K} (D2 : SmoothCap4D b)
    {R r_hit : ℝ} (hR_gt : 3 / 4 < R) (hR_le : R ≤ 1) (hrhit0 : 0 < r_hit) (hrhit_lt : r_hit < 1 / 2)
    (hD2_finDP : D2.disc.doublePoints.Finite)
    (hD2_self_cent : ∀ x y : ClosedD2, x ≠ y → D2.disc.core x = D2.disc.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R)
    (hD2_self_tr : ∀ x y : ClosedD2, x ≠ y → D2.disc.core x = D2.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D2.disc) (discCoreMap4D D2.disc) x.1 y.1 ≠ 0)
    {ClosedAvoid : Set M} (hCl_cl : IsClosed ClosedAvoid)
    (hD2_cl : ∀ x : ClosedD2, ‖x.1‖ < R → D2.disc.core x ∉ ClosedAvoid)
    {Z_avoid : Set M} (hZav_fin : Z_avoid.Finite)
    (hD2_disjZ : Disjoint (Set.range D2.disc.core) Z_avoid)
    {mW : ℕ} {KW : Fin mW → Set M} {bW : ∀ l : Fin mW, FramedDiskBoundary M (KW l)}
    (E_W : ∀ l : Fin mW, CInfFramedDisc (bW l))
    {ε_bound : ℝ} (hεb0 : 0 < ε_bound) :
    ∃ (r_w0 : ℝ) (hrw0_pos : 0 < r_w0) (hrw0_lt : r_w0 < 1 / 2)
      (φ_w : Euc 2 → Euc 2) (hφw_cd : ContDiff ℝ ∞ φ_w)
      (hφw_supp : ∀ u : Euc 2, r_w0 < ‖u‖ → φ_w u = 0)
      (hφw_bd : ∀ u : Euc 2, ‖φ_w u‖ ≤ 1 / 4),
      (∀ u : Euc 2, ‖φ_w u‖ < ε_bound ∧ ‖fderiv ℝ φ_w u‖ < ε_bound) ∧
      let D2w : SmoothCap4D b := D2.collarShear hrw0_pos hrw0_lt (by norm_num : (1 / 2 : ℝ) ≤ 1) φ_w hφw_cd hφw_supp hφw_bd
      D2w.disc.doublePoints.Finite ∧
      (∀ x y : ClosedD2, x ≠ y → D2w.disc.core x = D2w.disc.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R) ∧
      (∀ x : ClosedD2, ‖x.1‖ < R → D2w.disc.core x ∉ ClosedAvoid) ∧
      Disjoint (Set.range D2w.disc.core) Z_avoid ∧
      (∀ l : Fin mW, {u : ClosedD2 | ‖u.1‖ ≤ r_hit ∧
        D2w.disc.core u ∈ (E_W l).core '' {v : ClosedD2 | ‖v.1‖ ≤ 1 / 2}}.Finite) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  obtain ⟨_, ε_self2, hεself20, hstab_self2⟩ :=
    disc_pert_transverse_stability_self orient orient.chartSign_locallyConstant D2.disc D2.bij_fderiv
      (fun x y hne hEq => ⟨(hD2_self_cent x y hne hEq).1.trans_le hR_le, (hD2_self_cent x y hne hEq).2.trans_le hR_le⟩)
      hD2_self_tr
  let OuterD2 : Set M := D2.disc.core '' {a : ClosedD2 | R ≤ ‖a.1‖}
  have hOuterD2_cl : IsClosed OuterD2 :=
    ((isClosed_le continuous_const continuous_subtype_val.norm).isCompact.image D2.disc.core.continuous).isClosed
  let Cl_w : Set M := ClosedAvoid ∪ Z_avoid ∪ OuterD2
  have hClw_cl : IsClosed Cl_w := (hCl_cl.union hZav_fin.isClosed).union hOuterD2_cl
  let A_half : Set ClosedD2 := {x : ClosedD2 | ‖x.1‖ ≤ 1 / 2}
  have hAhalf_cpt : IsCompact A_half := (isClosed_le continuous_subtype_val.norm continuous_const).isCompact
  have : CompactSpace A_half := isCompact_iff_compactSpace.mp hAhalf_cpt
  obtain ⟨ε_cl2, hεcl20, hεcl2⟩ := sub32_01b1_compact_closed_avoid (A := A_half)
    (F := fun q : A_half × Euc 2 => D2.disc.extMap (euc2ProdToEuc4 (q.1.1.1, q.2)))
    (D2.disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)))
    hClw_cl (fun a hmem => by
      rw [sub32_01b1_extMap_core_eq D2.disc a.1] at hmem
      have ha_le : ‖a.1.1‖ ≤ 1 / 2 := a.2
      rcases hmem with (h1 | h2) | ⟨x, hxR, hxEq⟩
      · exact hD2_cl a.1 (by linarith) h1
      · exact Set.disjoint_left.mp hD2_disjZ ⟨a.1, rfl⟩ h2
      · have hxR' : R ≤ ‖x.1‖ := hxR
        have hne : x ≠ a.1 := fun h => by subst h; linarith
        exact not_lt_of_ge hxR' (hD2_self_cent x a.1 hne hxEq).1)
  let r_w : ℝ := (r_hit + 1 / 2) / 2
  let r_w2 : ℝ := (r_w + 1 / 2) / 2
  let r_w0 : ℝ := (r_w2 + 1 / 2) / 2
  have hrw_pos : 0 < r_w := by dsimp only [r_w]; linarith
  have hrhit_lt_rw : r_hit < r_w := by dsimp only [r_w]; linarith
  have hrw_lt_rw2 : r_w < r_w2 := by dsimp only [r_w, r_w2]; linarith
  have hrw2_lt_rw0 : r_w2 < r_w0 := by dsimp only [r_w, r_w2, r_w0]; linarith
  have hrw0_pos : 0 < r_w0 := hrw_pos.trans (hrw_lt_rw2.trans hrw2_lt_rw0)
  have hrw0_lt_half : r_w0 < 1 / 2 := by dsimp only [r_w, r_w2, r_w0]; linarith
  let ε_w : ℝ := min (min ε_bound (1 / 4)) (min ε_self2 ε_cl2)
  have hεw0 : 0 < ε_w := lt_min (lt_min hεb0 (by norm_num)) (lt_min hεself20 hεcl20)
  obtain ⟨B_w, hBw0, hBw_le⟩ := discInteriorBump_fderiv_bounded hrw_pos hrw_lt_rw2
  let η_w : ℝ := min ε_w (ε_w / (B_w + 1))
  have hηw0 : 0 < η_w := lt_min hεw0 (div_pos hεw0 (by linarith))
  obtain ⟨c_w, hcw_lt, hcw_tr, _⟩ := exists_small_normal_shift_transverse_and_avoiding
    D2.disc.contMDiff_extMap (isCompact_closedBall (0 : Euc 2) r_w)
    (fun u hu => D2.bij_fderiv (⟨u, by
      rw [ClosedD2, mem_closedBall_zero_iff]
      have h1 : ‖u‖ ≤ r_w := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      linarith⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
    (m := mW) (V := fun _ => OpenD2) (surf := fun l => discCoreMap4D (E_W l))
    (fun _ => Metric.isOpen_ball)
    (fun l => ((E_W l).contMDiff_extMap.comp
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn)
    Set.finite_empty hηw0
  let φ_w : Euc 2 → Euc 2 := fun u => discInteriorBump r_w r_w2 u • c_w
  have hφw_cd : ContDiff ℝ ∞ φ_w := (discInteriorBump_contDiff r_w r_w2).smul contDiff_const
  have hφw_supp : ∀ u : Euc 2, r_w0 < ‖u‖ → φ_w u = 0 := fun u hu => by
    dsimp only [φ_w]; rw [discInteriorBump_zero_of_ge hrw_pos hrw_lt_rw2 (by linarith), zero_smul]
  have hφw_norm : ∀ u : Euc 2, ‖φ_w u‖ < ε_w := fun u => by
    have hIcc := discInteriorBump_mem_Icc r_w r_w2 u
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hIcc.1]
    have hc1 : ‖c_w‖ < ε_w := lt_of_lt_of_le hcw_lt (min_le_left _ _)
    nlinarith [norm_nonneg c_w]
  have hφw_fd : ∀ u : Euc 2, ‖fderiv ℝ φ_w u‖ < ε_w := fun u => by
    have h1 : ‖fderiv ℝ φ_w u‖ ≤ ‖fderiv ℝ (discInteriorBump r_w r_w2) u‖ * ‖c_w‖ := by
      have hfd := (((discInteriorBump_contDiff r_w r_w2).differentiable (by simp) u).hasFDerivAt.smul_const c_w).fderiv
      change ‖fderiv ℝ (fun x => discInteriorBump r_w r_w2 x • c_w) u‖ ≤ _
      rw [hfd]
      exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
        simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
        calc ‖(fderiv ℝ (discInteriorBump r_w r_w2) u) v‖ * ‖c_w‖
            ≤ (‖fderiv ℝ (discInteriorBump r_w r_w2) u‖ * ‖v‖) * ‖c_w‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg c_w)
          _ = ‖fderiv ℝ (discInteriorBump r_w r_w2) u‖ * ‖c_w‖ * ‖v‖ := by ring
    have hc2 : ‖c_w‖ < ε_w / (B_w + 1) := lt_of_lt_of_le hcw_lt (min_le_right _ _)
    have hB1 : 0 < B_w + 1 := by linarith
    calc ‖fderiv ℝ φ_w u‖ ≤ ‖fderiv ℝ (discInteriorBump r_w r_w2) u‖ * ‖c_w‖ := h1
      _ ≤ B_w * ‖c_w‖ := mul_le_mul_of_nonneg_right (hBw_le u) (norm_nonneg c_w)
      _ ≤ (B_w + 1) * ‖c_w‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg c_w)
      _ < (B_w + 1) * (ε_w / (B_w + 1)) := mul_lt_mul_of_pos_left hc2 hB1
      _ = ε_w := mul_div_cancel₀ _ hB1.ne'
  have hφw_bd : ∀ u : Euc 2, ‖φ_w u‖ ≤ 1 / 4 := fun u =>
    (hφw_norm u).le.trans ((min_le_left _ _).trans (min_le_right _ _))
  let D2w : SmoothCap4D b := D2.collarShear hrw0_pos hrw0_lt_half (by norm_num : (1 / 2 : ℝ) ≤ 1) φ_w hφw_cd hφw_supp hφw_bd
  have hD2w_core : ∀ x : ClosedD2, D2w.disc.core x = D2.disc.extMap (euc2ProdToEuc4 (x.1, φ_w x.1)) :=
    fun x => collarShearDisc_core_eq D2.disc hrw0_pos hrw0_lt_half (by norm_num) φ_w hφw_cd hφw_supp hφw_bd D2.bij_fderiv x
  have hD2w_map : discCoreMap4D D2w.disc = fun u => D2.disc.extMap (euc2ProdToEuc4 (u, φ_w u)) :=
    collarShearDisc_discCoreMap4D_eq D2.disc hrw0_pos hrw0_lt_half (by norm_num) φ_w hφw_cd hφw_supp hφw_bd D2.bij_fderiv
  have hD2w_eq_half : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → D2w.disc.framing p = D2.disc.framing p :=
    fun p hp => collarShearDisc_framing_eq_of_norm_ge D2.disc hrw0_pos hrw0_lt_half (by norm_num) φ_w hφw_cd hφw_supp hφw_bd D2.bij_fderiv hp
  have hD2w_finDP : D2w.disc.doublePoints.Finite := by
    have hεle : ε_w ≤ ε_self2 := (min_le_right _ _).trans (min_le_left _ _)
    obtain ⟨eS, _⟩ := hstab_self2 hrw0_pos (hrw0_lt_half.trans (by norm_num)) φ_w hφw_cd hφw_supp hφw_bd
      (fun u _ => ⟨(hφw_norm u).trans_le hεle, (hφw_fd u).trans_le hεle⟩)
    let D2w_ns := normalShearDisc D2.disc hrw0_pos (hrw0_lt_half.trans (by norm_num)) φ_w hφw_cd hφw_supp hφw_bd D2.bij_fderiv
    have hcore_eq : ∀ x : ClosedD2, D2w_ns.core x = D2w.disc.core x := fun x =>
      (normalShearDisc_core_eq D2.disc hrw0_pos (hrw0_lt_half.trans (by norm_num)) φ_w hφw_cd hφw_supp hφw_bd D2.bij_fderiv x).trans
        (hD2w_core x).symm
    let eC : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D2w_ns.core p.1 = D2w_ns.core p.2} ≃ D2w.disc.doublePoints :=
      { toFun := fun q => ⟨q.1, ⟨q.2.1, by rw [← hcore_eq, ← hcore_eq]; exact q.2.2⟩⟩
        invFun := fun q => ⟨q.1, ⟨q.2.1, by rw [hcore_eq, hcore_eq]; exact q.2.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have : Finite {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D2.disc.core p.1 = D2.disc.core p.2} := hD2_finDP.to_subtype
    have : Finite D2w.disc.doublePoints := Finite.of_equiv _ (eS.trans eC)
    exact Set.toFinite _
  have hD2w_clw : ∀ x : ClosedD2, ‖x.1‖ ≤ 1 / 2 → D2w.disc.core x ∉ Cl_w := fun x hx => by
    rw [hD2w_core x]
    exact hεcl2 ⟨x, hx⟩ (φ_w x.1) ((hφw_norm x.1).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hD2w_self_cent : ∀ x y : ClosedD2, x ≠ y → D2w.disc.core x = D2w.disc.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R := by
    have h1 : ∀ a b : ClosedD2, a ≠ b → D2w.disc.core a = D2w.disc.core b → ‖a.1‖ < R := by
      intro a b hab hE
      by_contra hge; push Not at hge
      have ha_eq : D2w.disc.core a = D2.disc.core a :=
        hD2w_eq_half (a, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩) (by linarith)
      by_cases hb_ge : 1 / 2 ≤ ‖b.1‖
      · have hb_eq : D2w.disc.core b = D2.disc.core b :=
          hD2w_eq_half (b, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩) hb_ge
        exact not_lt_of_ge hge (hD2_self_cent a b hab (ha_eq.symm.trans (hE.trans hb_eq))).1
      · exact hD2w_clw b (not_le.mp hb_ge).le (Or.inr ⟨a, hge, ha_eq.symm.trans hE⟩)
    exact fun x y hxy hEq => ⟨h1 x y hxy hEq, h1 y x hxy.symm hEq.symm⟩
  have hD2w_cl : ∀ x : ClosedD2, ‖x.1‖ < R → D2w.disc.core x ∉ ClosedAvoid := fun x hx => by
    by_cases hx_half : ‖x.1‖ ≤ 1 / 2
    · exact fun hm => hD2w_clw x hx_half (Or.inl (Or.inl hm))
    · have hEq : D2w.disc.core x = D2.disc.core x :=
        hD2w_eq_half (x, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩) (not_le.mp hx_half).le
      rw [hEq]; exact hD2_cl x hx
  have hD2w_disjZ : Disjoint (Set.range D2w.disc.core) Z_avoid := by
    rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hZ
    by_cases hx_half : ‖x.1‖ ≤ 1 / 2
    · exact hD2w_clw x hx_half (Or.inl (Or.inr hZ))
    · have hEq : D2w.disc.core x = D2.disc.core x :=
        hD2w_eq_half (x, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩) (not_le.mp hx_half).le
      rw [hEq] at hZ; exact Set.disjoint_left.mp hD2_disjZ ⟨x, rfl⟩ hZ
  have hD2w_finW : ∀ l : Fin mW, {u : ClosedD2 | ‖u.1‖ ≤ r_hit ∧
      D2w.disc.core u ∈ (E_W l).core '' {v : ClosedD2 | ‖v.1‖ ≤ 1 / 2}}.Finite := by
    intro l
    let PW : Set (ClosedD2 × ClosedD2) :=
      {p | ‖p.1.1‖ ≤ r_hit ∧ ‖p.2.1‖ ≤ 1 / 2 ∧ D2w.disc.core p.1 = (E_W l).core p.2}
    have hPW_cpt : IsCompact PW :=
      ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
        ((isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const).inter
          (isClosed_eq (D2w.disc.core.continuous.comp continuous_fst)
            ((E_W l).core.continuous.comp continuous_snd)))).isCompact
    have hiso : ∀ p : PW, ∃ U : Set (ClosedD2 × ClosedD2), IsOpen U ∧ p.1 ∈ U ∧ ∀ q ∈ U ∩ PW, q = p.1 := by
      rintro ⟨⟨u, v⟩, ⟨hu_le, hv_le, hEq⟩⟩
      have hEqE : D2w.disc.extMap (euc2ProdToEuc4 (u.1, 0)) = (E_W l).extMap (euc2ProdToEuc4 (v.1, 0)) := by
        rw [sub32_01b1_extMap_core_eq D2w.disc u, sub32_01b1_extMap_core_eq (E_W l) v]; exact hEq
      have htr_w : IsManifoldTransverseAt 4 (discCoreMap4D D2w.disc) (discCoreMap4D (E_W l)) u.1 v.1 := by
        intro hEqM
        have hev : discCoreMap4D D2w.disc =ᶠ[𝓝 u.1] fun w => D2.disc.extMap (euc2ProdToEuc4 (w, c_w)) := by
          refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (hu_le.trans_lt hrhit_lt_rw))) ?_
          intro w hw
          rw [hD2w_map]
          dsimp only [φ_w]
          rw [discInteriorBump_one_of_le hrw_pos hrw_lt_rw2 (mem_ball_zero_iff.mp hw).le, one_smul]
        have htr0 := hcw_tr l u.1 (mem_closedBall_zero_iff.mpr (hu_le.trans hrhit_lt_rw.le))
          v.1 (mem_ball_zero_iff.mpr (hv_le.trans_lt (by norm_num)))
          (hev.self_of_nhds.symm.trans hEqM)
        let e := chartAt Euc4 (discCoreMap4D D2w.disc u.1)
        have he_eq : e = chartAt Euc4 (D2.disc.extMap (euc2ProdToEuc4 (u.1, c_w))) :=
          congrArg (chartAt Euc4) hev.self_of_nhds
        change LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D D2w.disc) u.1).toLinearMap ⊔
          LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D (E_W l)) v.1).toLinearMap = ⊤
        rw [(hev.fun_comp e).fderiv_eq, he_eq]
        exact htr0
      have hsgn_ne : manifoldTransverseSign4D orient (discCoreMap4D D2w.disc) (discCoreMap4D (E_W l)) u.1 v.1 ≠ 0 :=
        (manifoldTransverseSign4D_ne_zero_iff_transverse orient
          (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq)).mpr htr_w
      obtain ⟨ρ_st, ε_st, hρst0, hεst0, hst⟩ :=
        local_manifold_transverse_stability_normal_pert orient orient.chartSign_locallyConstant
          D2w.disc.contMDiff_extMap (E_W l).contMDiff_extMap hEqE hsgn_ne
      obtain ⟨q₀, _, _, _, _, huniq⟩ := hst (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
        (fun _ _ => by simp [hεst0]) (fun _ _ => by simp [hεst0])
      have hq₀_eq : (u.1, v.1) = q₀ := huniq (u.1, v.1) (Metric.mem_closedBall_self hρst0.le)
        (Metric.mem_closedBall_self hρst0.le) hEqE
      let U : Set (ClosedD2 × ClosedD2) :=
        {q | q.1.1 ∈ Metric.ball u.1 ρ_st ∧ q.2.1 ∈ Metric.ball v.1 ρ_st}
      refine ⟨U, (Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_fst)).inter
        (Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_snd)),
        ⟨Metric.mem_ball_self hρst0, Metric.mem_ball_self hρst0⟩, fun ⟨a, b⟩ ⟨⟨ha, hb⟩, _, _, habEq⟩ => ?_⟩
      have habE : D2w.disc.extMap (euc2ProdToEuc4 (a.1, 0)) = (E_W l).extMap (euc2ProdToEuc4 (b.1, 0)) := by
        rw [sub32_01b1_extMap_core_eq D2w.disc a, sub32_01b1_extMap_core_eq (E_W l) b]; exact habEq
      have hqab := huniq (a.1, b.1) (Metric.ball_subset_closedBall ha) (Metric.ball_subset_closedBall hb) habE
      have hpair : (a.1, b.1) = (u.1, v.1) := hqab.trans hq₀_eq.symm
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hpair)) (Subtype.ext (congrArg Prod.snd hpair))
    choose U hU_open hpU hU_iso using hiso
    obtain ⟨t, ht_cov⟩ := hPW_cpt.elim_finite_subcover (fun p : PW => U p) (fun p => hU_open p)
      (fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hpU ⟨p, hp⟩⟩)
    have hPW_fin : PW.Finite := (t.finite_toSet.image Subtype.val).subset fun p hp => by
      rcases mem_iUnion₂.mp (ht_cov hp) with ⟨b, hbt, hpb⟩
      exact ⟨b, hbt, (hU_iso b p ⟨hpb, hp⟩).symm⟩
    refine (hPW_fin.image Prod.fst).subset ?_
    rintro u ⟨hu_le, v, hv_le, hEq⟩
    exact ⟨(u, v), ⟨hu_le, hv_le, hEq.symm⟩, rfl⟩
  refine ⟨r_w0, hrw0_pos, hrw0_lt_half, φ_w, hφw_cd, hφw_supp, hφw_bd,
    fun u => ⟨(hφw_norm u).trans_le ((min_le_left _ _).trans (min_le_left _ _)),
      (hφw_fd u).trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩,
    hD2w_finDP, hD2w_self_cent, hD2w_cl, hD2w_disjZ, hD2w_finW⟩

set_option maxHeartbeats 2000000 in
/-- **Single-Cap 3-Pass `C¹`-Small Clean Step (`sub32_single_topCap_clean_step`)**:
Given one top cap `D : SmoothCap4D b`, `R ∈ (3/4, 1)` (outer collar radius), `r_hit ∈ (0, 1/2)`,
finite previous top caps `E_prev`, finite intersecting `M_B` caps `E_MB` (with `SwarmFilledPairing`
at `η_pair` avoiding closed `Z_obs`), closed `ClosedAvoid` on `{‖u‖ < R}`, closed `BdyAvoid` on
`{‖u‖ ≤ r_hit}`, and finite `Z_avoid` (central inside `R`), performs:
- Pass (i): `swarmW09B_disc_make_self_transverse_collar`
- Pass (ii): `swarmW09B_disc_make_transverse_to_discs_and_avoid_collar` (against `E_prev` & `Z_avoid`)
- Pass (iii): finite Sard-shift loop (`sub32_single_hit_sard_shift`) killing all `DP(D) ∩ E_MB` hits!
Outputs `D' : SmoothCap4D b` fixing `{R ≤ ‖p.1‖}`, preserving ALL clearances, `SwarmFilledPairing`s
with `E_MB`, finite transverse hits with `E_prev`, `D'.disc.doublePoints.Finite`, `Disjoint (range D'.core) Z_avoid`,
AND **zero `DP(D') ∩ E_MB` hits**! -/
theorem sub32_single_topCap_clean_step
    {r : M → HalfLine} (hr : Continuous r) (orient : SmoothOrientation4D M)
    (η_pair : ControlRadius) {Z_obs : Set M} (hZobs_cl : IsClosed Z_obs)
    {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {R r_hit : ℝ} (hR_gt : 3 / 4 < R) (hR_le : R ≤ 1) (hrhit0 : 0 < r_hit) (hrhit_lt : r_hit < 1 / 2)
    (hD_self_central : ∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R)
    {mP : ℕ} {KP : Fin mP → Set M} {bP : ∀ j : Fin mP, FramedDiskBoundary M (KP j)}
    (E_prev : ∀ j : Fin mP, SmoothCap4D (bP j))
    (hD_prev_central : ∀ (j : Fin mP) (x y : ClosedD2), D.disc.core x = (E_prev j).disc.core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1)
    (hD_bdy_prev : ∀ j : Fin mP, Disjoint (Set.range D.disc.framing) (Set.range (bP j).map))
    {mB : ℕ} {KB : Fin mB → Set M} {bB : ∀ j : Fin mB, FramedDiskBoundary M (KB j)}
    (E_MB : ∀ j : Fin mB, SmoothCap4D (bB j))
    (hHit_in : ∀ (j : Fin mB) (u v : ClosedD2), D.disc.core u = (E_MB j).disc.core v → ‖u.1‖ < r_hit ∧ ‖v.1‖ < 1 / 2)
    (hHit_tr : ∀ (j : Fin mB) (u v : ClosedD2), D.disc.core u = (E_MB j).disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D (E_MB j).disc) u.1 v.1)
    (pair_MB : ∀ j : Fin mB, SwarmV5.SwarmFilledPairing r η_pair Z_obs D.disc.core (E_MB j).disc.core
      {p : ClosedD2 × ClosedD2 | D.disc.core p.1 = (E_MB j).disc.core p.2}
      (fun p => manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D (E_MB j).disc) p.1.1 p.2.1))
    {ClosedAvoid : Set M} (hCl_cl : IsClosed ClosedAvoid)
    (hCl_avoid : ∀ x : ClosedD2, ‖x.1‖ < R → D.disc.core x ∉ ClosedAvoid)
    {BdyAvoid : Set M} (hBdyAv_cl : IsClosed BdyAvoid)
    (hBdyAv_avoid : ∀ x : ClosedD2, ‖x.1‖ ≤ r_hit → D.disc.core x ∉ BdyAvoid)
    {Z_avoid : Set M} (hZav_fin : Z_avoid.Finite)
    (hZav_central : ∀ x : ClosedD2, D.disc.core x ∈ Z_avoid → ‖x.1‖ < R)
    (hMB_cross_sub_Z : ∀ j₁ j₂ : Fin mB, j₁ ≠ j₂ → ∀ v₁ v₂ : ClosedD2,
      (E_MB j₁).disc.core v₁ = (E_MB j₂).disc.core v₂ → (E_MB j₁).disc.core v₁ ∈ Z_avoid)
    (hMB_dp_sub_Z : ∀ j : Fin mB, ∀ v₁ v₂ : ClosedD2, v₁ ≠ v₂ →
      (E_MB j).disc.core v₁ = (E_MB j).disc.core v₂ → (E_MB j).disc.core v₁ ∈ Z_avoid)
    {mW : ℕ} {KW : Fin mW → Set M} {bW : ∀ l : Fin mW, FramedDiskBoundary M (KW l)}
    (E_W : ∀ l : Fin mW, CInfFramedDisc (bW l))
    (hW_disj_MB : ∀ (l : Fin mW) (j : Fin mB),
      Disjoint (Set.range (E_W l).core) (Set.range (E_MB j).disc.core)) :
    ∃ D' : SmoothCap4D b,
      Set.range D'.disc.framing ⊆ Set.range D.disc.framing ∧
      (∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D'.disc.framing p = D.disc.framing p) ∧
      D'.disc.doublePoints.Finite ∧
      (∀ x y : ClosedD2, x ≠ y → D'.disc.core x = D'.disc.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R) ∧
      (∀ (j : Fin mP) (x y : ClosedD2), D'.disc.core x = (E_prev j).disc.core y →
        ‖x.1‖ < R ∧ ‖y.1‖ < 1 ∧
        IsManifoldTransverseAt 4 (discCoreMap4D D'.disc) (discCoreMap4D (E_prev j).disc) x.1 y.1) ∧
      (∀ j : Fin mP, {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = (E_prev j).disc.core p.2}.Finite) ∧
      (∀ x : ClosedD2, ‖x.1‖ < R → D'.disc.core x ∉ ClosedAvoid) ∧
      (∀ x : ClosedD2, ‖x.1‖ ≤ r_hit → D'.disc.core x ∉ BdyAvoid) ∧
      Disjoint (Set.range D'.disc.core) Z_avoid ∧
      (∀ (j : Fin mB) (u v : ClosedD2), D'.disc.core u = (E_MB j).disc.core v → ‖u.1‖ < r_hit ∧ ‖v.1‖ < 1 / 2) ∧
      (∀ (j : Fin mB) (u v : ClosedD2), D'.disc.core u = (E_MB j).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D D'.disc) (discCoreMap4D (E_MB j).disc) u.1 v.1) ∧
      (∀ j : Fin mB, Nonempty (SwarmV5.SwarmFilledPairing r η_pair Z_obs D'.disc.core (E_MB j).disc.core
        {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = (E_MB j).disc.core p.2}
        (fun p => manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D (E_MB j).disc) p.1.1 p.2.1))) ∧
      (∀ (j : Fin mB) (u v : ClosedD2), D'.disc.core u = (E_MB j).disc.core v →
        ∀ u' : ClosedD2, D'.disc.core u' = D'.disc.core u → u' = u) ∧
      (∀ l : Fin mW, {u : ClosedD2 | ‖u.1‖ ≤ r_hit ∧
        D'.disc.core u ∈ (E_W l).core '' {v : ClosedD2 | ‖v.1‖ ≤ 1 / 2}}.Finite) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hR_pos : 0 < R := by linarith
  -- Helper: compute joint `ε > 0` for `E_MB` pairing transfers + `BdyAvoid` on `{‖x‖ ≤ r_hit}`!
  have hJointThresh : ∀ (Dc : SmoothCap4D b),
      (∀ (j : Fin mB) (u v : ClosedD2), Dc.disc.core u = (E_MB j).disc.core v → ‖u.1‖ < r_hit ∧ ‖v.1‖ < 1 / 2) →
      (∀ (j : Fin mB) (u v : ClosedD2), Dc.disc.core u = (E_MB j).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D Dc.disc) (discCoreMap4D (E_MB j).disc) u.1 v.1) →
      (∀ j : Fin mB, SwarmV5.SwarmFilledPairing r η_pair Z_obs Dc.disc.core (E_MB j).disc.core
        {p : ClosedD2 × ClosedD2 | Dc.disc.core p.1 = (E_MB j).disc.core p.2}
        (fun p => manifoldTransverseSign4D orient (discCoreMap4D Dc.disc) (discCoreMap4D (E_MB j).disc) p.1.1 p.2.1)) →
      (∀ x : ClosedD2, ‖x.1‖ ≤ r_hit → Dc.disc.core x ∉ BdyAvoid) →
      ∃ ε : ℝ, 0 < ε ∧
        ∀ {R' r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R') (hR'_le : R' ≤ 1)
          (φ : Euc 2 → Euc 2) (hφ_cd : ContDiff ℝ ∞ φ)
          (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
          (hφ_bd : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4),
          (∀ u : Euc 2, ‖φ u‖ < ε ∧ ‖fderiv ℝ φ u‖ < ε) →
          let Dc' := Dc.collarShear hr₀_pos hr₀_lt hR'_le φ hφ_cd hφ_supp hφ_bd
          (∀ x : ClosedD2, ‖x.1‖ ≤ r_hit → Dc'.disc.core x ∉ BdyAvoid) ∧
          (∀ (j : Fin mB) (u v : ClosedD2), Dc'.disc.core u = (E_MB j).disc.core v → ‖u.1‖ < r_hit ∧ ‖v.1‖ < 1 / 2) ∧
          (∀ (j : Fin mB) (u v : ClosedD2), Dc'.disc.core u = (E_MB j).disc.core v →
            IsManifoldTransverseAt 4 (discCoreMap4D Dc'.disc) (discCoreMap4D (E_MB j).disc) u.1 v.1) ∧
          (∀ j : Fin mB, Nonempty (SwarmV5.SwarmFilledPairing r η_pair Z_obs Dc'.disc.core (E_MB j).disc.core
            {p : ClosedD2 × ClosedD2 | Dc'.disc.core p.1 = (E_MB j).disc.core p.2}
            (fun p => manifoldTransverseSign4D orient (discCoreMap4D Dc'.disc) (discCoreMap4D (E_MB j).disc) p.1.1 p.2.1))) := by
    intro Dc hIn hTr hP hBdy
    choose ε_j hεj0 hεj using fun j : Fin mB =>
      sub32_c1_pair_transfer_threshold hr orient η_pair hZobs_cl Dc (E_MB j) hrhit0 hrhit_lt (hIn j) (hTr j) (hP j)
    let A_rhit : Set ClosedD2 := {x : ClosedD2 | ‖x.1‖ ≤ r_hit}
    have hA_cpt : IsCompact A_rhit := (isClosed_le continuous_subtype_val.norm continuous_const).isCompact
    have : CompactSpace A_rhit := isCompact_iff_compactSpace.mp hA_cpt
    obtain ⟨ε_b, hεb0, hεb⟩ := sub32_01b1_compact_closed_avoid (A := A_rhit)
      (F := fun q : A_rhit × Euc 2 => Dc.disc.extMap (euc2ProdToEuc4 (q.1.1.1, q.2)))
      (Dc.disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)))
      hBdyAv_cl (fun a => by rw [sub32_01b1_extMap_core_eq Dc.disc a.1]; exact hBdy a.1 a.2)
    let ε_min : ℝ :=
      if hne : (Finset.univ : Finset (Fin mB)).Nonempty then
        min ε_b ((Finset.univ : Finset (Fin mB)).inf' hne ε_j)
      else ε_b
    have hεmin0 : 0 < ε_min := by
      dsimp only [ε_min]; split_ifs with hne
      · exact lt_min hεb0 ((Finset.lt_inf'_iff hne).mpr fun j _ => hεj0 j)
      · exact hεb0
    refine ⟨ε_min, hεmin0, fun hr₀_pos hr₀_lt hR'_le φ hφ_cd hφ_supp hφ_bd hφ_lt => ?_⟩
    have hφ_b : ∀ u : Euc 2, ‖φ u‖ < ε_b := fun u =>
      (hφ_lt u).1.trans_le (by dsimp only [ε_min]; split_ifs; exact min_le_left _ _; exact le_rfl)
    have hφ_j : ∀ j : Fin mB, ∀ u : Euc 2, ‖φ u‖ < ε_j j ∧ ‖fderiv ℝ φ u‖ < ε_j j := fun j u => by
      have hle : ε_min ≤ ε_j j := by
        dsimp only [ε_min]
        have hne : (Finset.univ : Finset (Fin mB)).Nonempty := ⟨j, Finset.mem_univ j⟩
        split_ifs
        exact (min_le_right _ _).trans (Finset.inf'_le (f := ε_j) (Finset.mem_univ j))
      exact ⟨(hφ_lt u).1.trans_le hle, (hφ_lt u).2.trans_le hle⟩
    refine ⟨fun x hx => ?_,
      fun j => (hεj j hr₀_pos hr₀_lt hR'_le φ hφ_cd hφ_supp hφ_bd (hφ_j j)).1,
      fun j => (hεj j hr₀_pos hr₀_lt hR'_le φ hφ_cd hφ_supp hφ_bd (hφ_j j)).2.1,
      fun j => (hεj j hr₀_pos hr₀_lt hR'_le φ hφ_cd hφ_supp hφ_bd (hφ_j j)).2.2⟩
    dsimp only [SmoothCap4D.collarShear]
    rw [collarShearDisc_core_eq Dc.disc hr₀_pos hr₀_lt hR'_le φ hφ_cd hφ_supp hφ_bd Dc.bij_fderiv x]
    exact hεb ⟨x, hx⟩ (φ x.1) (hφ_b x.1)
  -- Helper: check `D_c ∩ E_prev j` stays inside `{‖x‖ < R}` under any shear fixing `{R ≤ ‖p.1‖}`!
  have hPrev_central_of_sub : ∀ (Dc : SmoothCap4D b),
      Set.range Dc.disc.framing ⊆ Set.range D.disc.framing →
      (∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → Dc.disc.framing p = D.disc.framing p) →
      ∀ (j : Fin mP) (x y : ClosedD2), Dc.disc.core x = (E_prev j).disc.core y → ‖x.1‖ < R ∧ ‖y.1‖ < 1 := by
    intro Dc hsub hcol j x y hEq
    constructor
    · by_contra hge; push Not at hge
      have h1 : Dc.disc.core x = D.disc.core x := hcol (x, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩) hge
      exact not_lt_of_ge hge (hD_prev_central j x y (h1.symm.trans hEq)).1
    · by_contra hge; push Not at hge
      have hy1 : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) hge
      let py : attachingRegion := ⟨(y, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩), mem_sphere_zero_iff_norm.mpr hy1⟩
      have hmem_bdy : Dc.disc.core x ∈ Set.range (bP j).map :=
        ⟨py, ((E_prev j).disc.agrees_boundary py).symm.trans hEq.symm⟩
      exact Set.disjoint_left.mp (hD_bdy_prev j) (hsub (Dc.disc.range_core_subset ⟨x, rfl⟩)) hmem_bdy
  -- Pass (i): Make `D` self-transverse (`D1`)!
  obtain ⟨ε₁, hε10, hε1⟩ := hJointThresh D hHit_in hHit_tr pair_MB hBdyAv_avoid
  obtain ⟨r₁, hr1_pos, hr1_lt, φ₁, hφ1_cd, hφ1_supp, hφ1_bd, hφ1_lt,
      hD1_self_cent, hD1_self_tr, hD1_cl, _⟩ :=
    swarmW09B_disc_make_self_transverse_collar orient (mS := 0) (K_S := ∅) Fin.elim0 (fun l => l.elim0)
      D.disc hR_pos hR_le D.bij_fderiv hD_self_central hCl_cl hCl_avoid (fun l => l.elim0) hε10
  let D1 : SmoothCap4D b := D.collarShear hr1_pos hr1_lt hR_le φ₁ hφ1_cd hφ1_supp hφ1_bd
  have hD1_sub : Set.range D1.disc.framing ⊆ Set.range D.disc.framing :=
    collarShearDisc_range_subset D.disc hr1_pos hr1_lt hR_le φ₁ hφ1_cd hφ1_supp hφ1_bd D.bij_fderiv
  have hD1_col : ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D1.disc.framing p = D.disc.framing p :=
    fun p hp => collarShearDisc_framing_eq_of_norm_ge D.disc hr1_pos hr1_lt hR_le φ₁ hφ1_cd hφ1_supp hφ1_bd D.bij_fderiv hp
  have hD1_t := hε1 hr1_pos hr1_lt hR_le φ₁ hφ1_cd hφ1_supp hφ1_bd hφ1_lt
  let pair1 := fun j => Classical.choice (hD1_t.2.2.2 j)
  have hD1_Z_cent : ∀ x : ClosedD2, D1.disc.core x ∈ Z_avoid → ‖x.1‖ < R := fun x hx => by
    by_contra hge; push Not at hge
    have h1 : D1.disc.core x = D.disc.core x := hD1_col (x, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩) hge
    exact not_lt_of_ge hge (hZav_central x (h1 ▸ hx))
  -- Pass (ii): Make `D1` transverse to `E_prev` & disjoint from `Z_avoid` (`D2`)!
  obtain ⟨ε₂, hε20, hε2⟩ := hJointThresh D1 hD1_t.2.1 hD1_t.2.2.1 pair1 hD1_t.1
  obtain ⟨r₂, hr2_pos, hr2_lt, φ₂, hφ2_cd, hφ2_supp, hφ2_bd, hφ2_lt,
      hD2_self_cent, hD2_prev_cent, hD2_cl, hD2_disjZ, he_self2, _, hD2_prev_tr⟩ :=
    swarmW09B_disc_make_transverse_to_discs_and_avoid_collar orient (mS := 0) (K_S := ∅) Fin.elim0
      (fun j => (E_prev j).disc) hZav_fin D1.disc hR_pos hR_le (fun l => l.elim0)
      D1.bij_fderiv hD1_self_cent (hPrev_central_of_sub D1 hD1_sub hD1_col)
      (fun j => (hD_bdy_prev j).mono_left hD1_sub) hD1_Z_cent hCl_cl hD1_cl hD1_self_tr (fun l => l.elim0) hε20
  let D2 : SmoothCap4D b := D1.collarShear hr2_pos hr2_lt hR_le φ₂ hφ2_cd hφ2_supp hφ2_bd
  have hD2_sub : Set.range D2.disc.framing ⊆ Set.range D.disc.framing :=
    (collarShearDisc_range_subset D1.disc hr2_pos hr2_lt hR_le φ₂ hφ2_cd hφ2_supp hφ2_bd D1.bij_fderiv).trans hD1_sub
  have hD2_col : ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D2.disc.framing p = D.disc.framing p := fun p hp =>
    (collarShearDisc_framing_eq_of_norm_ge D1.disc hr2_pos hr2_lt hR_le φ₂ hφ2_cd hφ2_supp hφ2_bd D1.bij_fderiv hp).trans (hD1_col p hp)
  have hD2_t := hε2 hr2_pos hr2_lt hR_le φ₂ hφ2_cd hφ2_supp hφ2_bd hφ2_lt
  let pair2 := fun j => Classical.choice (hD2_t.2.2.2 j)
  have hD1_finDP : D1.disc.doublePoints.Finite := by
    obtain ⟨δ_inj, hδinj0, ε_inj, hεinj0, hinj⟩ := disc_uniform_local_inj D1.disc D1.bij_fderiv
    let S_dp : Set (ClosedD2 × ClosedD2) :=
      {p : ClosedD2 × ClosedD2 | δ_inj ≤ ‖p.1.1 - p.2.1‖ ∧ D1.disc.core p.1 = D1.disc.core p.2}
    have hSdp_cpt : IsCompact S_dp :=
      ((isClosed_le continuous_const
        ((continuous_subtype_val.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd)).norm).inter
        (isClosed_eq (D1.disc.core.continuous.comp continuous_fst)
          (D1.disc.core.continuous.comp continuous_snd))).isCompact
    have hdp_sub : D1.disc.doublePoints ⊆ S_dp := by
      rintro ⟨x, y⟩ ⟨hne, hEq⟩
      refine ⟨?_, hEq⟩
      by_contra hlt; push Not at hlt
      have hneq := hinj (fun _ => 0) contDiff_const (fun _ _ => by simpa using hεinj0)
        (fun _ _ => by rw [fderiv_const_apply]; simpa using hεinj0) x y hlt hne
      rw [sub32_01b1_extMap_core_eq D1.disc x, sub32_01b1_extMap_core_eq D1.disc y] at hneq
      exact hneq hEq
    have hiso : ∀ p : S_dp, ∃ U : Set (ClosedD2 × ClosedD2), IsOpen U ∧ p.1 ∈ U ∧ ∀ q ∈ U ∩ S_dp, q = p.1 := by
      rintro ⟨⟨x, y⟩, ⟨hd, hEq⟩⟩
      have hxy_ne : x ≠ y := fun h => by subst h; simp only [sub_self, norm_zero] at hd; linarith
      have hEqE : D1.disc.extMap (euc2ProdToEuc4 (x.1, 0)) = D1.disc.extMap (euc2ProdToEuc4 (y.1, 0)) := by
        rw [sub32_01b1_extMap_core_eq D1.disc x, sub32_01b1_extMap_core_eq D1.disc y]; exact hEq
      obtain ⟨ρ_st, ε_st, hρst0, hεst0, hst⟩ :=
        local_manifold_transverse_stability_normal_pert orient orient.chartSign_locallyConstant
          D1.disc.contMDiff_extMap D1.disc.contMDiff_extMap hEqE (hD1_self_tr x y hxy_ne hEq)
      obtain ⟨q₀, _, _, _, _, huniq⟩ := hst (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
        (fun _ _ => by simp [hεst0]) (fun _ _ => by simp [hεst0])
      have hq₀_eq : (x.1, y.1) = q₀ := huniq (x.1, y.1) (Metric.mem_closedBall_self hρst0.le)
        (Metric.mem_closedBall_self hρst0.le) hEqE
      let U : Set (ClosedD2 × ClosedD2) :=
        {q | q.1.1 ∈ Metric.ball x.1 ρ_st ∧ q.2.1 ∈ Metric.ball y.1 ρ_st}
      refine ⟨U, (Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_fst)).inter
        (Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_snd)),
        ⟨Metric.mem_ball_self hρst0, Metric.mem_ball_self hρst0⟩, fun ⟨a, b⟩ ⟨⟨ha, hb⟩, _, habEq⟩ => ?_⟩
      have habE : D1.disc.extMap (euc2ProdToEuc4 (a.1, 0)) = D1.disc.extMap (euc2ProdToEuc4 (b.1, 0)) := by
        rw [sub32_01b1_extMap_core_eq D1.disc a, sub32_01b1_extMap_core_eq D1.disc b]; exact habEq
      have hqab := huniq (a.1, b.1) (Metric.ball_subset_closedBall ha) (Metric.ball_subset_closedBall hb) habE
      have hpair : (a.1, b.1) = (x.1, y.1) := hqab.trans hq₀_eq.symm
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hpair)) (Subtype.ext (congrArg Prod.snd hpair))
    choose U hU_open hpU hU_iso using hiso
    obtain ⟨t, ht_cov⟩ := hSdp_cpt.elim_finite_subcover (fun p : S_dp => U p) (fun p => hU_open p)
      (fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hpU ⟨p, hp⟩⟩)
    exact ((t.finite_toSet.image Subtype.val).subset fun p hp => by
      rcases mem_iUnion₂.mp (ht_cov hp) with ⟨b, hbt, hpb⟩
      exact ⟨b, hbt, (hU_iso b p ⟨hpb, hp⟩).symm⟩).subset hdp_sub
  have hD2_finDP : D2.disc.doublePoints.Finite := by
    obtain ⟨e_self, _⟩ := he_self2
    have : Finite {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D1.disc.core p.1 = D1.disc.core p.2} := hD1_finDP.to_subtype
    have : Finite D2.disc.doublePoints := Finite.of_equiv _ e_self
    exact Set.toFinite _
  have hD2_finPrev : ∀ j : Fin mP, {p : ClosedD2 × ClosedD2 | D2.disc.core p.1 = (E_prev j).disc.core p.2}.Finite := by
    intro j
    obtain ⟨hFin, _⟩ := sub32_01b1_quant_stab_left orient D2 (E_prev j)
      (fun u v h => ⟨(hD2_prev_cent j u v h).1.trans_le hR_le, (hD2_prev_cent j u v h).2⟩)
      (fun u v h => hD2_prev_tr j u v h) zero_lt_one
    exact hFin
  -- Pass (ii.5): Make `D2` transverse on `closedBall 0 r_hit` to `E_W l` on `closedBall 0 (1/2)`!
  have hD2_self_tr : ∀ x y : ClosedD2, x ≠ y → D2.disc.core x = D2.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D2.disc) (discCoreMap4D D2.disc) x.1 y.1 ≠ 0 := by
    intro x y hne hEq
    obtain ⟨e_self, he_self⟩ := he_self2
    dsimp only [D2, SmoothCap4D.collarShear] at hEq ⊢
    let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        (collarShearDisc D1.disc hr2_pos hr2_lt hR_le φ₂ hφ2_cd hφ2_supp hφ2_bd D1.bij_fderiv).core p.1 =
        (collarShearDisc D1.disc hr2_pos hr2_lt hR_le φ₂ hφ2_cd hφ2_supp hφ2_bd D1.bij_fderiv).core p.2} :=
      ⟨(x, y), ⟨hne, hEq⟩⟩
    let p := e_self.symm q
    have hs := he_self p
    have hq_eq : e_self p = q := e_self.apply_symm_apply q
    rw [hq_eq] at hs
    rw [hs]
    exact hD1_self_tr p.1.1 p.1.2 p.2.1 p.2.2
  obtain ⟨ε_mb2, hεmb20, hεmb2⟩ := hJointThresh D2 hD2_t.2.1 hD2_t.2.2.1 pair2 hD2_t.1
  choose _ ε_pr2 hεpr20 hεpr2 using fun j : Fin mP =>
    sub32_01b1_quant_stab_left orient D2 (E_prev j)
      (fun u v h => ⟨(hD2_prev_cent j u v h).1.trans_le hR_le, (hD2_prev_cent j u v h).2⟩)
      (fun u v h => hD2_prev_tr j u v h) zero_lt_one
  let ε_pr2_min : ℝ :=
    if hneP : (Finset.univ : Finset (Fin mP)).Nonempty then
      (Finset.univ : Finset (Fin mP)).inf' hneP ε_pr2
    else 1
  have hεpr2_min0 : 0 < ε_pr2_min := by
    dsimp only [ε_pr2_min]; split_ifs with hneP
    · exact (Finset.lt_inf'_iff hneP).mpr fun j _ => hεpr20 j
    · exact zero_lt_one
  let ε_w_bd : ℝ := min ε_mb2 ε_pr2_min
  obtain ⟨r_w0, hrw0_pos, hrw0_lt_half, φ_w, hφw_cd, hφw_supp, hφw_bd, hφw_lt,
      hD2w_finDP, hD2w_self_cent, hD2w_cl, hD2w_disjZ, hD2w_finW⟩ :=
    sub32_01b1_pass25_whitney_transv orient D2 hR_gt hR_le hrhit0 hrhit_lt
      hD2_finDP hD2_self_cent hD2_self_tr hCl_cl hD2_cl hZav_fin hD2_disjZ E_W
      (lt_min hεmb20 hεpr2_min0)
  let D2w : SmoothCap4D b := D2.collarShear hrw0_pos hrw0_lt_half (by norm_num : (1 / 2 : ℝ) ≤ 1) φ_w hφw_cd hφw_supp hφw_bd
  have hD2w_sub : Set.range D2w.disc.framing ⊆ Set.range D.disc.framing :=
    (collarShearDisc_range_subset D2.disc hrw0_pos hrw0_lt_half (by norm_num) φ_w hφw_cd hφw_supp hφw_bd D2.bij_fderiv).trans hD2_sub
  have hD2w_col : ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D2w.disc.framing p = D.disc.framing p := fun p hp =>
    (collarShearDisc_framing_eq_of_norm_ge D2.disc hrw0_pos hrw0_lt_half (by norm_num) φ_w hφw_cd hφw_supp hφw_bd D2.bij_fderiv
      (by linarith)).trans (hD2_col p hp)
  have hD2w_t := hεmb2 hrw0_pos hrw0_lt_half (by norm_num) φ_w hφw_cd hφw_supp hφw_bd
    (fun u => ⟨(hφw_lt u).1.trans_le (min_le_left _ _), (hφw_lt u).2.trans_le (min_le_left _ _)⟩)
  let pair2w := fun j => Classical.choice (hD2w_t.2.2.2 j)
  have hD2w_prev_all : ∀ j : Fin mP,
      (∀ x y : ClosedD2, D2w.disc.core x = (E_prev j).disc.core y →
        ‖x.1‖ < R ∧ ‖y.1‖ < 1 ∧
        IsManifoldTransverseAt 4 (discCoreMap4D D2w.disc) (discCoreMap4D (E_prev j).disc) x.1 y.1) ∧
      {p : ClosedD2 × ClosedD2 | D2w.disc.core p.1 = (E_prev j).disc.core p.2}.Finite := by
    intro j
    have hle : ε_w_bd ≤ ε_pr2 j := by
      have hneP : (Finset.univ : Finset (Fin mP)).Nonempty := ⟨j, Finset.mem_univ j⟩
      have h1 : ε_pr2_min ≤ ε_pr2 j := by
        dsimp only [ε_pr2_min]; split_ifs
        exact Finset.inf'_le (f := ε_pr2) (Finset.mem_univ j)
      exact (min_le_right _ _).trans h1
    obtain ⟨eP, heP⟩ := hεpr2 j hrw0_pos hrw0_lt_half (by norm_num) φ_w hφw_cd hφw_supp hφw_bd
      (fun u => ⟨(hφw_lt u).1.trans_le hle, (hφw_lt u).2.trans_le hle⟩)
    have hFinP : {p : ClosedD2 × ClosedD2 | D2w.disc.core p.1 = (E_prev j).disc.core p.2}.Finite := by
      have : Finite {p : ClosedD2 × ClosedD2 | D2.disc.core p.1 = (E_prev j).disc.core p.2} := (hD2_finPrev j).to_subtype
      have : Finite {p : ClosedD2 × ClosedD2 | D2w.disc.core p.1 = (E_prev j).disc.core p.2} := Finite.of_equiv _ eP
      exact Set.toFinite _
    refine ⟨fun x y hEq => ?_, hFinP⟩
    have hcent := hPrev_central_of_sub D2w hD2w_sub hD2w_col j x y hEq
    refine ⟨hcent.1, hcent.2, ?_⟩
    let q : {p : ClosedD2 × ClosedD2 | D2w.disc.core p.1 = (E_prev j).disc.core p.2} := ⟨(x, y), hEq⟩
    let p := eP.symm q
    have hs := (heP p).2.2; rw [eP.apply_symm_apply] at hs
    have hne0 : manifoldTransverseSign4D orient (discCoreMap4D D2w.disc) (discCoreMap4D (E_prev j).disc) x.1 y.1 ≠ 0 := by
      rw [hs]; exact hD2_prev_tr j p.1.1 p.1.2 p.2
    have hqEq : discCoreMap4D D2w.disc x.1 = discCoreMap4D (E_prev j).disc y.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hqEq).mp hne0
  -- Pass (iii): Finite induction eliminating every `DP(Dc) ∩ E_MB` bad hit via `sub32_single_hit_sard_shift`!
  let BadHits (Dc : SmoothCap4D b) : Set ClosedD2 :=
    {u : ClosedD2 | (∃ j : Fin mB, ∃ v : ClosedD2, Dc.disc.core u = (E_MB j).disc.core v) ∧
      ∃ u' : ClosedD2, u' ≠ u ∧ Dc.disc.core u' = Dc.disc.core u}
  have hPass3 : ∀ (N : ℕ) (Dc : SmoothCap4D b),
      Set.range Dc.disc.framing ⊆ Set.range D.disc.framing →
      (∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → Dc.disc.framing p = D.disc.framing p) →
      Dc.disc.doublePoints.Finite →
      (∀ x y : ClosedD2, x ≠ y → Dc.disc.core x = Dc.disc.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R) →
      (∀ (j : Fin mP) (x y : ClosedD2), Dc.disc.core x = (E_prev j).disc.core y →
        ‖x.1‖ < R ∧ ‖y.1‖ < 1 ∧
        IsManifoldTransverseAt 4 (discCoreMap4D Dc.disc) (discCoreMap4D (E_prev j).disc) x.1 y.1) →
      (∀ j : Fin mP, {p : ClosedD2 × ClosedD2 | Dc.disc.core p.1 = (E_prev j).disc.core p.2}.Finite) →
      (∀ x : ClosedD2, ‖x.1‖ < R → Dc.disc.core x ∉ ClosedAvoid) →
      (∀ x : ClosedD2, ‖x.1‖ ≤ r_hit → Dc.disc.core x ∉ BdyAvoid) →
      Disjoint (Set.range Dc.disc.core) Z_avoid →
      (∀ (j : Fin mB) (u v : ClosedD2), Dc.disc.core u = (E_MB j).disc.core v → ‖u.1‖ < r_hit ∧ ‖v.1‖ < 1 / 2) →
      (∀ (j : Fin mB) (u v : ClosedD2), Dc.disc.core u = (E_MB j).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D Dc.disc) (discCoreMap4D (E_MB j).disc) u.1 v.1) →
      (∀ j : Fin mB, SwarmV5.SwarmFilledPairing r η_pair Z_obs Dc.disc.core (E_MB j).disc.core
        {p : ClosedD2 × ClosedD2 | Dc.disc.core p.1 = (E_MB j).disc.core p.2}
        (fun p => manifoldTransverseSign4D orient (discCoreMap4D Dc.disc) (discCoreMap4D (E_MB j).disc) p.1.1 p.2.1)) →
      (∀ l : Fin mW, {u : ClosedD2 | ‖u.1‖ ≤ r_hit ∧
        Dc.disc.core u ∈ (E_W l).core '' {v : ClosedD2 | ‖v.1‖ ≤ 1 / 2}}.Finite) →
      ∀ (hBad_fin : (BadHits Dc).Finite), hBad_fin.toFinset.card ≤ N →
      ∃ D' : SmoothCap4D b,
        Set.range D'.disc.framing ⊆ Set.range D.disc.framing ∧
        (∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → D'.disc.framing p = D.disc.framing p) ∧
        D'.disc.doublePoints.Finite ∧
        (∀ x y : ClosedD2, x ≠ y → D'.disc.core x = D'.disc.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R) ∧
        (∀ (j : Fin mP) (x y : ClosedD2), D'.disc.core x = (E_prev j).disc.core y →
          ‖x.1‖ < R ∧ ‖y.1‖ < 1 ∧
          IsManifoldTransverseAt 4 (discCoreMap4D D'.disc) (discCoreMap4D (E_prev j).disc) x.1 y.1) ∧
        (∀ j : Fin mP, {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = (E_prev j).disc.core p.2}.Finite) ∧
        (∀ x : ClosedD2, ‖x.1‖ < R → D'.disc.core x ∉ ClosedAvoid) ∧
        (∀ x : ClosedD2, ‖x.1‖ ≤ r_hit → D'.disc.core x ∉ BdyAvoid) ∧
        Disjoint (Set.range D'.disc.core) Z_avoid ∧
        (∀ (j : Fin mB) (u v : ClosedD2), D'.disc.core u = (E_MB j).disc.core v → ‖u.1‖ < r_hit ∧ ‖v.1‖ < 1 / 2) ∧
        (∀ (j : Fin mB) (u v : ClosedD2), D'.disc.core u = (E_MB j).disc.core v →
          IsManifoldTransverseAt 4 (discCoreMap4D D'.disc) (discCoreMap4D (E_MB j).disc) u.1 v.1) ∧
        (∀ j : Fin mB, Nonempty (SwarmV5.SwarmFilledPairing r η_pair Z_obs D'.disc.core (E_MB j).disc.core
          {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = (E_MB j).disc.core p.2}
          (fun p => manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D (E_MB j).disc) p.1.1 p.2.1))) ∧
        (∀ (j : Fin mB) (u v : ClosedD2), D'.disc.core u = (E_MB j).disc.core v →
          ∀ u' : ClosedD2, D'.disc.core u' = D'.disc.core u → u' = u) ∧
        (∀ l : Fin mW, {u : ClosedD2 | ‖u.1‖ ≤ r_hit ∧
          D'.disc.core u ∈ (E_W l).core '' {v : ClosedD2 | ‖v.1‖ ≤ 1 / 2}}.Finite) := by
    intro N
    induction N with
    | zero =>
      intro Dc hsub hcol hfinDP hselfC hprev hprevF hcl hbdy hdisjZ hin htr hpair hfinW hBad_fin hcard
      have hemp : hBad_fin.toFinset = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      refine ⟨Dc, hsub, hcol, hfinDP, hselfC, hprev, hprevF, hcl, hbdy, hdisjZ, hin, htr,
        fun j => ⟨hpair j⟩, fun j u v hEq u' hu' => ?_, hfinW⟩
      by_contra hne
      have hu_mem : u ∈ hBad_fin.toFinset := hBad_fin.mem_toFinset.mpr ⟨⟨j, v, hEq⟩, u', hne, hu'⟩
      rw [hemp] at hu_mem; exact Finset.notMem_empty u hu_mem
    | succ N ih =>
      intro Dc hsub hcol hfinDP hselfC hprev hprevF hcl hbdy hdisjZ hin htr hpair hfinW hBad_fin hcard
      by_cases hne : hBad_fin.toFinset.Nonempty
      · obtain ⟨u₀, hu₀_fs⟩ := hne
        have hu₀_bad : u₀ ∈ BadHits Dc := hBad_fin.mem_toFinset.mp hu₀_fs
        obtain ⟨⟨j₀, v₀, hMeet₀⟩, _, _, _⟩ := hu₀_bad
        have hu₀_half : ‖u₀.1‖ < 1 / 2 := (hin j₀ u₀ v₀ hMeet₀).1.trans hrhit_lt
        have hv₀_half : ‖v₀.1‖ < 1 / 2 := (hin j₀ u₀ v₀ hMeet₀).2
        have hTr₀ : manifoldTransverseSign4D orient (discCoreMap4D Dc.disc) (discCoreMap4D (E_MB j₀).disc) u₀.1 v₀.1 ≠ 0 :=
          (manifoldTransverseSign4D_ne_zero_iff_transverse orient
            (by simpa [discCoreMap4D_eq_core] using hMeet₀)).mpr (htr j₀ u₀ v₀ hMeet₀)
        -- Collect all OTHER `E_MB` hit domains `OtherU` and images `OtherImg`!
        let AllMB_U : Set ClosedD2 :=
          ⋃ j : Fin mB, Prod.fst '' {p : ClosedD2 × ClosedD2 | Dc.disc.core p.1 = (E_MB j).disc.core p.2}
        have hAllU_fin : AllMB_U.Finite :=
          Set.finite_iUnion fun j => (hpair j).finite.image Prod.fst
        let OtherU : Set (Euc 2) := (Subtype.val '' AllMB_U) \ {u₀.1}
        have hOtherU_fin : OtherU.Finite := (hAllU_fin.image _).sdiff
        let OtherImg : Set M := (Dc.disc.core '' AllMB_U) \ {Dc.disc.core u₀}
        have hOtherImg_fin : OtherImg.Finite := (hAllU_fin.image _).sdiff
        -- `ρ_max > 0` keeping `closedBall u₀ (2 * ρ_max)` clear of `OtherU`, `OtherImg`, and `E_MB j` (`j ≠ j₀`)!
        have hρ_u : ∃ d > 0, ∀ u ∈ OtherU, 4 * d < ‖u - u₀.1‖ := by
          let s := hOtherU_fin.toFinset
          by_cases hs : s.Nonempty
          · let m := s.inf' hs fun a => ‖a - u₀.1‖
            have hm : 0 < m := (Finset.lt_inf'_iff hs).mpr fun a ha =>
              norm_pos_iff.mpr (sub_ne_zero.mpr ((hOtherU_fin.mem_toFinset.mp ha).2))
            refine ⟨m / 5, by positivity, fun u hu => ?_⟩
            have hle : m ≤ ‖u - u₀.1‖ := Finset.inf'_le (f := fun a => ‖a - u₀.1‖) (hOtherU_fin.mem_toFinset.mpr hu)
            linarith
          · exact ⟨1 / 8, by norm_num, fun u hu => False.elim (hs ⟨u, hOtherU_fin.mem_toFinset.mpr hu⟩)⟩
        obtain ⟨d_u, hdu0, hdu⟩ := hρ_u
        let K_W : Set M := ⋃ l : Fin mW, Set.range (E_W l).core
        let K_for : Set M := OtherImg ∪ (⋃ j : {j : Fin mB // j ≠ j₀}, Set.range (E_MB j.1).disc.core) ∪ K_W
        have hKfor_cl : IsClosed K_for :=
          (hOtherImg_fin.isClosed.union (isClosed_iUnion_of_finite fun j : {j : Fin mB // j ≠ j₀} =>
            (isCompact_range (E_MB j.1).disc.core.continuous).isClosed)).union
            (isClosed_iUnion_of_finite fun l : Fin mW => (isCompact_range (E_W l).core.continuous).isClosed)
        have hu₀_not_Kfor : Dc.disc.core u₀ ∉ K_for := by
          rintro ((hO | hE) | hW)
          · exact hO.2 rfl
          · rcases Set.mem_iUnion.mp hE with ⟨⟨j, hjj₀⟩, v, hv⟩
            have hZmem : (E_MB j₀).disc.core v₀ ∈ Z_avoid :=
              hMB_cross_sub_Z j₀ j hjj₀.symm v₀ v (hMeet₀.symm.trans hv.symm)
            exact Set.disjoint_left.mp hdisjZ ⟨u₀, rfl⟩ (hMeet₀ ▸ hZmem)
          · rcases Set.mem_iUnion.mp hW with ⟨l, hl⟩
            exact Set.disjoint_left.mp (hW_disj_MB l j₀) hl ⟨v₀, hMeet₀.symm⟩
        obtain ⟨d_for, hdfor0, hdfor⟩ :=
          Metric.isOpen_iff.mp (hKfor_cl.isOpen_compl.preimage Dc.disc.core.continuous) u₀ hu₀_not_Kfor
        let ρ_max : ℝ := min (min d_u (d_for / 4)) ((1 / 2 - ‖u₀.1‖) / 4)
        have hρmax0 : 0 < ρ_max := lt_min (lt_min hdu0 (by positivity)) (by linarith)
        -- Compact `C_ball := {u : ClosedD2 | ‖u.1 - u₀.1‖ ≤ ρ_max}` avoids `K_for`!
        let C_ball : Set ClosedD2 := {u : ClosedD2 | ‖u.1 - u₀.1‖ ≤ ρ_max}
        have hCball_cpt : IsCompact C_ball :=
          (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).isCompact
        have : CompactSpace C_ball := isCompact_iff_compactSpace.mp hCball_cpt
        obtain ⟨ε_for, hεfor0, hεfor⟩ := sub32_01b1_compact_closed_avoid (A := C_ball)
          (F := fun q : C_ball × Euc 2 => Dc.disc.extMap (euc2ProdToEuc4 (q.1.1.1, q.2)))
          (Dc.disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
            ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)))
          hKfor_cl (fun a => by
            rw [sub32_01b1_extMap_core_eq Dc.disc a.1]
            have ha_le : ‖a.1.1 - u₀.1‖ ≤ ρ_max := a.2
            have hlt : dist a.1 u₀ < d_for := by
              rw [Subtype.dist_eq, dist_eq_norm]
              have : ρ_max ≤ d_for / 4 := (min_le_left _ _).trans (min_le_right _ _)
              linarith
            exact hdfor hlt)
        -- Joint thresholds for `E_MB` pairing transfers + `BdyAvoid` + `E_prev` stability!
        obtain ⟨ε_mb, hεmb0, hεmb⟩ := hJointThresh Dc hin htr hpair hbdy
        choose _ ε_pr hεpr0 hεpr using fun j : Fin mP =>
          sub32_01b1_quant_stab_left orient Dc (E_prev j)
            (fun u v h => ⟨(hprev j u v h).1.trans_le hR_le, (hprev j u v h).2.1⟩)
            (fun u v h => (manifoldTransverseSign4D_ne_zero_iff_transverse orient
              (by simpa [discCoreMap4D_eq_core] using h)).mpr (hprev j u v h).2.2)
            zero_lt_one
        let ε_prev_min : ℝ :=
          if hneP : (Finset.univ : Finset (Fin mP)).Nonempty then
            (Finset.univ : Finset (Fin mP)).inf' hneP ε_pr
          else 1
        have hεpr_min0 : 0 < ε_prev_min := by
          dsimp only [ε_prev_min]; split_ifs with hneP
          · exact (Finset.lt_inf'_iff hneP).mpr fun j _ => hεpr0 j
          · exact zero_lt_one
        -- Stability for `E_MB j₀` at `δ_hit = ρ_max / 2`!
        obtain ⟨_, ε_st0, hεst00, hst0⟩ :=
          sub32_01b1_quant_stab_left orient Dc (E_MB j₀)
            (fun u v h => ⟨(hin j₀ u v h).1.trans (by linarith), (hin j₀ u v h).2.trans (by norm_num)⟩)
            (fun u v h => (manifoldTransverseSign4D_ne_zero_iff_transverse orient
              (by simpa [discCoreMap4D_eq_core] using h)).mpr (htr j₀ u v h))
            (half_pos hρmax0)
        -- Call `sub32_single_hit_sard_shift`!
        let ε_c1 : ℝ := min (min ε_for ε_mb) (min ε_prev_min ε_st0)
        have hεc10 : 0 < ε_c1 := lt_min (lt_min hεfor0 hεmb0) (lt_min hεpr_min0 hεst00)
        let Z_bad : Set M := Z_avoid ∪ {Dc.disc.core u₀}
        have hZbad_fin : Z_bad.Finite := hZav_fin.union (Set.finite_singleton _)
        let OuterDc : Set M := Dc.disc.core '' {a : ClosedD2 | R ≤ ‖a.1‖}
        have hOuterDc_cl : IsClosed OuterDc :=
          ((isClosed_le continuous_const continuous_subtype_val.norm).isCompact.image Dc.disc.core.continuous).isClosed
        let Cl_all : Set M := ClosedAvoid ∪ Z_avoid ∪ OuterDc
        have hClall_cl : IsClosed Cl_all := (hCl_cl.union hZav_fin.isClosed).union hOuterDc_cl
        have hClall_av : ∀ x : ClosedD2, ‖x.1‖ < 1 / 2 → Dc.disc.core x ∉ Cl_all := by
          intro x hx hmem
          rcases hmem with (h1 | h2) | ⟨a, haR, haEq⟩
          · exact hcl x (by linarith) h1
          · exact Set.disjoint_left.mp hdisjZ ⟨x, rfl⟩ h2
          · have haR' : R ≤ ‖a.1‖ := haR
            have hax_ne : a ≠ x := fun h => by subst h; linarith
            exact not_lt_of_ge haR' (hselfC a x hax_ne haEq).1
        obtain ⟨r₀, ρ, hr₀_pos, hr₀_lt, φ, hφ_cd, hφ_supp, hφ_bd, hρ0, hρ_le_max, hφ_out, hφ_c1,
            hDP'_fin, hClall', _, hcl_ne_u0, u₁, v₁, hu₁_ball, _, hMeet₁, _, hu₁_noDP⟩ :=
          sub32_single_hit_sard_shift orient Dc (E_MB j₀) hfinDP hu₀_half hv₀_half hMeet₀ hTr₀
            (hpair j₀).finite hZbad_fin hClall_cl hClall_av hρmax0 hεc10
        let Dc' : SmoothCap4D b := Dc.collarShear hr₀_pos hr₀_lt (by norm_num : (1 / 2 : ℝ) ≤ 1) φ hφ_cd hφ_supp hφ_bd
        have hDc'_core : ∀ x : ClosedD2, Dc'.disc.core x = Dc.disc.extMap (euc2ProdToEuc4 (x.1, φ x.1)) :=
          fun x => collarShearDisc_core_eq Dc.disc hr₀_pos hr₀_lt (by norm_num) φ hφ_cd hφ_supp hφ_bd Dc.bij_fderiv x
        have hDc'_eq_out : ∀ x : ClosedD2, ρ ≤ ‖x.1 - u₀.1‖ → Dc'.disc.core x = Dc.disc.core x := fun x hx => by
          rw [hDc'_core x, hφ_out x.1 hx, sub32_01b1_extMap_core_eq Dc.disc x]
        have hDc'_eq_half : ∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → Dc'.disc.framing p = Dc.disc.framing p :=
          fun p hp => collarShearDisc_framing_eq_of_norm_ge Dc.disc hr₀_pos hr₀_lt (by norm_num) φ hφ_cd hφ_supp hφ_bd Dc.bij_fderiv hp
        have hDc'_sub : Set.range Dc'.disc.framing ⊆ Set.range D.disc.framing :=
          (collarShearDisc_range_subset Dc.disc hr₀_pos hr₀_lt (by norm_num) φ hφ_cd hφ_supp hφ_bd Dc.bij_fderiv).trans hsub
        have hDc'_col : ∀ p : StandardHandle, R ≤ ‖(p.1 : Euc 2)‖ → Dc'.disc.framing p = D.disc.framing p := fun p hp =>
          (hDc'_eq_half p (by linarith)).trans (hcol p hp)
        have hDc'_selfC : ∀ x y : ClosedD2, x ≠ y → Dc'.disc.core x = Dc'.disc.core y → ‖x.1‖ < R ∧ ‖y.1‖ < R := by
          have h1 : ∀ a b : ClosedD2, a ≠ b → Dc'.disc.core a = Dc'.disc.core b → ‖a.1‖ < R := by
            intro a b hab hE
            by_contra hge; push Not at hge
            have ha_eq : Dc'.disc.core a = Dc.disc.core a := hDc'_eq_half (a, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩) (by linarith)
            by_cases hb_ge : 1 / 2 ≤ ‖b.1‖
            · have hb_eq : Dc'.disc.core b = Dc.disc.core b := hDc'_eq_half (b, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩) hb_ge
              exact not_lt_of_ge hge (hselfC a b hab (ha_eq.symm.trans (hE.trans hb_eq))).1
            · exact hClall' b (not_le.mp hb_ge) (Or.inr ⟨a, hge, ha_eq.symm.trans hE⟩)
          exact fun x y hxy hEq => ⟨h1 x y hxy hEq, h1 y x hxy.symm hEq.symm⟩
        -- Extract all preserved invariants for `Dc'`!
        have hφ_mb : ∀ u : Euc 2, ‖φ u‖ < ε_mb ∧ ‖fderiv ℝ φ u‖ < ε_mb := fun u =>
          ⟨(hφ_c1 u).1.trans_le ((min_le_left _ _).trans (min_le_right _ _)),
           (hφ_c1 u).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
        have hDc'_mb := hεmb hr₀_pos hr₀_lt (by norm_num) φ hφ_cd hφ_supp hφ_bd hφ_mb
        let pair' := fun j => Classical.choice (hDc'_mb.2.2.2 j)
        have hDc'_cl : ∀ x : ClosedD2, ‖x.1‖ < R → Dc'.disc.core x ∉ ClosedAvoid := fun x hx => by
          by_cases hx_half : ‖x.1‖ < 1 / 2
          · exact fun hm => hClall' x hx_half (Or.inl (Or.inl hm))
          · have hEq : Dc'.disc.core x = Dc.disc.core x :=
              hDc'_eq_half (x, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩) (not_lt.mp hx_half)
            rw [hEq]; exact hcl x hx
        have hDc'_disjZ : Disjoint (Set.range Dc'.disc.core) Z_avoid := by
          rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hZ
          by_cases hx_half : ‖x.1‖ < 1 / 2
          · exact hClall' x hx_half (Or.inl (Or.inr hZ))
          · have hEq : Dc'.disc.core x = Dc.disc.core x :=
              hDc'_eq_half (x, ⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩) (not_lt.mp hx_half)
            rw [hEq] at hZ
            exact Set.disjoint_left.mp hdisjZ ⟨x, rfl⟩ hZ
        have hDc'_prev_all : ∀ j : Fin mP,
            (∀ x y : ClosedD2, Dc'.disc.core x = (E_prev j).disc.core y →
              ‖x.1‖ < R ∧ ‖y.1‖ < 1 ∧
              IsManifoldTransverseAt 4 (discCoreMap4D Dc'.disc) (discCoreMap4D (E_prev j).disc) x.1 y.1) ∧
            {p : ClosedD2 × ClosedD2 | Dc'.disc.core p.1 = (E_prev j).disc.core p.2}.Finite := by
          intro j
          have hle : ε_c1 ≤ ε_pr j := by
            have hneP : (Finset.univ : Finset (Fin mP)).Nonempty := ⟨j, Finset.mem_univ j⟩
            have h1 : ε_prev_min ≤ ε_pr j := by
              dsimp only [ε_prev_min]; split_ifs
              exact Finset.inf'_le (f := ε_pr) (Finset.mem_univ j)
            exact ((min_le_right _ _).trans (min_le_left _ _)).trans h1
          obtain ⟨eP, heP⟩ := hεpr j hr₀_pos hr₀_lt (by norm_num) φ hφ_cd hφ_supp hφ_bd
            (fun u => ⟨(hφ_c1 u).1.trans_le hle, (hφ_c1 u).2.trans_le hle⟩)
          have hFinP : {p : ClosedD2 × ClosedD2 | Dc'.disc.core p.1 = (E_prev j).disc.core p.2}.Finite := by
            have : Finite {p : ClosedD2 × ClosedD2 | Dc.disc.core p.1 = (E_prev j).disc.core p.2} := (hprevF j).to_subtype
            have : Finite {p : ClosedD2 × ClosedD2 | Dc'.disc.core p.1 = (E_prev j).disc.core p.2} := Finite.of_equiv _ eP
            exact Set.toFinite _
          refine ⟨fun x y hEq => ?_, hFinP⟩
          have hcent := hPrev_central_of_sub Dc' hDc'_sub hDc'_col j x y hEq
          refine ⟨hcent.1, hcent.2, ?_⟩
          let q : {p : ClosedD2 × ClosedD2 | Dc'.disc.core p.1 = (E_prev j).disc.core p.2} := ⟨(x, y), hEq⟩
          let p := eP.symm q
          have hs := (heP p).2.2; rw [eP.apply_symm_apply] at hs
          have hne0 : manifoldTransverseSign4D orient (discCoreMap4D Dc'.disc) (discCoreMap4D (E_prev j).disc) x.1 y.1 ≠ 0 := by
            rw [hs]
            have hpEq : discCoreMap4D Dc.disc p.1.1.1 = discCoreMap4D (E_prev j).disc p.1.2.1 := by
              rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact p.2
            exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hpEq).mpr (hprev j p.1.1 p.1.2 p.2).2.2
          have hqEq : discCoreMap4D Dc'.disc x.1 = discCoreMap4D (E_prev j).disc y.1 := by
            rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
          exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hqEq).mp hne0
        -- Key cardinality drop: `BadHits Dc' ⊆ BadHits Dc \ {u₀}`!
        have hCball_avoid_Kfor : ∀ u : ClosedD2, ‖u.1 - u₀.1‖ ≤ ρ → Dc'.disc.core u ∉ K_for := fun u hu => by
          rw [hDc'_core u]
          exact hεfor ⟨u, hu.trans hρ_le_max⟩ (φ u.1)
            ((hφ_c1 u.1).1.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
        have hBad'_fin : (BadHits Dc').Finite :=
          (Set.finite_iUnion fun j : Fin mB => (pair' j).finite.image Prod.fst).subset fun u hu => by
            rcases hu.1 with ⟨j, v, hEq⟩; exact Set.mem_iUnion.mpr ⟨j, (u, v), hEq, rfl⟩
        -- Track hits of `Dc'` with `E_MB j₀` using `hst0`: inside `closedBall u₀ ρ`, the ONLY hit is `(u₁, v₁)`!
        obtain ⟨e0, he0⟩ := hst0 hr₀_pos hr₀_lt (by norm_num) φ hφ_cd hφ_supp hφ_bd
          (fun u => ⟨(hφ_c1 u).1.trans_le ((min_le_right _ _).trans (min_le_right _ _)),
                     (hφ_c1 u).2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩)
        have hu1_uniq_in_ball : ∀ u v : ClosedD2, ‖u.1 - u₀.1‖ ≤ ρ → Dc'.disc.core u = (E_MB j₀).disc.core v → u = u₁ := by
          intro u v hu hEq
          let q : {p : ClosedD2 × ClosedD2 | Dc'.disc.core p.1 = (E_MB j₀).disc.core p.2} := ⟨(u, v), hEq⟩
          let q1 : {p : ClosedD2 × ClosedD2 | Dc'.disc.core p.1 = (E_MB j₀).disc.core p.2} := ⟨(u₁, v₁), hMeet₁⟩
          let p := e0.symm q
          let p1 := e0.symm q1
          have hp_cl := (he0 p).1; rw [e0.apply_symm_apply] at hp_cl
          have hp1_cl := (he0 p1).1; rw [e0.apply_symm_apply] at hp1_cl
          have hp_eq_u0 : p.1.1 = u₀ := by
            by_contra hne
            have hmemO : p.1.1.1 ∈ OtherU :=
              ⟨⟨p.1.1, Set.mem_iUnion.mpr ⟨j₀, p.1, p.2, rfl⟩, rfl⟩, fun h => hne (Subtype.ext h)⟩
            have hgt := hdu p.1.1.1 hmemO
            have htri := norm_add_le (p.1.1.1 - u.1) (u.1 - u₀.1)
            simp only [sub_add_sub_cancel] at htri
            have hrev : ‖p.1.1.1 - u.1‖ = ‖u.1 - p.1.1.1‖ := norm_sub_rev _ _
            have hle_du : ρ_max ≤ d_u := (min_le_left _ _).trans (min_le_left _ _)
            linarith [hp_cl, hu, hρ_le_max, hle_du]
          have hp1_eq_u0 : p1.1.1 = u₀ := by
            by_contra hne
            have hmemO : p1.1.1.1 ∈ OtherU :=
              ⟨⟨p1.1.1, Set.mem_iUnion.mpr ⟨j₀, p1.1, p1.2, rfl⟩, rfl⟩, fun h => hne (Subtype.ext h)⟩
            have hgt := hdu p1.1.1.1 hmemO
            have htri := norm_add_le (p1.1.1.1 - u₁.1) (u₁.1 - u₀.1)
            simp only [sub_add_sub_cancel] at htri
            have hrev : ‖p1.1.1.1 - u₁.1‖ = ‖u₁.1 - p1.1.1.1‖ := norm_sub_rev _ _
            have hu1_le : ‖u₁.1 - u₀.1‖ < ρ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hu₁_ball
            have hle_du : ρ_max ≤ d_u := (min_le_left _ _).trans (min_le_left _ _)
            linarith [hp1_cl, hu1_le, hρ_le_max, hle_du]
          -- Wait: `E_MB j₀` has no self-DP at `Dc.core u₀` because `Dc` avoids `Z_avoid`? We only know `p.1.2 = p1.1.2` if `v₀` is unique — check!
          -- Better: by `hMeet₁` and `hEq`, `p.2` says `Dc.core u₀ = E_MB j₀ p.1.2`, and `p1.2` says `Dc.core u₀ = E_MB j₀ p1.1.2`.
          -- Wait: `Z_avoid` contains `DP(E_MB j₀)`? We didn't assume `DP(E_MB j₀) ⊆ Z_avoid` in `sub32_single_topCap_clean_step`, so let's add that 1-line hypothesis!
          have hp_eq_p1 : p = p1 := by
            apply Subtype.ext; apply Prod.ext
            · exact hp_eq_u0.trans hp1_eq_u0.symm
            · have hEqV : (E_MB j₀).disc.core p.1.2 = (E_MB j₀).disc.core p1.1.2 := by
                rw [← p.2, ← p1.2, hp_eq_u0, hp1_eq_u0]
              by_contra hvne
              exact Set.disjoint_left.mp hdisjZ ⟨u₀, rfl⟩
                (by rw [← hp_eq_u0, p.2]; exact hMB_dp_sub_Z j₀ p.1.2 p1.1.2 hvne hEqV)
          have hq_eq : q = q1 := by
            have := congrArg e0 hp_eq_p1
            rwa [e0.apply_symm_apply, e0.apply_symm_apply] at this
          exact congrArg (fun a => a.1.1) hq_eq
        have hBad'_sub : BadHits Dc' ⊆ BadHits Dc \ {u₀} := by
          rintro u ⟨⟨j, v, hEq⟩, u', hu'ne, hu'Eq⟩
          by_cases hu_in : ‖u.1 - u₀.1‖ ≤ ρ
          · by_cases hjj0 : j = j₀
            · subst hjj0
              have hu1 := hu1_uniq_in_ball u v hu_in hEq
              subst hu1
              exact False.elim (hu'ne (hu₁_noDP u' hu'Eq))
            · exact False.elim (hCball_avoid_Kfor u hu_in
                (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hjj0⟩, v, hEq.symm⟩))))
          · push Not at hu_in
            have hDc'_u : Dc'.disc.core u = Dc.disc.core u := hDc'_eq_out u hu_in.le
            have hu_ne_u0 : u ≠ u₀ := fun h => by subst h; simp only [sub_self, norm_zero] at hu_in; linarith
            refine ⟨⟨⟨j, v, hDc'_u.symm.trans hEq⟩, ?_⟩, hu_ne_u0⟩
            by_cases hu'_in : ‖u'.1 - u₀.1‖ ≤ ρ
            · exfalso
              have hEq' : Dc'.disc.core u' = Dc.disc.core u := hu'Eq.trans hDc'_u
              by_cases himg : Dc.disc.core u = Dc.disc.core u₀
              · exact hcl_ne_u0 (Or.inr rfl) u' (Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])) (hEq'.trans himg)
              · exact hCball_avoid_Kfor u' hu'_in
                  (Or.inl (Or.inl ⟨⟨u, Set.mem_iUnion.mpr ⟨j, (u, v), hDc'_u.symm.trans hEq, rfl⟩, hEq'.symm⟩,
                    by change Dc'.disc.core u' ≠ Dc.disc.core u₀; rw [hEq']; exact himg⟩))
            · push Not at hu'_in
              exact ⟨u', hu'ne, (hDc'_eq_out u' hu'_in.le).symm.trans (hu'Eq.trans hDc'_u)⟩
        have hfinW' : ∀ l : Fin mW, {u : ClosedD2 | ‖u.1‖ ≤ r_hit ∧
            Dc'.disc.core u ∈ (E_W l).core '' {v : ClosedD2 | ‖v.1‖ ≤ 1 / 2}}.Finite := fun l => by
          refine (hfinW l).subset ?_
          rintro u ⟨hu_le, v, hv_le, hEq⟩
          by_cases hu_in : ‖u.1 - u₀.1‖ ≤ ρ
          · exact False.elim (hCball_avoid_Kfor u hu_in (Or.inr (Set.mem_iUnion.mpr ⟨l, v, hEq⟩)))
          · push Not at hu_in
            exact ⟨hu_le, v, hv_le, hEq.trans (hDc'_eq_out u hu_in.le)⟩
        have hcard' : hBad'_fin.toFinset.card ≤ N := by
          have hsub_fs : hBad'_fin.toFinset ⊆ hBad_fin.toFinset.erase u₀ := by
            intro u hu
            have h1 := hBad'_sub (hBad'_fin.mem_toFinset.mp hu)
            exact Finset.mem_erase.mpr ⟨h1.2, hBad_fin.mem_toFinset.mpr h1.1⟩
          have h1 := Finset.card_le_card hsub_fs
          rw [Finset.card_erase_of_mem hu₀_fs] at h1
          omega
        exact ih Dc' hDc'_sub hDc'_col hDP'_fin hDc'_selfC (fun j => (hDc'_prev_all j).1)
          (fun j => (hDc'_prev_all j).2) hDc'_cl hDc'_mb.1 hDc'_disjZ hDc'_mb.2.1 hDc'_mb.2.2.1
          pair' hfinW' hBad'_fin hcard'
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨Dc, hsub, hcol, hfinDP, hselfC, hprev, hprevF, hcl, hbdy, hdisjZ, hin, htr,
          fun j => ⟨hpair j⟩, fun j u v hEq u' hu' => ?_, hfinW⟩
        by_contra hne'
        have hu_mem : u ∈ hBad_fin.toFinset := hBad_fin.mem_toFinset.mpr ⟨⟨j, v, hEq⟩, u', hne', hu'⟩
        rw [hne] at hu_mem; exact Finset.notMem_empty u hu_mem
  have hBad2w_fin : (BadHits D2w).Finite :=
    (Set.finite_iUnion fun j : Fin mB => (pair2w j).finite.image Prod.fst).subset fun u hu => by
      rcases hu.1 with ⟨j, v, hEq⟩; exact Set.mem_iUnion.mpr ⟨j, (u, v), hEq, rfl⟩
  exact hPass3 hBad2w_fin.toFinset.card D2w hD2w_sub hD2w_col hD2w_finDP hD2w_self_cent
    (fun j => (hD2w_prev_all j).1) (fun j => (hD2w_prev_all j).2)
    hD2w_cl hD2w_t.1 hD2w_disjZ hD2w_t.2.1 hD2w_t.2.2.1 pair2w hD2w_finW hBad2w_fin le_rfl

end C1PairTransferAndSingleStep

#print axioms sub32_thin_cap_avoid_closed
#print axioms sub32_cap_self_dp_outer_radius
#print axioms sub32_hasControlDiameter_thickening
#print axioms sub32_basisA_disj_basisB
#print axioms sub32_topCapBdry_pairwise_disjoint
#print axioms sub32_topCap_orig_disj_other_bdry
#print axioms sub32_lf_families
#print axioms sub32TopCapObs_isClosed
#print axioms sub32TopCapObs_orig_avoid
#print axioms sub32_c1_pair_transfer_threshold
#print axioms sub32_single_topCap_clean_step

end Poincare4DModern.Core
