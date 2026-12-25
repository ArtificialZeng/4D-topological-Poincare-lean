import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_GenPosHitPatches4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 4C-3b: General Position Against an Embedded Tower (`OAI_SwarmP1BDirect_Step2_GenPos4D`)

Combines `exists_rel_generic_immersion_2_4`, `p1bStep2_tower_cover_smooth`,
`p1bStep2_smoothCap_of_rel_core_matching_collar`, `p1bStep2_tower_hitPatchPack`, and
`p1bStep2_disc_eliminate_bad_self_dp_rel_collar` to prove `p1bStep2_cap_genPos_with_tower`:
perturbs any collar-matching `SmoothCap4D` into full general position (`P1BStep2GenericCap` +
`P1BStep2GoodTowerHits`) with respect to an embedded OAI `Tower` `T`, preserving:
- two-sided collar match to `raw` on `{d₁ < ‖u‖ < R₁}` and `hCol_reg` on `{‖u‖ ≤ R₁}`,
- ambient room `Ω_pert` and closed avoidance set `K_keep`,
- exact outer-annulus framing separation `range C'.disc.framing ∩ raw '' {1 ≤ ‖w‖ ≤ R_out} ⊆ range b'.map`
  (needed for `l = k` inner sub-cap restriction in `BodyClear4D`!).

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

open private cinfFramedDisc_of_global_smooth_l4 from Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D

section GenPos

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ### 1. Normal thinning with open-room containment & outer-annulus framing separation -/

/-- Normal thinning of `C₁ : SmoothCap4D b₁` by `scaleV4D ρ` (`0 < ρ ≤ 1`) keeping `discCoreMap4D`
and collar regularity on `{‖u‖ ≤ R₁}` identical, landing inside any open `Ω_safe ⊇ range C₁.disc.core`
and `O_bdy ⊇ C₁.disc.core '' S¹`, and guaranteeing
`range C_th.disc.framing ∩ raw '' {1 ≤ ‖w‖ ≤ R_out} ⊆ range b_th.map`! -/
private lemma p1bStep2_thin_smoothCap_room_and_outerAnnulus
    {K_obs : Set M} {b₁ : FramedDiskBoundary M K_obs} (C₁ : SmoothCap4D b₁)
    {raw : Euc2 → M} {r₂ R₁ R_out R₀ : ℝ}
    (hr₂_pos : 0 < r₂) (hr₂_lt1 : r₂ < 1) (hR₁_gt1 : 1 < R₁)
    (_hRout_ge1 : 1 ≤ R_out) (_hRout_lt : R_out < R₀) (_hR₁_lt : R₁ < R₀)
    (hRaw_cont : ContinuousOn raw {u : Euc2 | r₂ ≤ ‖u‖ ∧ ‖u‖ ≤ max R₁ R_out})
    (hRaw_inj : InjOn raw {u : Euc2 | r₂ ≤ ‖u‖ ∧ ‖u‖ ≤ max R₁ R_out})
    (hC₁_col : ∀ u : Euc2, r₂ ≤ ‖u‖ → ‖u‖ ≤ R₁ → C₁.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw u)
    (hC₁_bijR : ∀ u : Euc2, ‖u‖ ≤ R₁ →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (C₁.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C₁.disc.extMap)
        (euc2ProdToEuc4 (u, 0))))
    (hCore_disj_Aout : ∀ u : Euc2, ‖u‖ < 1 →
      discCoreMap4D C₁.disc u ∉ raw '' {w : Euc2 | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ R_out})
    {Ω_safe O_bdy : Set M} (hΩs_o : IsOpen Ω_safe) (hC₁_Ωs : range C₁.disc.core ⊆ Ω_safe)
    (hObdy_o : IsOpen O_bdy) (hCore_bdy : ∀ u : ClosedD2, ‖u.1‖ = 1 → C₁.disc.core u ∈ O_bdy) :
    ∃ (b_th : FramedDiskBoundary M K_obs) (C_th : SmoothCap4D b_th),
      range b_th.map ⊆ range b₁.map ∧
      range b_th.map ⊆ O_bdy ∧
      range C_th.disc.framing ⊆ range C₁.disc.framing ∧
      range C_th.disc.framing ⊆ Ω_safe ∧
      (∀ u : Euc2, discCoreMap4D C_th.disc u = discCoreMap4D C₁.disc u) ∧
      (∀ u : ClosedD2, C_th.disc.core u = C₁.disc.core u) ∧
      (∀ u : Euc2, ‖u‖ ≤ R₁ →
        Function.Bijective (fderiv ℝ (chartAt Euc4 (C_th.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C_th.disc.extMap)
          (euc2ProdToEuc4 (u, 0)))) ∧
      range C_th.disc.framing ∩ raw '' {w : Euc2 | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ R_out} ⊆ range b_th.map := by
  let A_out : Set M := raw '' {w : Euc2 | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ R_out}
  have hAout_cpt : IsCompact A_out :=
    (((isCompact_closedBall (0 : Euc2) R_out).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hw => mem_closedBall_zero_iff.mpr hw.2)).image_of_continuousOn
      (hRaw_cont.mono (by exact fun _ hw => ⟨hr₂_lt1.le.trans hw.1, hw.2.trans (le_max_right _ _)⟩)))
  let A_far : Set M := raw '' {w : Euc2 | R₁ ≤ ‖w‖ ∧ ‖w‖ ≤ R_out}
  have hAfar_cpt : IsCompact A_far :=
    (((isCompact_closedBall (0 : Euc2) R_out).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hw => mem_closedBall_zero_iff.mpr hw.2)).image_of_continuousOn
      (hRaw_cont.mono fun _ hw => ⟨(hr₂_lt1.trans hR₁_gt1).le.trans hw.1, hw.2.trans (le_max_right _ _)⟩))
  have hC₁_disj_Afar : Disjoint (range C₁.disc.core) A_far := by
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨w, ⟨hw1, hw2⟩, hwEq⟩
    by_cases hu1 : ‖u.1‖ < 1
    · exact hCore_disj_Aout u.1 hu1 ⟨w, ⟨hR₁_gt1.le.trans hw1, hw2⟩,
        hwEq.trans (discCoreMap4D_eq_core C₁.disc u).symm⟩
    · have hu_eq1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1)
      have h1 : raw u.1 = raw w := by
        rw [← hC₁_col u.1 (by linarith) (by linarith)]
        exact (discCoreMap4D_eq_core C₁.disc u).trans hwEq.symm
      have huw : u.1 = w := hRaw_inj ⟨by linarith, by linarith [le_max_left R₁ R_out]⟩
        ⟨by linarith, hw2.trans (le_max_right _ _)⟩ h1
      rw [← huw] at hw1; linarith
  -- 1. Open injectivity neighborhood `W_ann` around `K_ann := {r₂ ≤ ‖u‖ ≤ R₁} ×ˢ {0}`:
  let K_ann : Set Euc4 := euc2ProdToEuc4 '' ({u : Euc2 | r₂ ≤ ‖u‖ ∧ ‖u‖ ≤ R₁} ×ˢ {(0 : Euc2)})
  have hKann_cpt : IsCompact K_ann :=
    (((isCompact_closedBall (0 : Euc2) R₁).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hu => mem_closedBall_zero_iff.mpr hu.2)).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hKann_inj : InjOn C₁.disc.extMap K_ann := by
    rintro _ ⟨⟨u, w₁⟩, ⟨hu, hw₁⟩, rfl⟩ _ ⟨⟨v, w₂⟩, ⟨hv, hw₂⟩, rfl⟩ hEq
    have hw₁0 : w₁ = 0 := hw₁; have hw₂0 : w₂ = 0 := hw₂; subst hw₁0; subst hw₂0
    rw [hC₁_col u hu.1 hu.2, hC₁_col v hv.1 hv.2] at hEq
    have huv : u = v := hRaw_inj ⟨hu.1, hu.2.trans (le_max_left _ _)⟩ ⟨hv.1, hv.2.trans (le_max_left _ _)⟩ hEq
    rw [huv]
  have hKann_bij : ∀ z ∈ K_ann, Function.Bijective (fderiv ℝ (chartAt Euc4 (C₁.disc.extMap z) ∘ C₁.disc.extMap) z) := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0; exact hC₁_bijR u hu.2
  obtain ⟨U_reg, hUreg_o, hKann_U, _, hUreg_bij⟩ :=
    exists_open_bij_fderiv_of_compact_l4 isOpen_univ (subset_univ _) C₁.disc.contMDiff_extMap.contMDiffOn hKann_bij
  obtain ⟨W_ann, _, hWann_o, hKann_W, _, hInj_W, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn hUreg_o hKann_cpt hKann_U C₁.disc.contMDiff_extMap.contMDiffOn hUreg_bij hKann_inj
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := hKann_cpt.exists_thickening_subset_open hWann_o hKann_W
  -- 2. Open safety neighborhood `Ω_safe \ A_far` around `ClosedD2 ×ˢ {0}`:
  let K_D2 : Set Euc4 := euc2ProdToEuc4 '' (ClosedD2 ×ˢ {(0 : Euc2)})
  have hKD2_cpt : IsCompact K_D2 :=
    ((isCompact_closedBall (0 : Euc2) 1).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_sub⟩ := hKD2_cpt.exists_thickening_subset_open
    ((hΩs_o.sdiff hAfar_cpt.isClosed).preimage C₁.disc.contMDiff_extMap.continuous) (by
      rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
      change C₁.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ Ω_safe \ A_far
      have hcore : C₁.disc.extMap (euc2ProdToEuc4 (u, 0)) = C₁.disc.core ⟨u, hu⟩ := discCoreMap4D_eq_core C₁.disc ⟨u, hu⟩
      rw [hcore]; exact ⟨hC₁_Ωs (mem_range_self _), fun hf => disjoint_left.mp hC₁_disj_Afar (mem_range_self _) hf⟩)
  -- 3. `closedBall 0 r₂ ×ˢ {0}` avoids `A_out` and `sphere 0 1 ×ˢ {0}` maps into `O_bdy`:
  let K_in : Set Euc4 := euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc2) r₂ ×ˢ {(0 : Euc2)})
  have hKin_cpt : IsCompact K_in :=
    ((isCompact_closedBall (0 : Euc2) r₂).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  obtain ⟨ρ₃, hρ₃_pos, hρ₃_sub⟩ := hKin_cpt.exists_thickening_subset_open
    (hAout_cpt.isClosed.isOpen_compl.preimage C₁.disc.contMDiff_extMap.continuous) (by
      rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
      exact hCore_disj_Aout u ((mem_closedBall_zero_iff.mp hu).trans_lt hr₂_lt1))
  let K_S1 : Set Euc4 := euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)})
  have hKS1_cpt : IsCompact K_S1 :=
    ((isCompact_sphere (0 : Euc2) 1).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  obtain ⟨ρ₄, hρ₄_pos, hρ₄_sub⟩ := hKS1_cpt.exists_thickening_subset_open
    (hObdy_o.preimage C₁.disc.contMDiff_extMap.continuous) (by
      rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩; have hw0 : w = 0 := hw; subst hw0
      have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      have h1 := hCore_bdy ⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩ hu1
      rwa [← discCoreMap4D_eq_core C₁.disc] at h1)
  let ρ : ℝ := min 1 (min (ρ₁ / 2) (min (ρ₂ / 2) (min (ρ₃ / 2) (ρ₄ / 2))))
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (lt_min (half_pos hρ₁_pos) (lt_min (half_pos hρ₂_pos) (lt_min (half_pos hρ₃_pos) (half_pos hρ₄_pos))))
  have hρ_le1 : ρ ≤ 1 := min_le_left _ _
  have hρ_lt1 : ρ < ρ₁ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hρ₁_pos)
  have hρ_lt2 : ρ < ρ₂ := lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (half_lt_self hρ₂_pos)
  have hρ_lt3 : ρ < ρ₃ := lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) (half_lt_self hρ₃_pos)
  have hρ_lt4 : ρ < ρ₄ := lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) (half_lt_self hρ₄_pos)
  let Eρ : Euc4 → M := C₁.disc.extMap ∘ scaleV4D ρ
  have hEρ_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Eρ := C₁.disc.contMDiff_extMap.comp (contDiff_scaleV4D ρ).contMDiff
  let shrinkH (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨ρ • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
  have hsh_eq (p : StandardHandle) : scaleV4D ρ (handleToEuc4 p) = handleToEuc4 (shrinkH p) := by
    unfold scaleV4D handleToEuc4 shrinkH; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hEρ_eq_fr (p : StandardHandle) : Eρ (handleToEuc4 p) = C₁.disc.framing (shrinkH p) := by
    change C₁.disc.extMap (scaleV4D ρ (handleToEuc4 p)) = _; rw [hsh_eq p, C₁.disc.extMap_eq]
  have hscale_dist (u v : Euc2) (hv : ‖v‖ ≤ 1) :
      dist (scaleV4D ρ (euc2ProdToEuc4 (u, v))) (euc2ProdToEuc4 (u, 0)) ≤ ρ := by
    rw [dist_eq_norm]; unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h := norm_euc2ProdToEuc4_sub_le u (ρ • v) u 0
    rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρ_pos.le] at h; nlinarith
  have hEρ_bij_gen (z : Euc4) (h : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (C₁.disc.extMap (scaleV4D ρ z)) ∘ C₁.disc.extMap) (scaleV4D ρ z))) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Eρ z) ∘ Eρ) z) := by
    have hE_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (C₁.disc.extMap (scaleV4D ρ z)) ∘ C₁.disc.extMap) (scaleV4D ρ z) :=
      (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        C₁.disc.contMDiff_extMap.contMDiffAt
    have hch := ((contMDiffAt_iff_contDiffAt.mp hE_at).differentiableAt (by simp)).hasFDerivAt.comp
      z ((contDiff_scaleV4D ρ).differentiable (by simp) z).hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (C₁.disc.extMap (scaleV4D ρ z)) ∘ C₁.disc.extMap) ∘ scaleV4D ρ) z)
    rw [hch.fderiv]; exact h.comp (scaleV4D_bijective_fderiv hρ_pos.ne' z)
  have hEρ_bij (p : StandardHandle) := hEρ_bij_gen (handleToEuc4 p) (by rw [hsh_eq]; exact C₁.bij_fderiv (shrinkH p))
  have hEρ_sub : Eρ '' (handleToEuc4 '' (Set.univ : Set StandardHandle)) ⊆ range C₁.disc.framing := by
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; exact ⟨shrinkH p, (hEρ_eq_fr p).symm⟩
  have hBdy_inj : Injective (fun p : attachingRegion => Eρ (handleToEuc4 p.1)) := fun p q hEq => by
    have h1 : b₁.map ⟨shrinkH p.1, p.2⟩ = b₁.map ⟨shrinkH q.1, q.2⟩ := by
      rw [← C₁.disc.agrees_boundary, ← C₁.disc.agrees_boundary, ← hEρ_eq_fr, ← hEρ_eq_fr]; exact hEq
    have h2 : shrinkH p.1 = shrinkH q.1 := congrArg Subtype.val (b₁.isEmbedding.injective h1)
    have hp1 : p.1.1 = q.1.1 := by simpa [shrinkH] using congrArg Prod.fst h2
    have hp2 : ρ • p.1.2.1 = ρ • q.1.2.1 := by simpa [shrinkH] using congrArg (fun x : StandardHandle => x.2.1) h2
    exact Subtype.ext (Prod.ext hp1 (Subtype.ext (smul_right_injective Euc2 hρ_pos.ne' hp2)))
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  let b_th : FramedDiskBoundary M K_obs :=
    { map := fun p => Eρ (handleToEuc4 p.1)
      isEmbedding := ((hEρ_cd.continuous.comp
        (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding hBdy_inj).isEmbedding
      disjoint_obstacle := (C₁.disc.disjoint_K.mono_left hEρ_sub).mono_left (by
        rintro _ ⟨p, rfl⟩; exact ⟨handleToEuc4 p.1, ⟨p.1, mem_univ _, rfl⟩, rfl⟩) }
  let disc_th : CInfFramedDisc b_th :=
    cinfFramedDisc_of_global_smooth_l4 b_th Eρ hEρ_cd (fun _ => rfl) (C₁.disc.disjoint_K.mono_left hEρ_sub) hEρ_bij
  have hOpen_disj : Disjoint (disc_th.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b_th.map) := by
    rw [disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq⟩
    have hEq : C₁.disc.framing (shrinkH p) = b₁.map ⟨shrinkH q.1, q.2⟩ := by
      rw [← C₁.disc.agrees_boundary, ← hEρ_eq_fr p, ← hEρ_eq_fr q.1]; exact hq.symm
    exact disjoint_left.mp C₁.open_disj_bdy ⟨shrinkH p, hp, rfl⟩ ⟨⟨shrinkH q.1, q.2⟩, hEq.symm⟩
  let C_th : SmoothCap4D b_th := ⟨disc_th, hEρ_bij, hOpen_disj⟩
  have hCoreEq : ∀ u : Euc2, discCoreMap4D C_th.disc u = discCoreMap4D C₁.disc u := fun u => by
    change C₁.disc.extMap (scaleV4D ρ (euc2ProdToEuc4 (u, 0))) = _
    congr 1; unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
  have hFr_safe (p : StandardHandle) : C_th.disc.framing p ∈ Ω_safe \ A_far :=
    hρ₂_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0), ⟨(p.1.1, 0), ⟨p.1.2, rfl⟩, rfl⟩,
      (hscale_dist p.1.1 p.2.1 (mem_closedBall_zero_iff.mp p.2.2)).trans_lt hρ_lt2⟩)
  refine ⟨b_th, C_th, ?_, ?_, fun _ ⟨p, hp⟩ => by subst hp; exact ⟨shrinkH p, (hEρ_eq_fr p).symm⟩,
    fun _ ⟨p, hp⟩ => by subst hp; exact (hFr_safe p).1, hCoreEq,
    fun u => by rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core, hCoreEq], fun u hu => ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩; exact ⟨⟨shrinkH p.1, p.2⟩, (C₁.disc.agrees_boundary ⟨shrinkH p.1, p.2⟩).symm.trans (hEρ_eq_fr p.1).symm⟩
  · rintro _ ⟨p, rfl⟩
    exact hρ₄_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1.1, 0), ⟨(p.1.1.1, 0), ⟨p.2, rfl⟩, rfl⟩,
      (hscale_dist p.1.1.1 p.1.2.1 (mem_closedBall_zero_iff.mp p.1.2.2)).trans_lt hρ_lt4⟩)
  · refine hEρ_bij_gen (euc2ProdToEuc4 (u, 0)) ?_
    have h0 : scaleV4D ρ (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
      unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
    rw [h0]; exact hC₁_bijR u hu
  · rintro _ ⟨⟨p, rfl⟩, ⟨w, hw, hwEq⟩⟩
    have hw_ltR₁ : ‖w‖ < R₁ := by
      by_contra hge; exact (hFr_safe p).2 ⟨w, ⟨le_of_not_gt hge, hw.2⟩, hwEq⟩
    have hp_gt : r₂ < ‖p.1.1‖ := by
      by_contra hle; push Not at hle
      exact hρ₃_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
        ⟨(p.1.1, 0), ⟨mem_closedBall_zero_iff.mpr hle, rfl⟩, rfl⟩,
        (hscale_dist p.1.1 p.2.1 (mem_closedBall_zero_iff.mp p.2.2)).trans_lt hρ_lt3⟩) ⟨w, hw, hwEq⟩
    have hp_W : scaleV4D ρ (handleToEuc4 p) ∈ W_ann :=
      hρ₁_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
        ⟨(p.1.1, 0), ⟨⟨hp_gt.le, (mem_closedBall_zero_iff.mp p.1.2).trans hR₁_gt1.le⟩, rfl⟩, rfl⟩,
        (hscale_dist p.1.1 p.2.1 (mem_closedBall_zero_iff.mp p.2.2)).trans_lt hρ_lt1⟩)
    have hw_W : euc2ProdToEuc4 (w, 0) ∈ W_ann :=
      hKann_W ⟨(w, 0), ⟨⟨hr₂_lt1.le.trans hw.1, hw_ltR₁.le⟩, rfl⟩, rfl⟩
    have hEq4 : C₁.disc.extMap (scaleV4D ρ (handleToEuc4 p)) = C₁.disc.extMap (euc2ProdToEuc4 (w, 0)) := by
      rw [hC₁_col w (hr₂_lt1.le.trans hw.1) hw_ltR₁.le]; exact hwEq.symm
    have hz := hInj_W hp_W hw_W hEq4
    have huw : p.1.1 = w := by
      have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hz
      unfold scaleV4D handleToEuc4 at h1
      simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using h1
    have hp1 : ‖p.1.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (huw.symm ▸ hw.1)
    exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, rfl⟩

/-! ### 2. Main General-Position Theorem against an Embedded OAI Tower -/

set_option maxHeartbeats 3200000 in
/-- **General Position of a Collar-Matching `SmoothCap4D` Against an Embedded OAI `Tower` (`p1bStep2_cap_genPos_with_tower`)**:
Perturbs `C : SmoothCap4D b` strictly inside `ball 0 r₂` (`d₀ < r₁ < r₂ < 1`) into full general
position (`P1BStep2GenericCap` + `P1BStep2GoodTowerHits`) with respect to `T`, preserving the
two-sided collar match to `raw` on `{d₁ < ‖u‖ < R₁}`, collar regularity on `{‖u‖ ≤ R₁}`, ambient
room `Ω_pert`, closed avoidance set `K_keep`, and outer-annulus framing separation
`range C'.disc.framing ∩ raw '' {1 ≤ ‖w‖ ≤ R_out} ⊆ range b'.map`! -/
theorem p1bStep2_cap_genPos_with_tower
    (orient : SmoothOrientation4D M)
    {r : M → HalfLine} (hr : Continuous r) {δ_pert : ControlRadius}
    {K_obs : Set M} (hK_obs : IsClosed K_obs)
    {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (T : Tower) (hT_sub : T.support ⊆ W_amb)
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    {raw : Euc2 → M} {d₀ R₀ R_out : ℝ}
    (hd₀_pos : 0 < d₀) (hd₀_lt1 : d₀ < 1) (hR₀_gt1 : 1 < R₀)
    (hRout_ge1 : 1 ≤ R_out) (hRout_lt : R_out < R₀)
    (hCol_match : ∀ u : Euc2, d₀ < ‖u‖ → ‖u‖ < R₀ → C.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw u)
    (hRaw_imm : ∀ u : Euc2, d₀ < ‖u‖ → ‖u‖ < R₀ → IsManifoldImmersionAt 2 4 raw u)
    (hRaw_inj : InjOn raw {u : Euc2 | d₀ < ‖u‖ ∧ ‖u‖ < R₀})
    (hCol_disj_T : ∀ u : Euc2, d₀ < ‖u‖ → ‖u‖ ≤ 1 → raw u ∉ Φ_emb '' T.support)
    (hCore_disj_Aout : ∀ u : Euc2, ‖u‖ < 1 →
      discCoreMap4D C.disc u ∉ raw '' {w : Euc2 | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ R_out})
    {K_keep : Set M} (hKkeep_cl : IsClosed K_keep)
    (hKkeep_disj : Disjoint (range C.disc.core) K_keep)
    {Ω_pert : Set M} (hΩ_open : IsOpen Ω_pert) (hΩ_ctrl : HasControlDiameter r δ_pert Ω_pert)
    (hΩ_core : range C.disc.core ⊆ Ω_pert)
    (hΩ_disj : Disjoint Ω_pert (K_obs ∪ K_keep)) :
    ∃ (b' : FramedDiskBoundary M K_obs) (C' : SmoothCap4D b') (d₁ R₁ : ℝ),
      d₀ < d₁ ∧ d₁ < 1 ∧ 1 < R₁ ∧ R₁ < R₀ ∧
      range C'.disc.framing ⊆ Ω_pert ∧
      Disjoint (range C'.disc.framing) K_keep ∧
      (∀ u : Euc2, d₁ < ‖u‖ → ‖u‖ < R₁ → C'.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw u) ∧
      (∀ u : Euc2, ‖u‖ ≤ R₁ → Function.Bijective
        (fderiv ℝ (chartAt Euc4 (C'.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C'.disc.extMap) (euc2ProdToEuc4 (u, 0)))) ∧
      range C'.disc.framing ∩ raw '' {w : Euc2 | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ R_out} ⊆ range b'.map ∧
      P1BStep2GenericCap orient C' ∧
      P1BStep2GoodTowerHits orient C' T Φ_emb := by
  classical
  let f₀ : Euc2 → M := discCoreMap4D C.disc
  have hf₀_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ f₀ :=
    C.disc.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  let r₁ : ℝ := (2 * d₀ + 1) / 3
  let r₂ : ℝ := (d₀ + 2) / 3
  let R_r : ℝ := (max 1 R_out + R₀) / 2
  have hr₁_gt : d₀ < r₁ := by dsimp [r₁]; linarith
  have hr₁_pos : 0 < r₁ := by linarith
  have hr₁₂ : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have hr₂_lt1 : r₂ < 1 := by dsimp [r₂]; linarith
  have hRr_gt1 : 1 < R_r := by dsimp [R_r]; linarith [le_max_left (1 : ℝ) R_out]
  have hRr_gtRout : R_out < R_r := by dsimp [R_r]; linarith [le_max_right (1 : ℝ) R_out]
  have hRr_lt : R_r < R₀ := by dsimp [R_r]; linarith [max_lt hR₀_gt1 hRout_lt]
  have hRaw_cont : ContinuousOn raw {u : Euc2 | d₀ < ‖u‖ ∧ ‖u‖ < R₀} :=
    hf₀_cd.continuous.continuousOn.congr fun u hu => (hCol_match u hu.1 hu.2).symm
  -- Step 1: Compute perturbation margin `ε_move > 0`.
  have hT_cpt : IsCompact (Φ_emb '' T.support) :=
    T.compact_support.image_of_continuousOn (hΦ_cd.continuousOn.mono hT_sub)
  let K_ann12 : Set M := f₀ '' {u : Euc2 | r₁ ≤ ‖u‖ ∧ ‖u‖ ≤ r₂}
  have hKann12_cpt : IsCompact K_ann12 :=
    ((isCompact_closedBall (0 : Euc2) r₂).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hu => mem_closedBall_zero_iff.mpr hu.2)).image hf₀_cd.continuous
  have hKann12_disj : Disjoint K_ann12 (Φ_emb '' T.support) := by
    rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ huT
    change C.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ _ at huT
    rw [hCol_match u (hr₁_gt.trans_le hu.1) ((hu.2.trans hr₂_lt1.le).trans_lt hR₀_gt1)] at huT
    exact hCol_disj_T u (hr₁_gt.trans_le hu.1) (hu.2.trans hr₂_lt1.le) huT
  obtain ⟨ε₁, hε₁_pos, hε₁_sub⟩ := hKann12_cpt.exists_thickening_subset_open hT_cpt.isClosed.isOpen_compl
    (disjoint_left.mp hKann12_disj)
  let A_out : Set M := raw '' {w : Euc2 | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ R_out}
  have hAout_cpt : IsCompact A_out :=
    ((isCompact_closedBall (0 : Euc2) R_out).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hw => mem_closedBall_zero_iff.mpr hw.2)).image_of_continuousOn
      (hRaw_cont.mono (by exact fun _ hw => ⟨hd₀_lt1.trans_le hw.1, hw.2.trans_lt hRout_lt⟩))
  let K_r2 : Set M := f₀ '' Metric.closedBall (0 : Euc2) r₂
  have hKr2_cpt : IsCompact K_r2 := (isCompact_closedBall (0 : Euc2) r₂).image hf₀_cd.continuous
  have hKr2_disj : Disjoint K_r2 A_out := by
    rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ huA
    exact hCore_disj_Aout u ((mem_closedBall_zero_iff.mp hu).trans_lt hr₂_lt1) huA
  obtain ⟨ε₂, hε₂_pos, hε₂_sub⟩ := hKr2_cpt.exists_thickening_subset_open hAout_cpt.isClosed.isOpen_compl
    (disjoint_left.mp hKr2_disj)
  let ε_move : ℝ := min ε₁ ε₂
  have hεm_pos : 0 < ε_move := lt_min hε₁_pos hε₂_pos
  -- Step 2: Cover `T` by global smooth patches & curves and apply `exists_rel_generic_immersion_2_4`!
  obtain ⟨B, surf, C_c, K_c, curve, hsurf_sm, hKc_cpt, hcurve_sm, hCov_spec⟩ :=
    p1bStep2_tower_cover_smooth T hW_open hΦ_cd hΦ_inj hΦ_reg hT_sub
  let K_forbid : Set M := K_obs ∪ K_keep ∪ Ω_pertᶜ
  have hKforb_cl : IsClosed K_forbid := (hK_obs.union hKkeep_cl).union hΩ_open.isClosed_compl
  have hf₀_img_eq : f₀ '' ClosedD2 = range C.disc.core := by
    ext y; constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, (discCoreMap4D_eq_core C.disc ⟨u, hu⟩).symm⟩
    · rintro ⟨u, rfl⟩; exact ⟨u.1, u.2, discCoreMap4D_eq_core C.disc u⟩
  have hf₀_disjF : Disjoint (f₀ '' ClosedD2) K_forbid := by
    rw [hf₀_img_eq, disjoint_left]; intro y hy hf
    rcases hf with (ho | hk) | hno
    · exact disjoint_left.mp hΩ_disj (hΩ_core hy) (Or.inl ho)
    · exact disjoint_left.mp hKkeep_disj hy hk
    · exact hno (hΩ_core hy)
  have hf₀_col_imm : ∀ x ∈ ClosedD2, r₁ ≤ ‖x‖ → IsManifoldImmersionAt 2 4 f₀ x := fun x hx hxr => by
    have hev : f₀ =ᶠ[𝓝 x] raw := Filter.eventually_of_mem
      (((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds
        ⟨hr₁_gt.trans_le hxr, (mem_closedBall_zero_iff.mp hx).trans_lt hR₀_gt1⟩)
      fun v hv => hCol_match v hv.1 hv.2
    have he' : chartAt Euc4 (f₀ x) ∘ f₀ =ᶠ[𝓝 x] chartAt Euc4 (raw x) ∘ raw := by
      rw [hev.eq_of_nhds]; exact hev.fun_comp _
    unfold IsManifoldImmersionAt; rw [he'.fderiv_eq]
    exact hRaw_imm x (hr₁_gt.trans_le hxr) ((mem_closedBall_zero_iff.mp hx).trans_lt hR₀_gt1)
  have hf₀_col_inj : InjOn f₀ {x : Euc2 | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := fun x hx y hy hEq => by
    have h1 : raw x = raw y := by
      rw [← hCol_match x (hr₁_gt.trans_le hx.1) (hx.2.trans_lt hR₀_gt1),
        ← hCol_match y (hr₁_gt.trans_le hy.1) (hy.2.trans_lt hR₀_gt1)]; exact hEq
    exact hRaw_inj ⟨hr₁_gt.trans_le hx.1, hx.2.trans_lt hR₀_gt1⟩ ⟨hr₁_gt.trans_le hy.1, hy.2.trans_lt hR₀_gt1⟩ h1
  obtain ⟨g, hg_cd, hg_fix, hg_dist, hg_disjF, _, hg_imm, hg_tr, hg_fin, hg_open, hg_trSurf, _, hg_avCurve⟩ :=
    exists_rel_generic_immersion_2_4 hr hKforb_cl hr₁_pos hr₁₂ hr₂_lt1 isOpen_univ (subset_univ _)
      hf₀_cd.contMDiffOn hf₀_disjF (hΩ_ctrl.mono (hf₀_img_eq.le.trans hΩ_core))
      hf₀_col_imm hf₀_col_inj hsurf_sm Set.finite_empty hKc_cpt hcurve_sm hεm_pos
  have hg_sub_Ω : g '' ClosedD2 ⊆ Ω_pert := by
    rintro _ ⟨u, hu, rfl⟩; by_contra hno
    exact disjoint_left.mp hg_disjF ⟨u, hu, rfl⟩ (Or.inr hno)
  have hg_disjK : Disjoint (g '' ClosedD2) K_obs :=
    hg_disjF.mono_right (subset_union_left.trans subset_union_left)
  have hg_col : ∀ u : Euc2, r₂ ≤ ‖u‖ → ‖u‖ ≤ R_r → g u = raw u := fun u hu1 hu2 =>
    (hg_fix u hu1).trans (hCol_match u ((hr₁_gt.trans hr₁₂).trans_le hu1) (hu2.trans_lt hRr_lt))
  -- Step 3: Lift `g` to `C₁ : SmoothCap4D b₁` inside `Ω_pert`!
  have hRaw_inj_Rr : InjOn raw {u : Euc2 | r₂ ≤ ‖u‖ ∧ ‖u‖ ≤ R_r} :=
    hRaw_inj.mono (show {u : Euc2 | r₂ ≤ ‖u‖ ∧ ‖u‖ ≤ R_r} ⊆ {u : Euc2 | d₀ < ‖u‖ ∧ ‖u‖ < R₀} from
      fun u hu => ⟨(hr₁_gt.trans hr₁₂).trans_le hu.1, hu.2.trans_lt hRr_lt⟩)
  obtain ⟨b₁, C₁, R₁, hR₁_gt1, hR₁_ltRr, hC₁_Ω, hC₁_ext0, hC₁_bijR, hC₁_dpOpen, hC₁_tr, hC₁_dpFin⟩ :=
    p1bStep2_smoothCap_of_rel_core_matching_collar hr hK_obs hΩ_open hΩ_ctrl isOpen_univ (subset_univ _)
      (by linarith) hr₂_lt1 hRr_gt1 hg_cd hg_col
      (fun u hu1 hu2 => hRaw_imm u ((hr₁_gt.trans hr₁₂).trans hu1) (hu2.trans hRr_lt))
      hRaw_inj_Rr hg_sub_Ω hg_disjK hg_imm hg_tr hg_fin hg_open
  have hC₁_core_eq (u : ClosedD2) : C₁.disc.core u = g u.1 := by
    rw [← discCoreMap4D_eq_core C₁.disc u]; exact hC₁_ext0 u.1 ((mem_closedBall_zero_iff.mp u.2).trans hR₁_gt1.le)
  have hC₁_disj_outerT : ∀ u : ClosedD2, r₁ < ‖u.1‖ → C₁.disc.core u ∉ Φ_emb '' T.support := by
    intro u hu1; rw [hC₁_core_eq u]
    by_cases hu2 : ‖u.1‖ ≤ r₂
    · have hd := (hg_dist u.1 u.2).trans_le (min_le_left _ _)
      exact hε₁_sub (Metric.mem_thickening_iff.mpr ⟨f₀ u.1, ⟨u.1, ⟨hu1.le, hu2⟩, rfl⟩, hd⟩)
    · push Not at hu2
      rw [hg_col u.1 hu2.le ((mem_closedBall_zero_iff.mp u.2).trans hRr_gt1.le)]
      exact hCol_disj_T u.1 (hr₁_gt.trans hu1) (mem_closedBall_zero_iff.mp u.2)
  have hC₁_disj_Aout : ∀ u : Euc2, ‖u‖ < 1 → discCoreMap4D C₁.disc u ∉ A_out := by
    intro u hu1
    change C₁.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ A_out
    rw [hC₁_ext0 u (hu1.le.trans hR₁_gt1.le)]
    by_cases hu2 : ‖u‖ ≤ r₂
    · have hd := (hg_dist u (mem_closedBall_zero_iff.mpr hu1.le)).trans_le (min_le_right _ _)
      exact hε₂_sub (Metric.mem_thickening_iff.mpr ⟨f₀ u, ⟨u, mem_closedBall_zero_iff.mpr hu2, rfl⟩, hd⟩)
    · push Not at hu2
      rw [hg_fix u hu2.le]; exact hCore_disj_Aout u hu1
  have hTransv_vac : ∀ (T₀ : Tower) (α : Euc2 → M) (u : Euc2),
      α u ∉ Φ_emb '' T₀.support → P1BStep2TowerTransvAt orient α u T₀ Φ_emb := by
    intro T₀; induction T₀ with
    | terminal c => intro α u hnot; exact hnot
    | @attach m r h ih =>
      intro α u hnot
      refine ⟨fun hm => (hnot (image_mono (r.body.trans (Tower.stage h)) hm)).elim,
        fun hpc p hp hm => (hnot (image_mono (((r.caps hpc hp).trans r.nostrict).trans (Tower.stage h)) hm)).elim,
        fun i => ih i α u fun hm => hnot (image_mono (Tower.child_subset h i) hm)⟩
  have hTransv_congr : ∀ (T₀ : Tower) (α β : Euc2 → M) (u : Euc2),
      α =ᶠ[𝓝 u] β → P1BStep2TowerTransvAt orient β u T₀ Φ_emb → P1BStep2TowerTransvAt orient α u T₀ Φ_emb := by
    intro T₀; induction T₀ with
    | terminal c => intro α β u hev h; dsimp only [P1BStep2TowerTransvAt] at h ⊢; rwa [hev.eq_of_nhds]
    | @attach m r h ih =>
      intro α β u hev hB
      refine ⟨fun hm => ?_, fun hpc p hp hm => ?_, fun i => ih i α β u hev (hB.2.2 i)⟩
      · obtain ⟨x, hx_reg, hx_eq, hx_sgn⟩ := hB.1 (hev.eq_of_nhds ▸ hm)
        exact ⟨x, hx_reg, hx_eq.trans hev.eq_of_nhds.symm,
          by rwa [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient r.surface Φ_emb x hev]⟩
      · obtain ⟨x, hx_reg, hx_eq, hx_sgn⟩ := hB.2.1 hpc p hp (hev.eq_of_nhds ▸ hm)
        exact ⟨x, hx_reg, hx_eq.trans hev.eq_of_nhds.symm,
          by rwa [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient (r.cap p) Φ_emb x hev]⟩
  -- Step 4: Pre-thin `C₁` so `range b₁a.map` avoids `Φ_emb '' T.support`, then build tower hit-patch pack!
  have hRaw_cont_R : ContinuousOn raw {u : Euc2 | r₂ ≤ ‖u‖ ∧ ‖u‖ ≤ max R₁ R_out} :=
    hRaw_cont.mono fun u hu => ⟨(hr₁_gt.trans hr₁₂).trans_le hu.1, hu.2.trans_lt (max_lt (hR₁_ltRr.trans hRr_lt) hRout_lt)⟩
  have hRaw_inj_R : InjOn raw {u : Euc2 | r₂ ≤ ‖u‖ ∧ ‖u‖ ≤ max R₁ R_out} :=
    hRaw_inj.mono (show {u : Euc2 | r₂ ≤ ‖u‖ ∧ ‖u‖ ≤ max R₁ R_out} ⊆ {u : Euc2 | d₀ < ‖u‖ ∧ ‖u‖ < R₀} from
      fun u hu => ⟨(hr₁_gt.trans hr₁₂).trans_le hu.1, hu.2.trans_lt (max_lt (hR₁_ltRr.trans hRr_lt) hRout_lt)⟩)
  have hC₁_col_R : ∀ u : Euc2, r₂ ≤ ‖u‖ → ‖u‖ ≤ R₁ → C₁.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw u := fun u hu1 hu2 =>
    (hC₁_ext0 u hu2).trans (hg_col u hu1 (hu2.trans hR₁_ltRr.le))
  obtain ⟨b₁a, C₁a, _, hb₁a_T, hC₁a_sub, _, hC₁a_coreD, hC₁a_core, hC₁a_bijR, _⟩ :=
    p1bStep2_thin_smoothCap_room_and_outerAnnulus C₁ (by linarith) hr₂_lt1 hR₁_gt1 hRout_ge1 hRout_lt
      (hR₁_ltRr.trans hRr_lt) hRaw_cont_R hRaw_inj_R hC₁_col_R hC₁_bijR hC₁_disj_Aout
      isOpen_univ (subset_univ _) hT_cpt.isClosed.isOpen_compl
      (fun u hu1 => hC₁_disj_outerT u (by linarith))
  have hC₁a_transv : ∀ u : ClosedD2, P1BStep2TowerTransvAt orient (discCoreMap4D C₁a.disc) u.1 T Φ_emb := fun u => by
    by_cases hu1 : ‖u.1‖ ≤ r₁
    · have hev : discCoreMap4D C₁a.disc =ᶠ[𝓝 u.1] g :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp u.2).trans_lt hR₁_gt1)))
          fun v hv => (hC₁a_coreD v).trans (hC₁_ext0 v (mem_ball_zero_iff.mp hv).le)
      exact hTransv_congr T (discCoreMap4D C₁a.disc) g u.1 hev
        (hCov_spec orient g u.1 (fun c t ht => hg_avCurve c u.1 (mem_closedBall_zero_iff.mpr hu1) t ht)
          (fun j y hy => hg_trSurf j u.1 (mem_closedBall_zero_iff.mpr hu1) y hy))
    · refine hTransv_vac T (discCoreMap4D C₁a.disc) u.1 ?_
      rw [discCoreMap4D_eq_core C₁a.disc u, hC₁a_core u]; exact hC₁_disj_outerT u (lt_of_not_ge hu1)
  obtain ⟨PK⟩ := p1bStep2_tower_hitPatchPack orient hK_obs C₁a T hW_open hΦ_cd hΦ_inj hΦ_reg hT_sub
    (disjoint_compl_left.mono_left hb₁a_T) hC₁a_transv
  -- Step 5: Second thinning of `C₁a` into `Ω_safe := Ω_pert ∩ PK.Ω ∩ (⋃ j, range (PK.bE j).map)ᶜ` with outer-annulus separation!
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  let Z_bE : Set M := ⋃ j : Fin PK.mE, range (PK.bE j).map
  have hZbE_cl : IsClosed Z_bE := isClosed_iUnion_of_finite fun j => (isCompact_range (PK.bE j).isEmbedding.continuous).isClosed
  let Ω_safe : Set M := (Ω_pert ∩ PK.Ω) \ Z_bE
  have hΩs_o : IsOpen Ω_safe := (hΩ_open.inter PK.hΩ_open).sdiff hZbE_cl
  have hC₁a_Ωs : range C₁a.disc.core ⊆ Ω_safe := by
    rintro _ ⟨u, rfl⟩
    refine ⟨⟨hC₁_Ω (hC₁a_sub ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩), PK.hC₁_Ω (mem_range_self u)⟩, ?_⟩
    intro hz; obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    exact disjoint_left.mp (PK.hC₁_disjBE j) (mem_range_self u) hj
  obtain ⟨b_th, C_th, hbth_sub, _, _, hCth_Ωs, hCth_coreD, hCth_core, hCth_bijR, hCth_Aout⟩ :=
    p1bStep2_thin_smoothCap_room_and_outerAnnulus C₁a (by linarith) hr₂_lt1 hR₁_gt1 hRout_ge1 hRout_lt
      (hR₁_ltRr.trans hRr_lt) hRaw_cont_R hRaw_inj_R
      (fun u hu1 hu2 => (hC₁a_coreD u).trans (hC₁_col_R u hu1 hu2)) hC₁a_bijR
      (fun u hu1 => by rw [hC₁a_coreD u]; exact hC₁_disj_Aout u hu1)
      hΩs_o hC₁a_Ωs isOpen_univ (fun _ _ => trivial)
  have hCth_coreEq : discCoreMap4D C_th.disc = discCoreMap4D C₁.disc := funext fun u => (hCth_coreD u).trans (hC₁a_coreD u)
  have hCth_dpOpen : ∀ x y : ClosedD2, x ≠ y → C_th.disc.core x = C_th.disc.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := by
    intro x y hne hEq
    rw [hCth_core x, hC₁a_core x, hCth_core y, hC₁a_core y] at hEq
    exact hC₁_dpOpen x.1 x.2 y.1 y.2 (fun h => hne (Subtype.ext h))
      (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq)
  have hCth_self : ∀ x y : ClosedD2, x ≠ y → C_th.disc.core x = C_th.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D C_th.disc) (discCoreMap4D C_th.disc) x.1 y.1 ≠ 0 := by
    intro x y hne hEq
    have hEq1 : discCoreMap4D C₁.disc x.1 = discCoreMap4D C₁.disc y.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core, ← hC₁a_core x, ← hCth_core x, ← hC₁a_core y, ← hCth_core y]; exact hEq
    rw [hCth_coreEq]
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq1).mpr
      (hC₁_tr x.1 x.2 y.1 y.2 (fun h => hne (Subtype.ext h)) hEq1)
  have hCth_E : ∀ (j : Fin PK.mE) (x y : ClosedD2), C_th.disc.core x = (PK.E j).core y →
      manifoldTransverseSign4D orient (discCoreMap4D C_th.disc) (discCoreMap4D (PK.E j)) x.1 y.1 ≠ 0 := by
    intro j x y hEq
    have hEq1 : C₁a.disc.core x = (PK.E j).core y := by rw [← hCth_core x]; exact hEq
    have hD : discCoreMap4D C_th.disc = discCoreMap4D C₁a.disc := funext hCth_coreD
    rw [hD]; exact PK.hC₁_trE j x y hEq1
  -- Step 6: Eliminate all self-triple points and bad self-DPs on `PK.E j` while fixing `{d₁ < ‖u‖}` identically!
  have hCth_int_bdy : Disjoint (C_th.disc.framing '' handleInterior) (range b_th.map) :=
    C_th.open_disj_bdy.mono_left (image_mono (by exact fun p hp => hp.1))
  obtain ⟨D', d₁, hd₁_gt, hd₁_lt1, hD'_fix, hD'_sub, hD'_intSub, hD'_bij, hD'_open, ⟨e_self, he_self⟩,
      he_E, hD'_nt, hD'_noBad⟩ :=
    p1bStep2_disc_eliminate_bad_self_dp_rel_collar orient PK.E (fun j => (PK.hE_disjB j).mono_right hbth_sub)
      C_th.disc C_th.bij_fderiv hCth_int_bdy
      (fun j => disjoint_left.mpr fun y hy hbj => (hCth_Ωs hy).2 (mem_iUnion.mpr ⟨j, hbj⟩))
      hCth_dpOpen hCth_self hCth_E hr₂_lt1
  -- Half-fiber scale `D'' := D' ∘ scaleV4D (1/2)` maps `OpenD2 ×ˢ ClosedD2` into `handleInterior`, giving `SmoothCap4D.open_disj_bdy`!
  let halfH (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨(1 / 2 : ℝ) • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
  have hhalf_eq (p : StandardHandle) : scaleV4D (1 / 2 : ℝ) (handleToEuc4 p) = handleToEuc4 (halfH p) := by
    unfold scaleV4D handleToEuc4 halfH; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  let E_half : Euc4 → M := D'.extMap ∘ scaleV4D (1 / 2 : ℝ)
  have hEh_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ E_half := D'.contMDiff_extMap.comp (contDiff_scaleV4D _).contMDiff
  have hEh_fr (p : StandardHandle) : E_half (handleToEuc4 p) = D'.framing (halfH p) := by
    change D'.extMap (scaleV4D (1 / 2 : ℝ) (handleToEuc4 p)) = _; rw [hhalf_eq p, D'.extMap_eq]
  have hEh_sub : E_half '' (handleToEuc4 '' (Set.univ : Set StandardHandle)) ⊆ range D'.framing := by
    rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; exact ⟨halfH p, (hEh_fr p).symm⟩
  have hEh_bij_gen (z : Euc4) (h : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D'.extMap (scaleV4D (1 / 2 : ℝ) z)) ∘ D'.extMap) (scaleV4D (1 / 2 : ℝ) z))) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_half z) ∘ E_half) z) := by
    have hE_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (D'.extMap (scaleV4D (1 / 2 : ℝ) z)) ∘ D'.extMap) (scaleV4D (1 / 2 : ℝ) z) :=
      (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        D'.contMDiff_extMap.contMDiffAt
    have hch := ((contMDiffAt_iff_contDiffAt.mp hE_at).differentiableAt (by simp)).hasFDerivAt.comp
      z ((contDiff_scaleV4D (1 / 2 : ℝ)).differentiable (by simp) z).hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (D'.extMap (scaleV4D (1 / 2 : ℝ) z)) ∘ D'.extMap) ∘
      scaleV4D (1 / 2 : ℝ)) z)
    rw [hch.fderiv]; exact h.comp (scaleV4D_bijective_fderiv (by norm_num) z)
  have hEh_bij (p : StandardHandle) := hEh_bij_gen (handleToEuc4 p) (by rw [hhalf_eq]; exact hD'_bij (halfH p))
  have hBh_inj : Injective (fun p : attachingRegion => E_half (handleToEuc4 p.1)) := fun p q hEq => by
    have h1 : b_th.map ⟨halfH p.1, p.2⟩ = b_th.map ⟨halfH q.1, q.2⟩ := by
      rw [← D'.agrees_boundary, ← D'.agrees_boundary, ← hEh_fr, ← hEh_fr]; exact hEq
    have h2 : halfH p.1 = halfH q.1 := congrArg Subtype.val (b_th.isEmbedding.injective h1)
    have hp1 : p.1.1 = q.1.1 := by simpa [halfH] using congrArg Prod.fst h2
    have hp2 : (1 / 2 : ℝ) • p.1.2.1 = (1 / 2 : ℝ) • q.1.2.1 := by
      simpa [halfH] using congrArg (fun x : StandardHandle => x.2.1) h2
    exact Subtype.ext (Prod.ext hp1 (Subtype.ext (smul_right_injective Euc2 (by norm_num : (1 / 2 : ℝ) ≠ 0) hp2)))
  let b_fin : FramedDiskBoundary M K_obs :=
    { map := fun p => E_half (handleToEuc4 p.1)
      isEmbedding := ((hEh_cd.continuous.comp
        (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding hBh_inj).isEmbedding
      disjoint_obstacle := (D'.disjoint_K.mono_left hEh_sub).mono_left (by
        rintro _ ⟨p, rfl⟩; exact ⟨handleToEuc4 p.1, ⟨p.1, mem_univ _, rfl⟩, rfl⟩) }
  have hbfin_sub : range b_fin.map ⊆ range b_th.map := by
    rintro _ ⟨p, rfl⟩
    exact ⟨⟨halfH p.1, p.2⟩, (D'.agrees_boundary ⟨halfH p.1, p.2⟩).symm.trans (hEh_fr p.1).symm⟩
  let D_fin : CInfFramedDisc b_fin :=
    cinfFramedDisc_of_global_smooth_l4 b_fin E_half hEh_cd (fun _ => rfl) (D'.disjoint_K.mono_left hEh_sub) hEh_bij
  have hDfin_sub_D' : range D_fin.framing ⊆ range D'.framing := by
    rintro _ ⟨p, rfl⟩; exact ⟨halfH p, (hEh_fr p).symm⟩
  have hDfin_coreD (u : Euc2) : discCoreMap4D D_fin u = discCoreMap4D D' u := by
    change D'.extMap (scaleV4D (1 / 2 : ℝ) (euc2ProdToEuc4 (u, 0))) = _
    congr 1; unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
  have hDfin_core (u : ClosedD2) : D_fin.core u = D'.core u := by
    rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core, hDfin_coreD]
  have hDfin_openBdy : Disjoint (D_fin.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b_fin.map) := by
    rw [disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hbf
    have hmem_int : halfH p ∈ handleInterior := ⟨hp, by
      rw [OpenD2, mem_ball_zero_iff]
      change ‖(1 / 2 : ℝ) • p.2.1‖ < 1
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith [mem_closedBall_zero_iff.mp p.2.2]⟩
    exact disjoint_left.mp (hCth_int_bdy.mono_left hD'_intSub)
      ⟨halfH p, hmem_int, (hEh_fr p).symm⟩ (hbfin_sub hbf)
  let C' : SmoothCap4D b_fin := ⟨D_fin, hEh_bij, hDfin_openBdy⟩
  have hC'_Ω : range C'.disc.framing ⊆ Ω_pert :=
    (hDfin_sub_D'.trans hD'_sub).trans (hCth_Ωs.trans (sdiff_subset.trans inter_subset_left))
  have hC'_dpFin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.core p.1 = C'.disc.core p.2}.Finite := by
    have hfin_th : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C_th.disc.core p.1 = C_th.disc.core p.2}.Finite := by
      refine hC₁_dpFin.subset fun p ⟨hne, hEq⟩ => ⟨hne, ?_⟩
      rw [hCth_core p.1, hC₁a_core p.1, hCth_core p.2, hC₁a_core p.2] at hEq; exact hEq
    have : Finite {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C_th.disc.core p.1 = C_th.disc.core p.2} := hfin_th.to_subtype
    have : Finite {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2} := Finite.of_equiv _ e_self
    exact (Set.toFinite {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2}).subset
      fun p ⟨hne, hEq⟩ => ⟨hne, by rwa [← hDfin_core p.1, ← hDfin_core p.2]⟩
  have hC'_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v := by
    intro u hu v hv hne hEq
    have hEqD : discCoreMap4D D_fin = discCoreMap4D D' := funext hDfin_coreD
    rw [show discCoreMap4D C'.disc = discCoreMap4D D' from hEqD] at hEq ⊢
    let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2} :=
      ⟨(⟨u, hu⟩, ⟨v, hv⟩), fun h => hne (congrArg Subtype.val h),
        by rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq⟩
    let p₀ := e_self.symm q
    have hsgn := he_self p₀; rw [Equiv.apply_symm_apply] at hsgn
    have hne0 : manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') u v ≠ 0 := by
      change manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D') q.1.1.1 q.1.2.1 ≠ 0
      rw [hsgn]; exact hCth_self p₀.1.1 p₀.1.2 p₀.2.1 p₀.2.2
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp hne0
  have hGood_C' : P1BStep2GoodTowerHits orient C' T Φ_emb := by
    refine PK.hGood D_fin hEh_bij hDfin_openBdy (hbfin_sub.trans hbth_sub)
      ((hDfin_sub_D'.trans hD'_sub).trans (hCth_Ωs.trans (sdiff_subset.trans inter_subset_right)))
      (fun j => (disjoint_left.mpr fun y hy hbj => (hCth_Ωs hy).2 (mem_iUnion.mpr ⟨j, hbj⟩)).mono_left (hDfin_sub_D'.trans hD'_sub))
      (fun j => ?_) (fun j x₁ x₂ y hne h12 => by rw [hDfin_core x₁, hDfin_core x₂] at h12; rw [hDfin_core x₁]; exact hD'_noBad j x₁ x₂ y hne h12)
    obtain ⟨e, he⟩ := he_E j
    let e0 : {p : ClosedD2 × ClosedD2 | C₁a.disc.core p.1 = (PK.E j).core p.2} ≃
        {p : ClosedD2 × ClosedD2 | C_th.disc.core p.1 = (PK.E j).core p.2} :=
      Equiv.subtypeEquivRight fun p => by simp [hCth_core]
    let e1 : {p : ClosedD2 × ClosedD2 | D'.core p.1 = (PK.E j).core p.2} ≃
        {p : ClosedD2 × ClosedD2 | D_fin.core p.1 = (PK.E j).core p.2} :=
      Equiv.subtypeEquivRight fun p => by simp [hDfin_core]
    refine ⟨(e0.trans e).trans e1, fun p => ?_⟩
    have h1 := he (e0 p)
    have hD1 : discCoreMap4D C_th.disc = discCoreMap4D C₁a.disc := funext hCth_coreD
    have hD2 : discCoreMap4D D_fin = discCoreMap4D D' := funext hDfin_coreD
    simpa [e0, e1, hD1, hD2] using h1
  have hC'_Aout : range C'.disc.framing ∩ A_out ⊆ range b_fin.map := by
    rintro _ ⟨⟨p, rfl⟩, hpA⟩
    have hp_bth : D_fin.framing p ∈ range b_th.map :=
      hCth_Aout ⟨hD'_sub (hDfin_sub_D' (mem_range_self p)), hpA⟩
    have hp1 : ‖p.1.1‖ = 1 := by
      by_contra hne
      have hlt : ‖p.1.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) hne
      have hmem_int : halfH p ∈ handleInterior := ⟨mem_ball_zero_iff.mpr hlt, by
        rw [OpenD2, mem_ball_zero_iff]
        change ‖(1 / 2 : ℝ) • p.2.1‖ < 1
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith [mem_closedBall_zero_iff.mp p.2.2]⟩
      exact disjoint_left.mp (hCth_int_bdy.mono_left hD'_intSub)
        ⟨halfH p, hmem_int, (hEh_fr p).symm⟩ hp_bth
    exact ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, rfl⟩
  refine ⟨b_fin, C', d₁, R₁, (hr₁_gt.trans hr₁₂).trans hd₁_gt, hd₁_lt1, hR₁_gt1, hR₁_ltRr.trans hRr_lt,
    hC'_Ω, hΩ_disj.mono_left hC'_Ω |>.mono_right subset_union_right,
    fun u hu1 hu2 => ?_, fun u hu => ?_, hC'_Aout,
    ⟨fun u hu v hv hne hEq => hD'_open ⟨u, hu⟩ ⟨v, hv⟩ (fun h => hne (congrArg Subtype.val h))
        (by rw [← hDfin_core, ← hDfin_core, ← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq),
      hC'_tr,
      fun u hu v hv w hw h12 h13 => by
        by_contra hnot; push Not at hnot
        exact hD'_nt ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩
          (fun h => hnot.1 (congrArg Subtype.val h)) (fun h => hnot.2.1 (congrArg Subtype.val h))
          (fun h => hnot.2.2 (congrArg Subtype.val h))
          (by rw [← hDfin_core, ← hDfin_core, ← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact h12)
          (by rw [← hDfin_core, ← hDfin_core, ← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact h13),
      hC'_dpFin⟩,
    hGood_C'⟩
  · change discCoreMap4D D_fin u = raw u
    rw [hDfin_coreD u]
    change D'.extMap (euc2ProdToEuc4 (u, 0)) = raw u
    rw [hD'_fix (euc2ProdToEuc4 (u, 0)) (by simpa using hu1)]
    exact (hCth_coreD u).trans ((hC₁a_coreD u).trans (hC₁_col_R u (hd₁_gt.trans hu1).le hu2.le))
  · refine hEh_bij_gen (euc2ProdToEuc4 (u, 0)) ?_
    have h0 : scaleV4D (1 / 2 : ℝ) (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
      unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
    rw [h0]
    by_cases hu1 : ‖u‖ ≤ 1
    · exact hD'_bij (⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    · push Not at hu1
      have hO : IsOpen {z : Euc4 | d₁ < ‖(euc4ToEuc2Prod z).1‖} :=
        isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm
      have hev : D'.extMap =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))] C_th.disc.extMap :=
        Filter.eventually_of_mem (hO.mem_nhds (by simpa using hd₁_lt1.trans hu1)) fun z hz => hD'_fix z hz
      have hev2 : chartAt Euc4 (D'.extMap (euc2ProdToEuc4 (u, 0))) ∘ D'.extMap =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))]
          chartAt Euc4 (C_th.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C_th.disc.extMap := by
        rw [hev.eq_of_nhds]; exact hev.fun_comp _
      rw [hev2.fderiv_eq]; exact hCth_bijR u hu

end GenPos

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_cap_genPos_with_tower
