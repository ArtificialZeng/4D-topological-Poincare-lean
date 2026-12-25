import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_SixLevelReroot4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 2B-3: Rim-Separated 6-Level Body Realization (`OAI_SwarmP1BDirect_Step2_SixLevelRim4D`)

Upgrades `P1BDirectRerootedSixLevelExtra` (without modifying or rebuilding `SixLevelReroot4D.olean`)
into `P1BDirectRerootedSixLevelRim`, additionally exporting:
1. `collar_L_disj_higher`: `range collarMap ∪ Φ '' L` is disjoint from every higher stage `(h₁ i).support` (Stages 2–6),
2. `stage1_sites_in_rim`: every Stage-1 handle site's `doubleDisk` lies strictly inside `ball (0 : ℂ) t_rim`,
3. `stage1_collar_L_iff`: exact characterization of `(range collarMap ∪ Φ '' L) ∩ Φ '' r₁.surface.image`
   as the outer planar rim `{planeInclusion z | z ∈ puncturedDisk ∧ t_rim ≤ ‖z‖}`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

open private isCompact_modelPuncturedTorus4D from Submission.P4D.Poincare4DModern.Core.BKKPR17_18SmoothSurgeryOps4D

section SixLevelRim

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

/-- Enriched 6-level re-rooted body chart adding exact Stage-1 rim & higher-stage collar/guard clearance. -/
structure P1BDirectRerootedSixLevelRim
    (D : P1BDirectPreparedData ε P OG)
    (H5 : P1BDirectHeight5GropeFamily D)
    (k : OG.κ) where
  extra : P1BDirectRerootedSixLevelExtra D H5 k
  t_rim : ℝ
  ht_rim_pos : 0 < t_rim
  ht_rim_lt : t_rim < 1
  collar_L_disj_higher : ∀ (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower),
    extra.T6.tower = Tower.attach r₁ h₁ →
    ∀ i : r₁.Outlet,
      Disjoint (range extra.T6.collar.collarMap ∪ extra.T6.Φ '' extra.T6.L)
        (extra.T6.Φ '' (h₁ i).support)
  stage1_sites_in_rim : ∀ (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower),
    extra.T6.tower = Tower.attach r₁ h₁ →
    ∀ p ∈ r₁.surface.sites.sites, ∀ z ∈ p.doubleDisk, ‖z‖ < t_rim
  stage1_collar_L_iff : ∀ (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower),
    extra.T6.tower = Tower.attach r₁ h₁ →
    ∀ x ∈ r₁.surface.sites.surface,
      extra.T6.Φ (r₁.surface.parametrization x) ∈ range extra.T6.collar.collarMap ∪ extra.T6.Φ '' extra.T6.L ↔
      ∃ z ∈ r₁.surface.sites.puncturedDisk, t_rim ≤ ‖z‖ ∧ x = r₁.surface.sites.planeInclusion z

private lemma p1bStep2_exists_sites_doubleDisk_bound (C : HandleSites) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ p ∈ C.sites, ∀ z ∈ p.doubleDisk, ‖z‖ < ρ := by
  let K_s : Set ℂ := ⋃ p ∈ C.sites, p.doubleDisk
  have hKs_cpt : IsCompact K_s := C.finite.isCompact_biUnion fun p _ =>
    (isCompact_closedDisk (2 : ℝ)).image p.continuous_parametrize
  by_cases hne : K_s.Nonempty
  · obtain ⟨z₀, hz₀, hmax⟩ := hKs_cpt.exists_isMaxOn hne continuous_norm.continuousOn
    obtain ⟨p₀, hp₀, hz₀p⟩ := mem_iUnion₂.mp hz₀
    have hlt1 : ‖z₀‖ < 1 := C.norm_lt_one_on_doubleDisk hp₀ hz₀p
    refine ⟨(‖z₀‖ + 1) / 2, by linarith [norm_nonneg z₀], by linarith, fun p hp z hz => ?_⟩
    have hle : ‖z‖ ≤ ‖z₀‖ := hmax (mem_iUnion₂.mpr ⟨p, hp, hz⟩)
    linarith
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨1 / 2, by norm_num, by norm_num, fun p hp z hz =>
      (by have : z ∈ K_s := mem_iUnion₂.mpr ⟨p, hp, hz⟩; rw [hne] at this; exact this : False).elim⟩

private lemma p1bStep2_tower_extend_attach_eq {r₁ : TowerStage .uncapped}
    {kid : r₁.Outlet → Tower} {Tb : Tower} (h : Tb = Tower.attach r₁ kid) (ch : Tb.Terminal → Tower) :
    Tb.extend ch = Tower.attach r₁ (fun o => (kid o).extend (fun t => ch (h.symm ▸ ⟨o, t⟩))) := by
  subst h; rfl

private lemma p1bStep2_tower_terminalBoundary_attach {r₁ : TowerStage .uncapped}
    {kid : r₁.Outlet → Tower} {Tb : Tower} (h : Tb = Tower.attach r₁ kid)
    (o : r₁.Outlet) (t : (kid o).Terminal) :
    Tb.terminalBoundary (h.symm ▸ ⟨o, t⟩) = (kid o).terminalBoundary t := by
  subst h; rfl

private lemma p1bStep2_tower_extend_support_sub (T0 : Tower) (ch : T0.Terminal → Tower) :
    (T0.extend ch).support ⊆ T0.support ∪ ⋃ t : T0.Terminal, (ch t).support := by
  induction T0 with
  | terminal _ => intro x hx0; exact Or.inr (mem_iUnion.mpr ⟨(), hx0⟩)
  | attach _ _ ih =>
    intro x hx0
    rcases hx0 with hr | hkid
    · exact Or.inl (Or.inl hr)
    · obtain ⟨o, ho⟩ := mem_iUnion.mp hkid
      rcases ih o (fun t => ch ⟨o, t⟩) ho with h1 | h2
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨o, h1⟩))
      · obtain ⟨t, ht⟩ := mem_iUnion.mp h2; exact Or.inr (mem_iUnion.mpr ⟨⟨o, t⟩, ht⟩)

set_option maxHeartbeats 4000000 in
/-- **Main Construction of Module 2B-3**: Builds `P1BDirectRerootedSixLevelRim D H5 k` for every `k : OG.κ`. -/
theorem p1bStep2_exists_rerootedSixLevelRim
    (D : P1BDirectPreparedData ε P OG)
    (H5 : P1BDirectHeight5GropeFamily D)
    (k : OG.κ) :
    Nonempty (P1BDirectRerootedSixLevelRim D H5 k) := by
  classical
  -- Step 1: Patch-avoiding exact root collar `C₀` & re-rooted Stage 1 `S'`.
  obtain ⟨δ, hδ, hδ8, hPunc4, hPatch4, b_root, C₀, hC₀_eq, hC₀_stage1, hC₀_N₀, hC₀_dual, hb_root, hFar₀⟩ :=
    p1bStep2_fixedCollar_exists_root_exact_with_patch D.Q D.hGW_sub D.hN₀_disj k
  have hδq : δ < 1 / 4 := by linarith
  have hPunc2 : ∀ (j : Fin (D.G_W k).stage1.toThickened.genus) (u : Euc2),
      ‖D.Q.diskReparam k u - punctureCenter (D.G_W k).stage1.toThickened.genus j‖ ≤
        punctureRadius (D.G_W k).stage1.toThickened.genus → ‖u‖ < 1 / 2 - 2 * δ :=
    fun j u hu => by linarith [hPunc4 j u hu]
  obtain ⟨S', hGenus_S', H_c, hCut_S', hS'_base, hS'_pd, hS'_shrink, hS'_patchFar, hTorus_S', hA_S', hB_S'⟩ :=
    p1bStep2_exists_rerooted_stage1_with_torus D.Q k hδ hδq hPunc2 b_root hb_root
  have hS'_sub : S'.toThickened.thickening ⊆ (D.G_W k).stage1.toThickened.thickening :=
    hCut_S'.symm ▸ swarm_rerooted_root_sub D.Q k (1 / 2 - δ)
  -- Step 2: Rebase `H5.G5 k` onto `S'`.
  have hSt1 := H5.stage1_eq k
  have hG5_genus : S'.toThickened.genus = (H5.G5 k).stage.toThickened.genus := by rw [hSt1]; exact hGenus_S'
  have hG5_sub : S'.toThickened.thickening ⊆ (H5.G5 k).stage.toThickened.thickening := by rw [hSt1]; exact hS'_sub
  have hG5_A : ∀ j p, (S'.toThickened.basisA (j.cast hG5_genus.symm)).map p = ((H5.G5 k).stage.toThickened.basisA j).map p := fun j p => by
    have h := hA_S' (j.cast (congrArg (fun st => st.toThickened.genus) hSt1)) p
    rw [show (j.cast (congrArg (fun st => st.toThickened.genus) hSt1)).cast hGenus_S'.symm = j.cast hG5_genus.symm from Fin.ext rfl] at h
    exact h.trans (p1bStep2_stageEq_basisA hSt1 j p)
  have hG5_B : ∀ j p, (S'.toThickened.basisB (j.cast hG5_genus.symm)).map p = ((H5.G5 k).stage.toThickened.basisB j).map p := fun j p => by
    have h := hB_S' (j.cast (congrArg (fun st => st.toThickened.genus) hSt1)) p
    rw [show (j.cast (congrArg (fun st => st.toThickened.genus) hSt1)).cast hGenus_S'.symm = j.cast hG5_genus.symm from Fin.ext rfl] at h
    exact h.trans (p1bStep2_stageEq_basisB hSt1 j p)
  obtain ⟨G5', hStage_G5', e_leaf, hBody_sub, hBody_eq, hcA_body, hcB_body, _, hLeafExt, hLeafFr, hLeafSec⟩ :=
    p1bStep2_grope_rebase_root (n := 3) (H5.G5 k) S' hG5_genus hG5_sub hG5_A hG5_B
  -- Step 3: Stage-1 closed annulus `K_ann_closed` and open rooms `Ω_k`, `Ω_int`.
  let δ_push : ℝ := (3 / 2 : ℝ) * δ
  have hδp_pos : 0 < δ_push := by dsimp [δ_push]; linarith
  have hδp_lt : δ_push < 1 / 4 := by dsimp [δ_push]; linarith
  have hδp_punc : ∀ (j : Fin (D.G_W k).stage1.toThickened.genus) (u : Euc2),
      ‖D.Q.diskReparam k u - punctureCenter (D.G_W k).stage1.toThickened.genus j‖ ≤
        punctureRadius (D.G_W k).stage1.toThickened.genus → ‖u‖ < 1 / 2 - 2 * δ_push :=
    fun j u hu => by dsimp [δ_push]; linarith [hPunc4 j u hu]
  have hδp_patch : ∀ v : ClosedD2,
      ‖(D.Q.diskReparam k).symm (D.Q.hitBase k + D.Q.patchRadius k • v.1)‖ < 1 / 2 - 2 * δ_push :=
    fun v => by dsimp [δ_push]; linarith [hPatch4 v]
  let S1 := (D.G_W k).stage1
  let PD1 := puncturedDiscBase S1.toThickened.genus S1.genus_pos
  let K_ann_closed : Set M := S1.baseMap '' (handleToEuc4 ''
    (PD1 ∩ {p : StandardHandle | 1 / 2 - 2 * δ_push ≤ ‖(D.Q.diskReparam k).symm p.1.1‖}))
  have hKann_cpt : IsCompact K_ann_closed := by
    have hcl : IsClosed {p : StandardHandle | 1 / 2 - 2 * δ_push ≤ ‖(D.Q.diskReparam k).symm p.1.1‖} :=
      isClosed_le continuous_const ((D.Q.diskReparam k).symm.continuous.comp (continuous_subtype_val.comp continuous_fst)).norm
    exact (((isCompact_puncturedDiscBase S1.toThickened.genus S1.genus_pos).inter_right hcl).image
      (continuous_euc2ProdToEuc4.comp (continuous_subtype_val.prodMap continuous_subtype_val))).image_of_continuousOn
      (S1.contMDiffOn_baseMap.continuousOn.mono ((image_mono inter_subset_left).trans S1.base_subset_dom))
  have hKann_sub_stage1 : K_ann_closed ⊆ S1.toThickened.thickening := by
    rw [S1.thickening_eq]; exact (image_mono (image_mono inter_subset_left)).trans subset_union_left
  have hKann_disj_tori (j : Fin S1.toThickened.genus) : Disjoint K_ann_closed (S1.torusMap j '' modelPuncturedTorus4D) := by
    rw [disjoint_left]; rintro x ⟨_, ⟨q, ⟨hq, hqn⟩, rfl⟩, rfl⟩ htor
    have hm : S1.baseMap (handleToEuc4 q) ∈ S1.baseMap '' (handleToEuc4 '' punctureSeam S1.toThickened.genus j) := by
      rw [← S1.base_inter_torus j]; exact ⟨⟨handleToEuc4 q, ⟨q, hq, rfl⟩, rfl⟩, htor⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := hm
    have hzq := S1.injOn_base ⟨z, punctureSeam_subset_puncturedDiscBase S1.genus_pos j hz, rfl⟩ ⟨q, hq, rfl⟩ he
    have hz1 : z.1.1 = q.1.1 := by simpa [handleToEuc4] using congrArg (fun x => (euc4ToEuc2Prod x).1) hzq
    exact (not_le_of_gt (hδp_punc j ((D.Q.diskReparam k).symm q.1.1) (by rw [(D.Q.diskReparam k).apply_symm_apply, ← hz1]; exact hz.le))) hqn
  have hChild_disj_Kann (j : Fin (H5.G5 k).stage.toThickened.genus) :
      Disjoint K_ann_closed (SmoothModelGrope4D.bodyCarrier ((H5.G5 k).childA j) ∪ SmoothModelGrope4D.bodyCarrier ((H5.G5 k).childB j)) := by
    rw [disjoint_left]; intro x hx hy
    have hxSt : x ∈ (H5.G5 k).stage.toThickened.thickening := hSt1.symm ▸ hKann_sub_stage1 hx
    let j1 : Fin S1.toThickened.genus := j.cast (congrArg (fun st => st.toThickened.genus) hSt1)
    have htor : x ∈ S1.torusMap j1 '' modelPuncturedTorus4D := by
      rw [← p1bStep2_stageEq_torus hSt1 j]
      rcases hy with hA | hB
      · exact ((H5.G5 k).stage.basisA_subset_bdry j).trans sdiff_subset ((H5.G5 k).childA_inter_stage j ▸ ⟨hA, hxSt⟩)
      · exact ((H5.G5 k).stage.basisB_subset_bdry j).trans sdiff_subset ((H5.G5 k).childB_inter_stage j ▸ ⟨hB, hxSt⟩)
    exact disjoint_left.mp (hKann_disj_tori j1) hx htor
  have hC₀_sub_Kann : range C₀.collarMap ⊆ K_ann_closed := by
    rintro _ ⟨p, rfl⟩; rw [hC₀_eq p]
    have hb := swarmFixedCollarRadius_bounds hδ p.2 (mem_closedBall_zero_iff.mp p.1.1.2)
    rw [← swarmFixedCollarCoord_norm hδ hδq p] at hb
    let u := (2 : ℝ) • (swarmFixedCollarCoord δ p).1
    have hu_n : ‖u‖ = 2 * ‖(swarmFixedCollarCoord δ p).1‖ := by dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hu_le : ‖u‖ ≤ 1 := by linarith
    have hu_ge : 1 / 2 - 2 * δ_push ≤ ‖u‖ := by dsimp [δ_push]; linarith
    let q : StandardHandle := (⟨D.Q.diskReparam k u, (D.Q.diskReparam_closed k).le (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hu_le))⟩, p.1.2)
    refine ⟨handleToEuc4 q, ⟨q, ⟨fun j => by by_contra! hlt; exact (not_le_of_gt (hδp_punc j u hlt.le)) hu_ge, ?_⟩, rfl⟩, rfl⟩
    change 1 / 2 - 2 * δ_push ≤ ‖(D.Q.diskReparam k).symm (D.Q.diskReparam k u)‖; rwa [(D.Q.diskReparam k).symm_apply_apply]
  have hRootClear : Disjoint (S'.toThickened.thickening \ range b_root.map) (C₀.collarMap '' outerCollarClosedHalf) := by
    rw [hCut_S']; exact swarm_root_exactCollar_clear_rerooted D.Q k hδ hδq hPunc2 C₀ hC₀_eq
  have hBodyClear : Disjoint (SmoothModelGrope4D.bodyCarrier G5' \ range b_root.map) (C₀.collarMap '' outerCollarClosedHalf) := by
    rw [disjoint_left]; intro x hx hy; rw [hBody_eq] at hx
    rcases hx.1 with (h | h) | h
    · exact disjoint_left.mp hRootClear ⟨h, hx.2⟩ hy
    · obtain ⟨j, hj⟩ := mem_iUnion.mp h; exact disjoint_left.mp (hChild_disj_Kann j) (hC₀_sub_Kann (image_subset_range _ _ hy)) (Or.inl hj)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp h; exact disjoint_left.mp (hChild_disj_Kann j) (hC₀_sub_Kann (image_subset_range _ _ hy)) (Or.inr hj)
  have hOldB_disj_body : Disjoint (SmoothModelGrope4D.bodyCarrier G5') (range (OG.b_W k).map) := by
    rw [disjoint_left]; rintro x hx ⟨p, rfl⟩
    let q : outerCollarAnnulus := ⟨p.1, by change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩
    have hq : 1 / 2 < ‖(q.1.1 : Euc2)‖ := by change 1 / 2 < ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num
    rw [← C₀.outer_eq p] at hx; exact disjoint_left.mp hBodyClear ⟨hx, p1bStep2_outerPoint_not_seam C₀ q hq⟩ ⟨q, hq.le, rfl⟩
  let Z_foreign : Set M := ⋃ l : OG.κ, if l ≠ k then range (D.Q.dual l).framing else ∅
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hZfor_cl : IsClosed Z_foreign :=
    (D.hNlf.subset fun l => by split_ifs; exact (D.Q.dual_sub l).trans interior_subset; exact empty_subset _).isClosed_iUnion fun l => by
      split_ifs; exact (isCompact_range (D.Q.dual l).framing.continuous).isClosed; exact isClosed_empty
  let Ω_k : Set M := H5.U k \ Z_foreign
  have hΩ_open : IsOpen Ω_k := (H5.U_open k).sdiff hZfor_cl
  have hBody_sub_Ω : SmoothModelGrope4D.bodyCarrier G5' ⊆ Ω_k := fun x hx => by
    have hInG5 : x ∈ SmoothModelGrope4D.carrier (H5.G5 k) := Or.inl (hBody_sub hx)
    refine ⟨H5.carrier_sdiff_sub k ⟨hInG5, fun hb => disjoint_left.mp hOldB_disj_body hx hb⟩, fun hz => ?_⟩
    obtain ⟨l, hl⟩ := mem_iUnion.mp hz
    by_cases hlk : l = k
    · simp [hlk] at hl
    · simp only [hlk, ne_eq, not_false_eq_true, ↓reduceIte] at hl; exact disjoint_left.mp (H5.dual_foreign_clear l k hlk) hl hInG5
  have hDualk_cl : IsClosed (range (D.Q.dual k).framing) := (isCompact_range (D.Q.dual k).framing.continuous).isClosed
  let Ω_int : Set M := Ω_k \ (range (D.Q.dual k).framing ∪ K_ann_closed)
  have hΩint_open : IsOpen Ω_int := hΩ_open.sdiff (hDualk_cl.union hKann_cpt.isClosed)
  -- Step 4: Realize 5-level `.uncapped` body `B`, compute `ρ_sites` & `ρ_min`.
  obtain ⟨B⟩ := p1bStep2_exists_bodyStagesChartD G5' (U_body := Ω_k) hΩ_open hBody_sub_Ω
  obtain ⟨r₁B, kidB, hBeq, _⟩ := p1bStep2_hasLevels_replicate_succ_attach B.hasLevels
  obtain ⟨ρ_sites, _, hρsites_lt, hρsites_bound⟩ := p1bStep2_exists_sites_doubleDisk_bound r₁B.surface.sites
  let K_in_bad : Set M :=
    (S1.baseMap '' (handleToEuc4 '' (PD1 ∩ {p : StandardHandle | ‖(D.Q.diskReparam k).symm p.1.1‖ ≤ 1 / 2 - δ_push}))) ∪
      (⋃ j, S1.torusMap j '' modelPuncturedTorus4D)
  have hKin_cl : IsClosed K_in_bad := by
    have hcl1 : IsClosed {p : StandardHandle | ‖(D.Q.diskReparam k).symm p.1.1‖ ≤ 1 / 2 - δ_push} :=
      isClosed_le ((D.Q.diskReparam k).symm.continuous.comp (continuous_subtype_val.comp continuous_fst)).norm continuous_const
    have hc1 : IsCompact (S1.baseMap '' (handleToEuc4 '' (PD1 ∩ {p : StandardHandle | ‖(D.Q.diskReparam k).symm p.1.1‖ ≤ 1 / 2 - δ_push}))) :=
      (((isCompact_puncturedDiscBase S1.toThickened.genus S1.genus_pos).inter_right hcl1).image
        (continuous_euc2ProdToEuc4.comp (continuous_subtype_val.prodMap continuous_subtype_val))).image_of_continuousOn
        (S1.contMDiffOn_baseMap.continuousOn.mono ((image_mono inter_subset_left).trans S1.base_subset_dom))
    have hc2 : IsCompact (⋃ j, S1.torusMap j '' modelPuncturedTorus4D) :=
      isCompact_iUnion fun j => isCompact_modelPuncturedTorus4D.image_of_continuousOn ((S1.contMDiffOn_torusMap j).continuousOn.mono (S1.torus_subset_dom j))
    exact hc1.isClosed.union hc2.isClosed
  have hKin_disj_broot : Disjoint K_in_bad (range b_root.map) := by
    rw [disjoint_left]; rintro x (hx1 | hx2) ⟨p, rfl⟩
    · obtain ⟨_, ⟨q, ⟨hq, hqn⟩, rfl⟩, hEq⟩ := hx1
      let q2 : StandardHandle := (⟨D.Q.diskReparam k ((1 / 2 - δ : ℝ) • p.1.1.1),
        (D.Q.diskReparam_closed k).le (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp p.2, mul_one]; linarith)))⟩, p.1.2)
      have hq2_mem : q2 ∈ PD1 := fun j => by
        by_contra! hlt
        have hp := hPunc2 j ((1 / 2 - δ : ℝ) • p.1.1.1) hlt.le
        rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp p.2, mul_one] at hp; linarith
      have hq1 : q.1.1 = D.Q.diskReparam k ((1 / 2 - δ : ℝ) • p.1.1.1) := by
        simpa [handleToEuc4, q2] using congrArg (fun z => (euc4ToEuc2Prod z).1) (S1.injOn_base ⟨q, hq, rfl⟩ ⟨q2, hq2_mem, rfl⟩ (hEq.trans (hb_root p)))
      change ‖(D.Q.diskReparam k).symm q.1.1‖ ≤ 1 / 2 - δ_push at hqn
      rw [hq1, (D.Q.diskReparam k).symm_apply_apply, norm_smul, Real.norm_of_nonneg (by linarith),
        mem_sphere_zero_iff_norm.mp p.2, mul_one] at hqn; dsimp [δ_push] at hqn; linarith
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hx2
      exact disjoint_left.mp (swarm_root_exactCollar_disjoint_tori D.Q k hδ hδq hPunc2 C₀ hC₀_eq j) ⟨oaiSeamPoint p, C₀.seam_eq p⟩ hj
  obtain ⟨ρ_min, _, hρ_lt, hS'_avoid_bad⟩ :=
    p1bStep2_exists_outer_radius_avoiding S' (hDualk_cl.union hKin_cl)
      (disjoint_union_left.mpr ⟨hC₀_dual.mono_right (by rintro _ ⟨p, rfl⟩; exact ⟨oaiSeamPoint p, C₀.seam_eq p⟩), hKin_disj_broot⟩)
  have hS'_in_pushBox (q : StandardHandle) (hq : ρ_min ≤ ‖(q.1 : Euc2)‖) :
      S'.baseMap (handleToEuc4 q) ∉ range (D.Q.dual k).framing ∧
      S'.baseMap (handleToEuc4 q) ∈ S1.baseMap '' (euc2ProdToEuc4 ''
        {p : Euc2 × Euc2 | 1 / 2 - δ_push ≤ ‖(D.Q.diskReparam k).symm p.1‖ ∧ ‖(D.Q.diskReparam k).symm p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1}) := by
    have hna := hS'_avoid_bad q hq
    refine ⟨fun hd => hna (Or.inl hd), ?_⟩
    have hq_pd : q ∈ puncturedDiscBase S'.toThickened.genus S'.genus_pos := fun j => by
      have h1 := norm_sub_norm_le q.1.1 (punctureCenter S'.toThickened.genus j)
      have h2 := punctureCenter_norm_add_radius_lt_quarter S'.genus_pos j
      change punctureRadius S'.toThickened.genus ≤ ‖q.1.1 - punctureCenter S'.toThickened.genus j‖; linarith
    have hmem : S'.baseMap (handleToEuc4 q) ∈ swarmRerootedRootCarrier D.Q k (1 / 2 - δ) := by
      rw [← hCut_S', S'.thickening_eq]; exact Or.inl ⟨handleToEuc4 q, ⟨q, hq_pd, rfl⟩, rfl⟩
    rcases hmem with ⟨_, ⟨z, ⟨hz_pd, hz_cut⟩, rfl⟩, hEq⟩ | htor
    · have hz_gt : 1 / 2 - δ_push < ‖(D.Q.diskReparam k).symm z.1.1‖ := by
        by_contra! hle; exact hna (Or.inr (Or.inl ⟨handleToEuc4 z, ⟨z, ⟨hz_pd, hle⟩, rfl⟩, hEq⟩))
      refine ⟨handleToEuc4 z, ⟨(z.1.1, z.2.1), ⟨hz_gt.le, ?_, mem_closedBall_zero_iff.mp z.2.2⟩, rfl⟩, hEq⟩
      change ‖(D.Q.diskReparam k).symm z.1.1‖ ≤ 1 / 2 - δ at hz_cut; linarith
    · exact (hna (Or.inr (Or.inr htor))).elim
  -- Step 5: Rim-clear incoming guard `(t₁, R')` with `max ρ_min ρ_sites < t₁ < 1` & trimmed collar `C_fin`.
  obtain ⟨t₁, R', ht₁q, ht₁_max, ht₁1, hR', hR'le, _, hLW, hLmod, _, hRim, hProd'⟩ :=
    p1bStep2_bodyD_exists_rimClear_guard B (max_lt hρ_lt hρsites_lt)
  have ht₁ρ : ρ_min < t₁ := (le_max_left _ _).trans_lt ht₁_max
  have ht₁s : ρ_sites < t₁ := (le_max_right _ _).trans_lt ht₁_max
  let L : Set complexTwoSpace := swarmIncomingGuard t₁ R'
  have hL_cpt : IsCompact L := swarmIncomingGuard_compact t₁ R'
  have hS'_N₀ : S'.toThickened.thickening ⊆ D.N₀ k := fun x hx => D.hGW_sub k (Or.inl (Or.inl (hS'_sub hx)))
  have hR'1 : 2 * R' ≤ 1 := by linarith [B.R_in_lt_quarter]
  obtain ⟨_, C_raw, _, hColProd, hFar_raw, hHalves_raw, hOut_raw⟩ :=
    swarm_exists_fullGuard_fixedCollar S' C₀ hS'_N₀ hC₀_N₀ (D.hN₀_disj k) hRootClear ht₁q ht₁1 hR' hR'1
  let t_fix : ℝ := (t₁ / 2 + 1 / 2) / 2
  have hrlo_ge : (1 / 4 : ℝ) ≤ t₁ / 2 := by linarith
  have hrlo_lt : t₁ / 2 < t_fix := by dsimp [t_fix]; linarith
  have htfix_le : t_fix ≤ 1 / 2 := by dsimp [t_fix]; linarith
  have htfix_lt : t_fix < 1 / 2 := by dsimp [t_fix]; linarith
  obtain ⟨b_fin, C_fin, hCfin_range, hCfin_fix, hCfin_halves⟩ := p1bStep2_trim_collar_inner C_raw hrlo_ge hrlo_lt htfix_le
  have hL_in_pushBox_and_body :
      B.Φ '' L ⊆ SmoothModelGrope4D.bodyCarrier G5' ∧
      B.Φ '' L ⊆ S1.baseMap '' (euc2ProdToEuc4 ''
        {p : Euc2 × Euc2 | 1 / 2 - δ_push ≤ ‖(D.Q.diskReparam k).symm p.1‖ ∧ ‖(D.Q.diskReparam k).symm p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1}) ∧
      B.Φ '' L ⊆ K_ann_closed := by
    have hEach : ∀ z ∈ L, B.Φ z ∈ SmoothModelGrope4D.bodyCarrier G5' ∧
        B.Φ z ∈ S1.baseMap '' (euc2ProdToEuc4 ''
          {p : Euc2 × Euc2 | 1 / 2 - δ_push ≤ ‖(D.Q.diskReparam k).symm p.1‖ ∧ ‖(D.Q.diskReparam k).symm p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1}) ∧
        B.Φ z ∈ K_ann_closed := fun z hz => by
      obtain ⟨u, v, hu, hu1, hv, rfl⟩ := p1bStep2_guard_decomp hR' hz
      rw [(hProd' u v hu hu1 hv).2.2, hStage_G5']
      have hv2 : ‖(2 * R') • v‖ ≤ 1 := by rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * R')]; nlinarith
      let qh : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨(2 * R') • v, mem_closedBall_zero_iff.mpr hv2⟩)
      have hqh_pd : qh ∈ puncturedDiscBase S'.toThickened.genus S'.genus_pos := fun j => by
        have h1 := norm_sub_norm_le u (punctureCenter S'.toThickened.genus j)
        have h2 := punctureCenter_norm_add_radius_lt_quarter S'.genus_pos j
        change punctureRadius S'.toThickened.genus ≤ ‖u - punctureCenter S'.toThickened.genus j‖; linarith
      obtain ⟨_, ⟨⟨pu, pv⟩, ⟨hp1, hp2, hp3⟩, rfl⟩, hEq⟩ := (hS'_in_pushBox qh (ht₁ρ.le.trans hu)).2
      have hpu_cl : pu ∈ ClosedD2 := (D.Q.diskReparam_closed k).le ⟨(D.Q.diskReparam k).symm pu, mem_closedBall_zero_iff.mpr hp2, (D.Q.diskReparam k).apply_symm_apply pu⟩
      let q1 : StandardHandle := (⟨pu, hpu_cl⟩, ⟨pv, mem_closedBall_zero_iff.mpr hp3⟩)
      have hq1_pd : q1 ∈ PD1 := fun j => by
        by_contra! hlt
        linarith [hδp_punc j ((D.Q.diskReparam k).symm pu) (by rw [(D.Q.diskReparam k).apply_symm_apply]; exact hlt.le)]
      exact ⟨Or.inl (Or.inl (hStage_G5'.symm ▸ (S'.thickening_eq ▸ Or.inl ⟨handleToEuc4 qh, ⟨qh, hqh_pd, rfl⟩, rfl⟩))),
        (hS'_in_pushBox qh (ht₁ρ.le.trans hu)).2,
        ⟨handleToEuc4 q1, ⟨q1, ⟨hq1_pd, by change 1 / 2 - 2 * δ_push ≤ _; linarith⟩, rfl⟩, hEq⟩⟩
    exact ⟨by rintro _ ⟨z, hz, rfl⟩; exact (hEach z hz).1, by rintro _ ⟨z, hz, rfl⟩; exact (hEach z hz).2.1,
      by rintro _ ⟨z, hz, rfl⟩; exact (hEach z hz).2.2⟩
  have hCfin_in_pushBox_and_dual :
      Disjoint (range (D.Q.dual k).framing) (range C_fin.collarMap) ∧
      range C_fin.collarMap ⊆ S1.toThickened.thickening ∧
      range C_fin.collarMap ⊆ S1.baseMap '' (euc2ProdToEuc4 ''
        {p : Euc2 × Euc2 | 1 / 2 - δ_push ≤ ‖(D.Q.diskReparam k).symm p.1‖ ∧ ‖(D.Q.diskReparam k).symm p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1}) ∧
      range C_fin.collarMap ⊆ C_fin.collarMap '' outerCollarClosedHalf ∪ B.Φ '' L ∧
      range C_fin.collarMap ⊆ K_ann_closed := by
    have hEach : ∀ y ∈ range C_fin.collarMap,
        y ∉ range (D.Q.dual k).framing ∧ y ∈ S1.toThickened.thickening ∧
        y ∈ S1.baseMap '' (euc2ProdToEuc4 ''
          {p : Euc2 × Euc2 | 1 / 2 - δ_push ≤ ‖(D.Q.diskReparam k).symm p.1‖ ∧ ‖(D.Q.diskReparam k).symm p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1}) ∧
        y ∈ C_fin.collarMap '' outerCollarClosedHalf ∪ B.Φ '' L ∧
        y ∈ K_ann_closed := fun y hy => by
      obtain ⟨p, hp_ge, rfl⟩ := hCfin_range hy
      by_cases hp_hi : 1 / 2 < ‖(p.1.1 : Euc2)‖
      · obtain ⟨q, hq_gt, hEq⟩ := hOut_raw p hp_hi
        have hOutM : C_raw.collarMap p ∈ C_fin.collarMap '' outerCollarClosedHalf := by
          rw [hCfin_halves]; exact ⟨p, hp_hi.le, rfl⟩
        rw [hEq] at hOutM ⊢
        refine ⟨fun hd => disjoint_left.mp hC₀_dual hd (mem_range_self q), hC₀_stage1 (mem_range_self q), ?_, Or.inl hOutM, hC₀_sub_Kann (mem_range_self q)⟩
        rw [hC₀_eq q]
        have hb := swarmFixedCollarRadius_bounds hδ q.2 (mem_closedBall_zero_iff.mp q.1.1.2)
        have hgt_r : 1 / 4 - δ / 2 < swarmFixedCollarRadius δ ‖(q.1.1 : Euc2)‖ := by
          have h := swarmFixedCollarRadius_strictMono hδ hq_gt
          rwa [show swarmFixedCollarRadius δ (1 / 2) = 1 / 4 - δ / 2 by rw [swarmFixedCollarRadius, ite_eq_left (by norm_num)]; ring] at h
        rw [← swarmFixedCollarCoord_norm hδ hδq q] at hb hgt_r
        let u := (2 : ℝ) • (swarmFixedCollarCoord δ q).1
        have hu_n : ‖u‖ = 2 * ‖(swarmFixedCollarCoord δ q).1‖ := by dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        refine ⟨euc2ProdToEuc4 (D.Q.diskReparam k u, (swarmFixedCollarCoord δ q).2),
          ⟨(D.Q.diskReparam k u, (swarmFixedCollarCoord δ q).2), ⟨?_, ?_, mem_closedBall_zero_iff.mp q.1.2.2⟩, rfl⟩, rfl⟩
        · rw [(D.Q.diskReparam k).symm_apply_apply]; dsimp [δ_push]; linarith [hgt_r, hu_n]
        · rw [(D.Q.diskReparam k).symm_apply_apply]; linarith [hb.2, hu_n]
      · have hp_le : ‖(p.1.1 : Euc2)‖ ≤ 1 / 2 := le_of_not_gt hp_hi
        have hp_ge' : t₁ / 2 ≤ ‖(p.1.1 : Euc2)‖ := hp_ge
        rw [hColProd p hp_ge' hp_le]
        let u := (2 : ℝ) • p.1.1.1; let v := (2 * R') • p.1.2.1
        have hu_n : ‖u‖ = 2 * ‖(p.1.1 : Euc2)‖ := by dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hv_le : ‖v‖ ≤ 1 := by dsimp [v]; rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * R')]; nlinarith [mem_closedBall_zero_iff.mp p.1.2.2]
        have hInL : S'.baseMap (euc2ProdToEuc4 (u, v)) ∈ B.Φ '' L := by
          obtain ⟨hzL, _, hEqB⟩ := hProd' u p.1.2.1 (by linarith [hu_n, hp_ge']) (by linarith [hu_n, hp_le]) (mem_closedBall_zero_iff.mp p.1.2.2)
          rw [hStage_G5'] at hEqB; exact ⟨_, hzL, hEqB⟩
        let qh : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (by linarith [hu_n, hp_le])⟩, ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩)
        have hbox := hS'_in_pushBox qh (by change ρ_min ≤ ‖u‖; linarith [hu_n, hp_ge', ht₁ρ])
        have hqh_pd : qh ∈ puncturedDiscBase S'.toThickened.genus S'.genus_pos := fun j => by
          have h1 := norm_sub_norm_le u (punctureCenter S'.toThickened.genus j)
          have h2 := punctureCenter_norm_add_radius_lt_quarter S'.genus_pos j
          change punctureRadius S'.toThickened.genus ≤ ‖u - punctureCenter S'.toThickened.genus j‖; linarith [hu_n, hp_ge', ht₁q]
        exact ⟨hbox.1, hS'_sub (S'.thickening_eq ▸ Or.inl ⟨handleToEuc4 qh, ⟨qh, hqh_pd, rfl⟩, rfl⟩), hbox.2,
          Or.inr hInL, hL_in_pushBox_and_body.2.2 hInL⟩
    exact ⟨disjoint_right.mpr fun y hy => (hEach y hy).1, fun y hy => (hEach y hy).2.1, fun y hy => (hEach y hy).2.2.1,
      fun y hy => (hEach y hy).2.2.2.1, fun y hy => (hEach y hy).2.2.2.2⟩
  -- Step 6: Build signed leaf caps & graft Stage 6 (exact mirror of `SixLevelReroot4D`).
  have hCap_open_int (i : GropeLeafCapIndex G5') :
      (gropeLeafCap G5' i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ Ω_int := by
    rintro y ⟨p, hp, rfl⟩; rw [hLeafFr i p]
    have hInG5 : (gropeLeafCap (H5.G5 k) (e_leaf i)).disc.framing p ∈ SmoothModelGrope4D.carrier (H5.G5 k) :=
      p1bStep2_gropeLeafCap_framing_sub_carrier (H5.G5 k) (e_leaf i) (mem_range_self p)
    have hNotBody : (gropeLeafCap (H5.G5 k) (e_leaf i)).disc.framing p ∉ SmoothModelGrope4D.bodyCarrier (H5.G5 k) :=
      fun hb => disjoint_left.mp (H5.cap_open_body k (e_leaf i) k) ⟨p, hp, rfl⟩ hb
    have hInU : (gropeLeafCap (H5.G5 k) (e_leaf i)).disc.framing p ∈ H5.U k :=
      H5.carrier_sdiff_sub k ⟨hInG5, fun hb => hNotBody (Or.inl (Or.inl ((H5.G5 k).stage.toThickened.bdry_subset hb)))⟩
    have hNotFor : (gropeLeafCap (H5.G5 k) (e_leaf i)).disc.framing p ∉ Z_foreign := fun hz => by
      obtain ⟨l, hl⟩ := mem_iUnion.mp hz
      by_cases hlk : l = k
      · simp [hlk] at hl
      · simp only [hlk, ne_eq, not_false_eq_true, ↓reduceIte] at hl; exact disjoint_left.mp (H5.dual_foreign_clear l k hlk) hl hInG5
    have hNotDual : (gropeLeafCap (H5.G5 k) (e_leaf i)).disc.framing p ∉ range (D.Q.dual k).framing := by
      rcases he : e_leaf i with ⟨j, s | s⟩
      · intro hd; exact disjoint_left.mp (H5.dual_higher_clear k j) hd (Or.inl (p1bStep2_gropeLeafCap_framing_sub_carrier ((H5.G5 k).childA j) s (mem_range_self p)))
      · intro hd; exact disjoint_left.mp (H5.dual_higher_clear k j) hd (Or.inr (p1bStep2_gropeLeafCap_framing_sub_carrier ((H5.G5 k).childB j) s (mem_range_self p)))
    exact ⟨⟨hInU, hNotFor⟩, fun h => h.elim hNotDual (fun hk => hNotBody (Or.inl (Or.inl (hSt1.symm ▸ hKann_sub_stage1 hk))))⟩
  have hSector_int (i : GropeLeafCapIndex G5') : gropeLeafSector G5' i false ⊆ Ω_int := fun y hy => by
    have hInΩ : y ∈ Ω_k := hBody_sub_Ω (gropeLeafSector_sub_body G5' i false hy)
    rw [hLeafSec i false] at hy
    rcases he : e_leaf i with ⟨j, s | s⟩
    · rw [he] at hy; have hsub := gropeLeafSector_sub_body ((H5.G5 k).childA j) s false hy
      exact ⟨hInΩ, fun h => h.elim (fun hd => disjoint_left.mp (H5.dual_higher_clear k j) hd (Or.inl (Or.inl hsub))) (fun hk => disjoint_left.mp (hChild_disj_Kann j) hk (Or.inl hsub))⟩
    · rw [he] at hy; have hsub := gropeLeafSector_sub_body ((H5.G5 k).childB j) s false hy
      exact ⟨hInΩ, fun h => h.elim (fun hd => disjoint_left.mp (H5.dual_higher_clear k j) hd (Or.inr (Or.inl hsub))) (fun hk => disjoint_left.mp (hChild_disj_Kann j) hk (Or.inr hsub))⟩
  have hSigned (s : B.tower.Terminal) :=
    p1bStep2_leaf_signed_cap B P.orient s
      (by rw [show (gropeLeafCap G5' (B.leafEquiv s)).disc.framing = (gropeLeafCap (H5.G5 k) (e_leaf (B.leafEquiv s))).disc.framing from DFunLike.ext _ _ fun p => hLeafFr _ p]
          exact (H5.cap_open_body k _ k).mono_right hBody_sub)
      (fun u hu v hv hne => by
        rw [show discCoreMap4D (gropeLeafCap G5' (B.leafEquiv s)).disc = discCoreMap4D (gropeLeafCap (H5.G5 k) (e_leaf (B.leafEquiv s))).disc from funext fun x => by
          change (gropeLeafCap G5' _).disc.extMap _ = (gropeLeafCap (H5.G5 k) _).disc.extMap _; rw [hLeafExt]]
        exact H5.cap_self_transverse k _ u hu v hv hne)
      (fun u v w h1 h2 => by
        have hEq : (gropeLeafCap G5' (B.leafEquiv s)).disc.core = (gropeLeafCap (H5.G5 k) (e_leaf (B.leafEquiv s))).disc.core :=
          DFunLike.ext _ _ fun x => hLeafFr _ (x, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [hEq] at h1 h2; exact H5.cap_no_triple k _ u v w h1 h2)
      (by change selfInterSignSum4D P.orient (gropeLeafCap G5' _).disc.extMap = 0; rw [hLeafExt]; exact H5.cap_balanced k _)
  choose K_col b_col D_cap hGerm_c hReg_c hOpen_c hTr_c hNoTriple_c hBal_c hCore_sub hOpenCore_sub using hSigned
  let K_base : Set complexTwoSpace := B.tower.support ∪ L
  have hK_cpt : IsCompact K_base := B.tower.compact_support.union hL_cpt
  have hK_subW : K_base ⊆ B.W := union_subset B.support_sub_W hLW
  obtain ⟨Umod, hUmod_o, hUmod_avoid, hUmod_pw, hUmod_disk⟩ :=
    l4Disk_separated_modelRooms_of_outletDisks B.tower L hL_cpt B.outletDisk B.outletDisk_diffeo B.outletDisk_germ
      (fun s => disjoint_union_right.mpr ⟨B.outletDisk_disj_body s, hLmod s⟩) B.outletDisk_pw_disjoint
  have hKM_cl : IsClosed (B.Φ '' K_base) := (hK_cpt.image_of_continuousOn (B.Φ_smooth.continuousOn.mono hK_subW)).isClosed
  let A_M (s : B.tower.Terminal) : Set M := (D_cap s).extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2)))
  have hAM_sub (s : B.tower.Terminal) : A_M s ⊆ Ω_int :=
    (hOpenCore_sub s).trans (union_subset (hCap_open_int (B.leafEquiv s)) (hSector_int (B.leafEquiv s)))
  have hAM_disj_KM (s : B.tower.Terminal) : Disjoint (A_M s) (B.Φ '' K_base) := by
    rw [image_union, disjoint_union_right]
    refine ⟨(disjoint_union_left.mpr ⟨?_, B.sector_disj (B.leafEquiv s)⟩).mono_left (hOpenCore_sub s),
      disjoint_left.mpr fun x hx hL => (hAM_sub s hx).2 (Or.inr (hL_in_pushBox_and_body.2.2 hL))⟩
    rw [show (gropeLeafCap G5' (B.leafEquiv s)).disc.framing = (gropeLeafCap (H5.G5 k) (e_leaf (B.leafEquiv s))).disc.framing from DFunLike.ext _ _ fun p => hLeafFr _ p]
    exact ((H5.cap_open_body k _ k).mono_right hBody_sub).mono_right B.body_image_sub
  have hAM_pair (s₁ s₂ : B.tower.Terminal) (hne : s₁ ≠ s₂) : Disjoint (closure (A_M s₁)) (A_M s₂) := by
    have hcl_sub : closure (A_M s₁) ⊆ range (gropeLeafCap G5' (B.leafEquiv s₁)).disc.framing ∪ gropeLeafSector G5' (B.leafEquiv s₁) true :=
      closure_minimal ((hOpenCore_sub s₁).trans (union_subset_union (image_subset_range _ _) (gropeLeafSector_strict_sub_closed G5' _)))
        ((isCompact_range (gropeLeafCap G5' _).disc.framing.continuous).union (gropeLeafSector_closed_compact G5' _)).isClosed
    refine (disjoint_left.mpr fun x hx₁ hx₂ => ?_).mono_left hcl_sub
    have hx₂' := hOpenCore_sub s₂ hx₂
    have hne_i : B.leafEquiv s₁ ≠ B.leafEquiv s₂ := B.leafEquiv.injective.ne hne
    have hne_e : e_leaf (B.leafEquiv s₁) ≠ e_leaf (B.leafEquiv s₂) := e_leaf.injective.ne hne_i
    have hcap_pair : Disjoint (range (gropeLeafCap G5' (B.leafEquiv s₁)).disc.framing) (range (gropeLeafCap G5' (B.leafEquiv s₂)).disc.framing) := by
      rw [show (gropeLeafCap G5' (B.leafEquiv s₁)).disc.framing = (gropeLeafCap (H5.G5 k) (e_leaf (B.leafEquiv s₁))).disc.framing from DFunLike.ext _ _ fun p => hLeafFr _ p,
        show (gropeLeafCap G5' (B.leafEquiv s₂)).disc.framing = (gropeLeafCap (H5.G5 k) (e_leaf (B.leafEquiv s₂))).disc.framing from DFunLike.ext _ _ fun p => hLeafFr _ p]
      exact H5.cap_pw (show (⟨k, e_leaf (B.leafEquiv s₁)⟩ : Σ l, GropeLeafCapIndex (H5.G5 l)) ≠ ⟨k, e_leaf (B.leafEquiv s₂)⟩ from fun h => hne_e (by simpa using h))
    rcases hx₁ with hc₁ | hs₁ <;> rcases hx₂' with hc₂ | hs₂
    · exact disjoint_left.mp hcap_pair hc₁ (image_subset_range _ _ hc₂)
    · have hbd := gropeLeafSector_sub_body G5' _ false hs₂
      rcases swarm_cap_frame_sub_open_union_boundary (gropeLeafCap G5' (B.leafEquiv s₁)).disc hc₁ with hop | hbdry
      · rw [show (gropeLeafCap G5' (B.leafEquiv s₁)).disc.framing = (gropeLeafCap (H5.G5 k) (e_leaf (B.leafEquiv s₁))).disc.framing from DFunLike.ext _ _ fun p => hLeafFr _ p] at hop
        exact disjoint_left.mp ((H5.cap_open_body k _ k).mono_right hBody_sub) hop hbd
      · exact disjoint_left.mp (gropeLeafSector_disjoint_other_closed G5' hne_i.symm) hs₂ (gropeLeafSector_boundary G5' _ hbdry)
    · have hbd := gropeLeafSector_sub_body G5' _ true hs₁
      rw [show (gropeLeafCap G5' (B.leafEquiv s₂)).disc.framing = (gropeLeafCap (H5.G5 k) (e_leaf (B.leafEquiv s₂))).disc.framing from DFunLike.ext _ _ fun p => hLeafFr _ p] at hc₂
      exact disjoint_left.mp ((H5.cap_open_body k _ k).mono_right hBody_sub) hc₂ hbd
    · exact disjoint_left.mp (gropeLeafSector_disjoint_other_closed G5' hne_i.symm) hs₂ hs₁
  obtain ⟨Vraw, hVraw_o, hVraw_sub, hVraw_avoid, hVraw_pw⟩ :=
    exists_separated_open_nbhds_of_closure_disjoint_A8 hKM_cl A_M hAM_disj_KM hAM_pair
  let Vt (s : B.tower.Terminal) := Vraw s ∩ Ω_int
  have hVt_o (s : B.tower.Terminal) : IsOpen (Vt s) := (hVraw_o s).inter hΩint_open
  have hCore_Ω (s : B.tower.Terminal) : range (D_cap s).core ⊆ Ω_k :=
    (hCore_sub s).trans (union_subset ((hCap_open_int (B.leafEquiv s)).trans sdiff_subset) ((B.leafAtlas s).S_sub_body.trans hBody_sub_Ω))
  have hCore_Vt (s : B.tower.Terminal) (u : Euc2) (hu : ‖u‖ < 1) : (D_cap s).extMap (euc2ProdToEuc4 (u, 0)) ∈ Vt s :=
    ⟨hVraw_sub s ⟨_, ⟨(u, 0), ⟨mem_ball_zero_iff.mpr hu, rfl⟩, rfl⟩, rfl⟩, hAM_sub s ⟨_, ⟨(u, 0), ⟨mem_ball_zero_iff.mpr hu, rfl⟩, rfl⟩, rfl⟩⟩
  have hex_stage (s : B.tower.Terminal) :
      ∃ (S : SwarmLevel4StageChart (B.tower.terminalBoundary s) B.Φ (B.outletDisk s) (Umod s) Ω_k (Vt s) 1 1)
        (D_st : S.stage.Outlet → ambientSelfMap),
        (∀ i, DiffeoOn (D_st i) (zeroSlice closedUnitDisk)) ∧ (∀ i, SameBoundaryGerm (D_st i) (S.stage.outletCircle i).chart) ∧
        (∀ i, D_st i '' zeroSlice (ball (0 : ℂ) 1) ⊆ Umod s) ∧ (∀ i, Disjoint (D_st i '' zeroSlice (ball (0 : ℂ) 1)) S.stage.support) ∧
        Pairwise (fun i₁ i₂ => Disjoint (D_st i₁ '' zeroSlice (ball (0 : ℂ) 1)) (D_st i₂ '' zeroSlice (ball (0 : ℂ) 1))) := by
    obtain ⟨stage, W, Φ, D_st, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _, hd1, hd2, hd3, hd4, hd5⟩ :=
      l4BodyPush_kinkyDisc_stage_in_outletDisk_with_outlets P.orient (D_cap s)
        (fun u hu => hReg_c s (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)) (hOpen_c s) (hTr_c s) (hNoTriple_c s) (hBal_c s)
        hΩ_open (hCore_Ω s) (hVt_o s) (hCore_Vt s) (B.tower.terminalBoundary s) B.Φ (hGerm_c s)
        (B.outletDisk s) (B.outletDisk_diffeo s) (B.outletDisk_germ s) zero_lt_one zero_lt_one (hUmod_o s) (hUmod_disk s)
    exact ⟨⟨stage, W, Φ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩, D_st, hd1, hd2, hd3, hd4, hd5⟩
  choose S6 D_st hDst1 hDst2 hDst3 hDst4 hDst5 using hex_stage
  let child6 (s : B.tower.Terminal) : Tower := Tower.attach (S6 s).stage (fun o => Tower.terminal ((S6 s).stage.outletCircle o))
  let T6_tower : Tower := B.tower.extend child6
  have hB_hl_cons : B.tower.HasLevels (.uncapped :: List.replicate 4 .uncapped) := B.hasLevels
  obtain ⟨W6, Φ6, φ6, D_out6, hAdm6, hLvl6, hNon6, hAtt6, hSupp6, hInt6, hW6o, hV6o, hBase6,
      hImg6, hφ6, hCd6, hBij6, hInv6, hEq6, _, _, hStage6V, hDo1, hDo2, hDo3, hDo4⟩ :=
    p1bStep2_graft_with_outlets B.tower B.admissible hB_hl_cons B.allUncappedNonempty B.openW B.Φ B.Φ_smooth B.Φ_bij B.injOn_Φ
      L hL_cpt hK_subW Ω_k (by rintro _ ⟨z, hz, rfl⟩; exact B.V_sub_U (B.Φ_mapsTo_V hz))
      B.outletDisk Umod Vt hUmod_o hUmod_avoid hUmod_pw hVt_o
      (fun s => (hVraw_avoid s).mono_left inter_subset_left) (fun _ _ hne => (hVraw_pw hne).mono inter_subset_left inter_subset_left)
      (fun _ => 1) (fun _ => 1) S6 D_st hDst1 hDst2 hDst3 hDst4 hDst5
  obtain ⟨U_mod6, hUm6_o, hUm6_avoid, hUm6_pw, hUm6_disk⟩ :=
    l4Disk_separated_modelRooms_of_outletDisks T6_tower L hL_cpt D_out6 hDo1 hDo2 hDo3 hDo4
  have hInj6 : InjOn Φ6 W6 := fun x hx y hy hEq =>
    congrArg Subtype.val (φ6.symm.injective (Subtype.ext ((hφ6 ⟨x, hx⟩).symm.trans (hEq.trans (hφ6 ⟨y, hy⟩)))))
  -- Step 7: Verify `product_eq`, `base_clear`, dual clearances, AND the 3 new rim/higher-stage properties!
  have hProd6 (p : outerCollarAnnulus) (hp : t_fix ≤ ‖(p.1.1 : Euc2)‖) (hq : ‖(p.1.1 : Euc2)‖ ≤ 1 / 2) :
      let z := T6_tower.attachingBoundary.chart ((2 : ℝ) • oaiEuc2Iso p.1.1.1, R' • oaiEuc2Iso p.1.2.1)
      z ∈ L ∧ Φ6 z = C_fin.collarMap p := by
    let u := (2 : ℝ) • p.1.1.1
    have hu : t₁ ≤ ‖u‖ := by dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
    have hu1 : ‖u‖ ≤ 1 := by dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
    obtain ⟨hz, hchart, hEq⟩ := hProd' u p.1.2.1 hu hu1 (mem_closedBall_zero_iff.mp p.1.2.2)
    have hchart' : T6_tower.attachingBoundary.chart (oaiEuc2Iso u, R' • oaiEuc2Iso p.1.2.1) = (oaiEuc2Iso u, R' • oaiEuc2Iso p.1.2.1) := hAtt6.symm ▸ hchart
    change T6_tower.attachingBoundary.chart ((2 : ℝ) • oaiEuc2Iso p.1.1.1, R' • oaiEuc2Iso p.1.2.1) ∈ L ∧ _
    rw [← oaiEuc2Iso.map_smul (2 : ℝ) p.1.1.1, hchart']
    exact ⟨hz, by rw [hEq6 (Or.inr hz), hEq, hStage_G5', hCfin_fix p hp, hColProd p (hrlo_lt.le.trans hp) hq]⟩
  have hBaseClear6 : Disjoint (Φ6 '' T6_tower.interiorSupport) (C_fin.collarMap '' outerCollarClosedHalf) := by
    rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨p, hp, he⟩
    have hxW := hBase6 (Or.inl (T6_tower.nostrict hx))
    have hC₀mem : Φ6 x ∈ C₀.collarMap '' outerCollarClosedHalf := hHalves_raw (hCfin_halves ▸ ⟨p, hp, he⟩)
    by_cases hxB : x ∈ B.tower.interiorSupport
    · have hΦB := hEq6 (Or.inl (B.tower.nostrict hxB))
      have hGB : Φ6 x ∈ SmoothModelGrope4D.bodyCarrier G5' := hΦB.symm ▸ B.body_image_sub (mem_image_of_mem _ (B.tower.nostrict hxB))
      have hbb : Φ6 x ∈ range b_root.map := by by_contra hn; exact disjoint_left.mp hBodyClear ⟨hGB, hn⟩ hC₀mem
      have hp1 : ‖(p.1.1 : Euc2)‖ = 1 / 2 := by
        rcases (show (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ from hp).eq_or_lt with hh | hh
        · exact hh.symm
        · obtain ⟨q, hq, hEq⟩ := hOut_raw p hh
          exact (p1bStep2_outerPoint_not_seam C₀ q hq ((he.symm.trans ((hCfin_fix p (htfix_le.trans hh.le)).trans hEq)) ▸ hbb)).elim
      have hPval := hProd6 p (by rw [hp1]; exact htfix_le) hp1.le
      let z : complexTwoSpace := ((2 : ℝ) • oaiEuc2Iso p.1.1.1, R' • oaiEuc2Iso p.1.2.1)
      have hzNorm : ‖z.1‖ = 1 := by
        change ‖(2 : ℝ) • oaiEuc2Iso p.1.1.1‖ = 1
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), LinearIsometryEquiv.norm_map, hp1]; norm_num
      have hzEq : T6_tower.attachingBoundary.chart z = z := by
        have h := (hProd' ((2 : ℝ) • p.1.1.1) p.1.2.1
          (by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hp1]; linarith)
          (by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hp1]; norm_num)
          (mem_closedBall_zero_iff.mp p.1.2.2)).2.1
        rw [hAtt6]; rwa [LinearIsometryEquiv.map_smul] at h
      change T6_tower.attachingBoundary.chart z ∈ L ∧ Φ6 (T6_tower.attachingBoundary.chart z) = C_fin.collarMap p at hPval
      rw [hzEq] at hPval
      exact hRim z hPval.1 hzNorm ((hInj6 (hBase6 (Or.inr hPval.1)) hxW (hPval.2.trans he)).symm ▸ hxB)
    · rw [hInt6] at hx
      rcases hx with h1 | h2
      · exact (hxB h1).elim
      · obtain ⟨s, hs⟩ := mem_iUnion.mp h2
        exact (hStage6V s (mem_image_of_mem _ hs)).2.2 (Or.inr (hC₀_sub_Kann (image_subset_range _ _ hC₀mem)))
  let T6 : P1BDirectRerootedSixLevel D H5.U k :=
    { tower := T6_tower, admissible := hAdm6, levels := hLvl6, uncapped_nonempty := hNon6,
      W := W6, Φ := Φ6, chart := φ6, openW := hW6o, openV := hV6o, chart_eq := hφ6,
      smooth := hCd6, regular := hBij6, injective := hInj6, L := L, compactL := hL_cpt,
      base_sub := hBase6, image_sub := hImg6.trans sdiff_subset, innerBoundary := b_fin, collar := C_fin,
      collar_sub_stage1 := hCfin_in_pushBox_and_dual.2.1, R := R', R_pos := hR', t₀ := t_fix, t₀_lt := htfix_lt,
      product_eq := hProd6,
      old_inner_far := fun x hx => by
        obtain ⟨p, hp, he⟩ := hFar₀ hx
        exact ⟨p, hp, (hCfin_fix p (by linarith [hp.1])).trans ((hFar_raw p hp.1).trans he)⟩,
      base_clear := hBaseClear6, D_o := D_out6, U_mod := U_mod6, D_diffeo := hDo1, D_germ := hDo2,
      model_open := hUm6_o, model_disk := hUm6_disk, model_avoid := hUm6_avoid, model_pair := hUm6_pw }
  have hΦ6_L_eq : Φ6 '' L = B.Φ '' L := image_congr fun z hz => hEq6 (Or.inr hz)
  have hΦ6_L_sub_pushBox : Φ6 '' L ⊆ S1.baseMap '' (euc2ProdToEuc4 ''
      {p : Euc2 × Euc2 | 1 / 2 - δ_push ≤ ‖(D.Q.diskReparam k).symm p.1‖ ∧ ‖(D.Q.diskReparam k).symm p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1}) :=
    hΦ6_L_eq.symm ▸ hL_in_pushBox_and_body.2.1
  have hColL_sub_Kann : range C_fin.collarMap ∪ Φ6 '' L ⊆ K_ann_closed :=
    union_subset hCfin_in_pushBox_and_dual.2.2.2.2 (hΦ6_L_eq.symm ▸ hL_in_pushBox_and_body.2.2)
  have hExtEq : T6.tower = Tower.attach r₁B (fun o => (kidB o).extend (fun t => child6 (hBeq.symm ▸ ⟨o, t⟩))) :=
    p1bStep2_tower_extend_attach_eq hBeq child6
  -- Shared decomposition for every higher-stage point `x ∈ (h₁ i).support`:
  have hHigher_decomp (i : r₁B.Outlet) (x : complexTwoSpace)
      (hx : x ∈ ((kidB i).extend (fun t => child6 (hBeq.symm ▸ ⟨i, t⟩))).support) :
      x ∈ (kidB i).support ∪ ⋃ t : (kidB i).Terminal, (S6 (hBeq.symm ▸ ⟨i, t⟩)).stage.interiorSupport := by
    rcases p1bStep2_tower_extend_support_sub (kidB i) _ hx with h1 | h2
    · exact Or.inl h1
    · obtain ⟨t, ht⟩ := mem_iUnion.mp h2
      let s : B.tower.Terminal := hBeq.symm ▸ ⟨i, t⟩
      have hcs : (child6 s).support = (S6 s).stage.support := by
        rw [Tower.support, union_eq_left]; exact iUnion_subset fun o => ((S6 s).stage.tips o).trans (S6 s).stage.nostrict
      rw [hcs] at ht
      by_cases hbd : x ∈ (S6 s).stage.surface.attachingBoundary.support
      · rw [(S6 s).model_germ.framedCircle_image_eq, p1bStep2_tower_terminalBoundary_attach hBeq i t] at hbd
        exact Or.inl ((kidB i).outlet_subset t hbd)
      · exact Or.inr (mem_iUnion.mpr ⟨t, (S6 s).stage.interiorSupport_eq.symm ▸ ⟨ht, hbd⟩⟩)
  have hDual_foreign : ∀ l, l ≠ k → Disjoint (range (D.Q.dual l).framing) T6.baseCarrier := fun l hlk =>
    disjoint_union_right.mpr
      ⟨disjoint_left.mpr fun y hy hT => (hImg6 (image_mono hBase6 hT)).2 (mem_iUnion.mpr ⟨l, by simp [hlk, hy]⟩),
       (H5.dual_foreign_clear l k hlk).mono_right (hCfin_in_pushBox_and_dual.2.1.trans fun x hx => Or.inl (Or.inl (Or.inl (hSt1.symm ▸ hx))))⟩
  have hDual_outPatch : Disjoint ((D.Q.dual k).framing '' {p : SphereS2 × ClosedD2 | p.1 ∉ range (D.Q.patch k)})
      (T6.Φ '' (T6.tower.support ∪ T6.L)) := by
    rw [disjoint_left]; rintro y hy ⟨x, hx, rfl⟩
    have hx' : x ∈ K_base ∪ ⋃ s, (S6 s).stage.interiorSupport := by
      change x ∈ T6_tower.support ∪ L at hx; rw [hSupp6] at hx
      rcases hx with (h1 | h2) | h3 <;> [exact Or.inl (Or.inl h1); exact Or.inr h2; exact Or.inl (Or.inr h3)]
    rcases hx' with hkb | hst
    · change Φ6 x ∈ _ at hy; rw [hEq6 hkb] at hy
      have hInG5 : B.Φ x ∈ SmoothModelGrope4D.carrier (H5.G5 k) := by
        rcases hkb with hb | hl
        · exact Or.inl (hBody_sub (B.body_image_sub (mem_image_of_mem _ hb)))
        · exact Or.inl (hBody_sub (hL_in_pushBox_and_body.1 (mem_image_of_mem _ hl)))
      exact disjoint_left.mp (H5.dual_outside_patch_clear k) hy hInG5
    · obtain ⟨s, hs⟩ := mem_iUnion.mp hst; exact (hStage6V s (mem_image_of_mem _ hs)).2.2 (Or.inl (image_subset_range _ _ hy))
  have hDual_higher : ∀ (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower), T6.tower = Tower.attach r₁ h₁ →
      ∀ i : r₁.Outlet, Disjoint (range (D.Q.dual k).framing) (T6.Φ '' (h₁ i).support) := by
    intro r₁ h₁ hEq i; cases (hEq.symm.trans hExtEq)
    rw [disjoint_left]; rintro _ hy ⟨x, hx, rfl⟩
    rcases hHigher_decomp i x hx with hkid | hst6
    · have hxInB : x ∈ B.tower.support := by rw [hBeq]; exact Tower.child_subset kidB i hkid
      change Φ6 x ∈ range (D.Q.dual k).framing at hy; rw [hEq6 (Or.inl hxInB)] at hy
      obtain ⟨j, hj⟩ := B.root_child_sub (m := 3) rfl r₁B kidB hBeq i
      rcases hj (mem_image_of_mem B.Φ hkid) with hc | ht
      · cases hf : i.1.2
        · rw [hf] at hc; rw [hcA_body j] at hc; exact disjoint_left.mp (H5.dual_higher_clear k _) hy (Or.inl (Or.inl hc))
        · rw [hf] at hc; rw [hcB_body j] at hc; exact disjoint_left.mp (H5.dual_higher_clear k _) hy (Or.inr (Or.inl hc))
      · rw [p1bStep2_stageEq_torus hStage_G5' j, hTorus_S'] at ht; exact disjoint_left.mp (p1bStep2_dual_disj_stage1_tori D.Q k _) hy ht
    · obtain ⟨t, ht⟩ := mem_iUnion.mp hst6; exact (hStage6V (hBeq.symm ▸ ⟨i, t⟩) (mem_image_of_mem _ ht)).2.2 (Or.inl hy)
  have hColL_higher : ∀ (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower), T6.tower = Tower.attach r₁ h₁ →
      ∀ i : r₁.Outlet, Disjoint (range T6.collar.collarMap ∪ T6.Φ '' T6.L) (T6.Φ '' (h₁ i).support) := by
    intro r₁ h₁ hEq i; cases (hEq.symm.trans hExtEq)
    rw [disjoint_left]; rintro _ hy ⟨x, hx, rfl⟩
    have hyK : Φ6 x ∈ K_ann_closed := hColL_sub_Kann hy
    rcases hHigher_decomp i x hx with hkid | hst6
    · have hxInB : x ∈ B.tower.support := by rw [hBeq]; exact Tower.child_subset kidB i hkid
      rw [hEq6 (Or.inl hxInB)] at hyK
      obtain ⟨j, hj⟩ := B.root_child_sub (m := 3) rfl r₁B kidB hBeq i
      rcases hj (mem_image_of_mem B.Φ hkid) with hc | ht
      · cases hf : i.1.2
        · rw [hf] at hc; rw [hcA_body j] at hc; exact disjoint_left.mp (hChild_disj_Kann _) hyK (Or.inl hc)
        · rw [hf] at hc; rw [hcB_body j] at hc; exact disjoint_left.mp (hChild_disj_Kann _) hyK (Or.inr hc)
      · rw [p1bStep2_stageEq_torus hStage_G5' j, hTorus_S'] at ht; exact disjoint_left.mp (hKann_disj_tori _) hyK ht
    · obtain ⟨t, ht⟩ := mem_iUnion.mp hst6; exact (hStage6V (hBeq.symm ▸ ⟨i, t⟩) (mem_image_of_mem _ ht)).2.2 (Or.inr hyK)
  have hGenEq : G5'.stage.toThickened.genus = S1.toThickened.genus := (congrArg (fun st => st.toThickened.genus) hStage_G5').trans hGenus_S'
  have hpc : ∀ {a b : ℕ} (h : a = b) (j : Fin a), punctureCenter a j = punctureCenter b (j.cast h) := by rintro _ _ rfl _; rfl
  have hPatch_iff : ∀ (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower), T6.tower = Tower.attach r₁ h₁ →
      ∀ (w v : Euc2), ‖w - D.Q.hitBase k‖ ≤ D.Q.patchRadius k → ‖v‖ ≤ 1 →
        ((D.G_W k).stage1.baseMap (euc2ProdToEuc4 (w, v)) ∈ T6.Φ '' r₁.surface.image ↔ v = 0) := by
    intro r₁ h₁ hEq w v hw hv; cases (hEq.symm.trans hExtEq)
    have hr₁_eq : T6.Φ '' r₁B.surface.image = B.Φ '' r₁B.surface.image :=
      image_congr fun x hx => hEq6 (Or.inl (hBeq.symm ▸ Or.inl (r₁B.support_of_single_sheet (by simp) ▸ hx)))
    rw [hr₁_eq]
    have hw_norm : ‖w‖ ≤ 1 := by
      calc ‖w‖ = ‖D.Q.hitBase k + (w - D.Q.hitBase k)‖ := by congr 1; abel
        _ ≤ ‖D.Q.hitBase k‖ + ‖w - D.Q.hitBase k‖ := norm_add_le _ _
        _ ≤ 1 := by linarith [D.Q.hit_room k]
    have hw_pd : ∀ j : Fin S1.toThickened.genus, punctureRadius S1.toThickened.genus < ‖w - punctureCenter S1.toThickened.genus j‖ := fun j => by
      have htri : ‖D.Q.hitBase k - punctureCenter S1.toThickened.genus j‖ ≤ ‖w - punctureCenter S1.toThickened.genus j‖ + ‖w - D.Q.hitBase k‖ := by
        simpa [sub_sub_sub_cancel_right] using norm_sub_le (w - punctureCenter S1.toThickened.genus j) (w - D.Q.hitBase k)
      linarith [D.Q.hit_avoids_punctures k j]
    have hw_memPD : (⟨w, mem_closedBall_zero_iff.mpr hw_norm⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩) ∈ PD1 := fun j => (hw_pd j).le
    have hNotTor : ∀ j : Fin S1.toThickened.genus, S1.baseMap (euc2ProdToEuc4 (w, v)) ∉ S1.torusMap j '' modelPuncturedTorus4D := fun j ht => by
      have hm : S1.baseMap (euc2ProdToEuc4 (w, v)) ∈ S1.baseMap '' (handleToEuc4 '' punctureSeam S1.toThickened.genus j) := by
        rw [← S1.base_inter_torus j]; exact ⟨⟨_, ⟨_, hw_memPD, rfl⟩, rfl⟩, ht⟩
      obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := hm
      have hz1 : z.1.1 = w := by
        simpa [handleToEuc4] using congrArg (fun x => (euc4ToEuc2Prod x).1)
          (S1.injOn_base ⟨z, punctureSeam_subset_puncturedDiscBase S1.genus_pos j hz, rfl⟩ ⟨_, hw_memPD, rfl⟩ he)
      have hz' : ‖w - punctureCenter S1.toThickened.genus j‖ = punctureRadius S1.toThickened.genus := by rw [← hz1]; exact hz
      linarith [hw_pd j, hz']
    have hw_cut : ‖(D.Q.diskReparam k).symm w‖ < 1 / 2 - 2 * δ := by
      let v_w : ClosedD2 := ⟨(D.Q.patchRadius k)⁻¹ • (w - D.Q.hitBase k), mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (D.Q.patchRadius_pos k).le), inv_mul_eq_div, div_le_one (D.Q.patchRadius_pos k)]; exact hw)⟩
      have hw_eq : D.Q.hitBase k + D.Q.patchRadius k • v_w.1 = w := by dsimp [v_w]; rw [smul_smul, mul_inv_cancel₀ (D.Q.patchRadius_pos k).ne', one_smul, add_sub_cancel]
      linarith [hw_eq ▸ hPatch4 v_w]
    constructor
    · intro hmem
      rcases B.root_surface_trichotomy r₁B kidB hBeq _ hmem with ⟨u, hu1, hup, hEqY⟩ | ⟨j, u, v', hu1, hup, hu_near, hv', hEqY⟩ | ⟨j, ht⟩
      · rw [hStage_G5', hS'_base] at hEqY
        obtain ⟨hHc1, hHcp⟩ := hS'_pd u hu1 fun l => by have h1 := hup (l.cast hGenEq.symm); rw [← hpc hGenEq.symm l, hGenEq] at h1; exact h1
        let q_u : StandardHandle := (⟨H_c u, mem_closedBall_zero_iff.mpr hHc1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        simpa [handleToEuc4, q_u] using congrArg (fun x => (euc4ToEuc2Prod x).2) (S1.injOn_base ⟨_, hw_memPD, rfl⟩ ⟨q_u, hHcp, rfl⟩ hEqY)
      · rw [hStage_G5', hS'_base] at hEqY
        obtain ⟨hHc1, hHcp⟩ := hS'_pd u hu1 fun l => by have h1 := hup (l.cast hGenEq.symm); rw [← hpc hGenEq.symm l, hGenEq] at h1; exact h1
        let q_u : StandardHandle := (⟨H_c u, mem_closedBall_zero_iff.mpr hHc1⟩, ⟨v', mem_closedBall_zero_iff.mpr hv'⟩)
        have hw_eq : w = H_c u := by simpa [handleToEuc4, q_u] using congrArg (fun x => (euc4ToEuc2Prod x).1) (S1.injOn_base ⟨_, hw_memPD, rfl⟩ ⟨q_u, hHcp, rfl⟩ hEqY)
        let j1 : Fin S1.toThickened.genus := j.cast hGenEq
        have hshr := hS'_shrink j1 u (by dsimp [j1]; rw [← hpc hGenEq j, ← hGenEq]; exact hu_near)
        have htri : ‖D.Q.hitBase k - punctureCenter S1.toThickened.genus j1‖ ≤ ‖H_c u - punctureCenter S1.toThickened.genus j1‖ + ‖w - D.Q.hitBase k‖ := by
          rw [← hw_eq]; simpa [sub_sub_sub_cancel_right] using norm_sub_le (w - punctureCenter S1.toThickened.genus j1) (w - D.Q.hitBase k)
        exfalso; linarith [D.Q.hit_avoids_punctures k j1]
      · rw [p1bStep2_stageEq_torus hStage_G5' j, hTorus_S'] at ht; exact (hNotTor _ ht).elim
    · rintro rfl
      obtain ⟨hHc1, hHcFar⟩ := hS'_patchFar w hw hw_cut
      have hBmem := B.root_surface_contains_far_base r₁B kidB hBeq (H_c.symm w) hHc1.le fun j => by
        have h1 := hHcFar (j.cast hGenEq); rw [← hpc hGenEq j, ← hGenEq] at h1; exact h1
      rw [hStage_G5', hS'_base, H_c.apply_symm_apply] at hBmem; exact hBmem
  have hStage1_rim_iff : ∀ (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower), T6.tower = Tower.attach r₁ h₁ →
      ∀ x ∈ r₁.surface.sites.surface,
        T6.Φ (r₁.surface.parametrization x) ∈ range T6.collar.collarMap ∪ T6.Φ '' T6.L ↔
        ∃ z ∈ r₁.surface.sites.puncturedDisk, t₁ ≤ ‖z‖ ∧ x = r₁.surface.sites.planeInclusion z := by
    intro r₁ h₁ hEq x hx; cases (hEq.symm.trans hExtEq)
    have hAttB : B.tower.attachingBoundary = r₁B.surface.attachingBoundary := by
      have : ∀ (Tb : Tower), Tb = Tower.attach r₁B kidB → Tb.attachingBoundary = r₁B.surface.attachingBoundary := by rintro _ rfl; rfl
      exact this B.tower hBeq
    have hx_img : r₁B.surface.parametrization x ∈ r₁B.surface.image := mem_image_of_mem _ hx
    have hx_supp : r₁B.surface.parametrization x ∈ T6_tower.support := by
      change r₁B.surface.parametrization x ∈ T6.tower.support
      rw [hExtEq, Tower.support, r₁B.support_of_single_sheet (by simp)]; exact Or.inl hx_img
    have hx_Bsupp : r₁B.surface.parametrization x ∈ B.tower.support := by
      rw [hBeq, Tower.support, r₁B.support_of_single_sheet (by simp)]; exact Or.inl hx_img
    constructor
    · intro hmem
      have hmem2 : Φ6 (r₁B.surface.parametrization x) ∈ C_fin.collarMap '' outerCollarClosedHalf ∪ Φ6 '' L := by
        rcases hmem with hC | hL
        · rcases hCfin_in_pushBox_and_dual.2.2.2.1 hC with hO | hBL
          · exact Or.inl hO
          · exact Or.inr (hΦ6_L_eq.symm ▸ hBL)
        · exact Or.inr hL
      rcases hmem2 with hOut | hInL
      · have hnotInt : r₁B.surface.parametrization x ∉ T6_tower.interiorSupport := fun hi =>
          disjoint_left.mp hBaseClear6 (mem_image_of_mem Φ6 hi) hOut
        have hOnBdy : r₁B.surface.parametrization x ∈ r₁B.surface.attachingBoundary.support := by
          rw [← hAttB, ← hAtt6]; exact by_contra fun hnb => hnotInt ⟨hx_supp, hnb⟩
        obtain ⟨⟨z, w⟩, hzw, hEqz⟩ := hOnBdy
        obtain ⟨hz1, rfl⟩ := attachingCircle_iff.mp hzw
        have hz_pd : z ∈ r₁B.surface.sites.puncturedDisk := ⟨mem_closedUnitDisk_iff.mpr hz1.le, by
          rw [r₁B.surface.sites.mem_puncturedPlane_iff]; intro p hp; by_contra! hlt
          have hlt2 := hρsites_bound p hp z (ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr (by linarith)))
          linarith⟩
        have hz_surf : r₁B.surface.sites.planeInclusion z ∈ r₁B.surface.sites.surface :=
          r₁B.surface.sites.mem_surface_iff.mpr (Or.inl ⟨z, hz_pd, rfl⟩)
        have hEqp : r₁B.surface.parametrization (r₁B.surface.sites.planeInclusion z) = r₁B.surface.parametrization x := hEqz
        exact ⟨z, hz_pd, by linarith, (r₁B.surface.embeddingOn_parametrization.injOn hz_surf hx hEqp).symm⟩
      · obtain ⟨yL, hyL, hyEq⟩ := hInL
        have hxL : r₁B.surface.parametrization x ∈ L := (hInj6 (hBase6 (Or.inr hyL)) (hBase6 (Or.inl hx_supp)) hyEq).symm ▸ hyL
        obtain ⟨u, v, hu, hu1, hv, hxv⟩ := p1bStep2_guard_decomp hR' hxL
        obtain ⟨_, hchart_u, hPhi_u⟩ := hProd' u v hu hu1 hv
        have hPhi_eq : B.Φ (r₁B.surface.parametrization x) = S'.baseMap (euc2ProdToEuc4 (u, (2 * R') • v)) := by
          rw [hxv, hPhi_u, hStage_G5']
        have hS'_mem : S'.baseMap (euc2ProdToEuc4 (u, (2 * R') • v)) ∈ B.Φ '' r₁B.surface.image :=
          hPhi_eq ▸ mem_image_of_mem B.Φ hx_img
        have hv2 : ‖(2 * R') • v‖ ≤ 1 := by rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * R')]; nlinarith
        have hu_far : ∀ j : Fin S'.toThickened.genus, (15 / 8 : ℝ) * punctureRadius S'.toThickened.genus < ‖u - punctureCenter S'.toThickened.genus j‖ := fun j => by
          have h1 := norm_sub_norm_le u (punctureCenter S'.toThickened.genus j)
          have h2 := punctureCenter_norm_add_radius_lt_quarter S'.genus_pos j
          have h3 : 0 ≤ ‖punctureCenter S'.toThickened.genus j‖ := norm_nonneg _
          have h4 : 0 < punctureRadius S'.toThickened.genus := punctureRadius_pos S'.genus_pos
          linarith
        let qu : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨(2 * R') • v, mem_closedBall_zero_iff.mpr hv2⟩)
        have hqu_pd : qu ∈ puncturedDiscBase S'.toThickened.genus S'.genus_pos := fun j => by
          change punctureRadius S'.toThickened.genus ≤ ‖u - punctureCenter S'.toThickened.genus j‖
          linarith [hu_far j, punctureRadius_pos S'.genus_pos]
        have hG5'g : G5'.stage.toThickened.genus = S'.toThickened.genus := congrArg (fun st => st.toThickened.genus) hStage_G5'
        have hv_zero : v = 0 := by
          rcases B.root_surface_trichotomy r₁B kidB hBeq _ hS'_mem with ⟨u', hu'1, hu'p, hEqY⟩ | ⟨j, u', v', hu'1, hu'p, hu'_near, hv', hEqY⟩ | ⟨j, ht⟩
          · rw [hStage_G5'] at hEqY
            let qu' : StandardHandle := (⟨u', mem_closedBall_zero_iff.mpr hu'1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
            have hqu'_pd : qu' ∈ puncturedDiscBase S'.toThickened.genus S'.genus_pos := fun j => by
              have h1 := hu'p (j.cast hG5'g.symm); rw [← hpc hG5'g.symm j, hG5'g] at h1; exact h1
            have h2R : (2 * R') • v = 0 := by
              simpa [handleToEuc4, qu, qu'] using congrArg (fun z => (euc4ToEuc2Prod z).2) (S'.injOn_base ⟨qu, hqu_pd, rfl⟩ ⟨qu', hqu'_pd, rfl⟩ hEqY)
            exact (smul_eq_zero.mp h2R).resolve_left (by positivity)
          · rw [hStage_G5'] at hEqY
            let qu' : StandardHandle := (⟨u', mem_closedBall_zero_iff.mpr hu'1⟩, ⟨v', mem_closedBall_zero_iff.mpr hv'⟩)
            have hqu'_pd : qu' ∈ puncturedDiscBase S'.toThickened.genus S'.genus_pos := fun j => by
              have h1 := hu'p (j.cast hG5'g.symm); rw [← hpc hG5'g.symm j, hG5'g] at h1; exact h1
            have hu_eq : u = u' := by
              simpa [handleToEuc4, qu, qu'] using congrArg (fun z => (euc4ToEuc2Prod z).1) (S'.injOn_base ⟨qu, hqu_pd, rfl⟩ ⟨qu', hqu'_pd, rfl⟩ hEqY)
            let j' : Fin S'.toThickened.genus := j.cast hG5'g
            have hnear' : ‖u - punctureCenter S'.toThickened.genus j'‖ ≤ (15 / 8 : ℝ) * punctureRadius S'.toThickened.genus := by
              rw [hu_eq]; dsimp [j']; rw [← hpc hG5'g j, ← hG5'g]; exact hu'_near
            exact ((hu_far j').not_ge hnear').elim
          · rw [p1bStep2_stageEq_torus hStage_G5' j] at ht
            let j' : Fin S'.toThickened.genus := j.cast hG5'g
            have hm : S'.baseMap (handleToEuc4 qu) ∈ S'.baseMap '' (handleToEuc4 '' punctureSeam S'.toThickened.genus j') := by
              rw [← S'.base_inter_torus j']; exact ⟨⟨handleToEuc4 qu, ⟨qu, hqu_pd, rfl⟩, rfl⟩, ht⟩
            obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := hm
            have hz1 : z.1.1 = u := by
              simpa [handleToEuc4, qu] using congrArg (fun q => (euc4ToEuc2Prod q).1)
                (S'.injOn_base ⟨z, punctureSeam_subset_puncturedDiscBase S'.genus_pos j' hz, rfl⟩ ⟨qu, hqu_pd, rfl⟩ he)
            have hz' : ‖u - punctureCenter S'.toThickened.genus j'‖ = punctureRadius S'.toThickened.genus := by rw [← hz1]; exact hz
            exfalso; linarith [hu_far j', hz', punctureRadius_pos S'.genus_pos]
        subst hv_zero
        simp only [map_zero, smul_zero] at hxv hchart_u
        let z : ℂ := oaiEuc2Iso u
        have hz_norm : ‖z‖ = ‖u‖ := LinearIsometryEquiv.norm_map oaiEuc2Iso u
        have hz_pd : z ∈ r₁B.surface.sites.puncturedDisk := ⟨mem_closedUnitDisk_iff.mpr (hz_norm ▸ hu1), by
          rw [r₁B.surface.sites.mem_puncturedPlane_iff]; intro p hp; by_contra! hlt
          have hlt2 := hρsites_bound p hp z (ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr (by linarith)))
          linarith⟩
        have hz_surf : r₁B.surface.sites.planeInclusion z ∈ r₁B.surface.sites.surface :=
          r₁B.surface.sites.mem_surface_iff.mpr (Or.inl ⟨z, hz_pd, rfl⟩)
        have hEqp : r₁B.surface.parametrization (r₁B.surface.sites.planeInclusion z) = r₁B.surface.parametrization x := by
          rw [hxv]; change r₁B.surface.attachingBoundary.chart (z, 0) = (z, 0)
          rw [← hAttB]; exact hchart_u
        exact ⟨z, hz_pd, hz_norm.symm ▸ hu, (r₁B.surface.embeddingOn_parametrization.injOn hz_surf hx hEqp).symm⟩
    · rintro ⟨z, hz_pd, hzt, rfl⟩
      let u : Euc2 := oaiEuc2Iso.symm z
      have hu_n : ‖u‖ = ‖z‖ := LinearIsometryEquiv.norm_map oaiEuc2Iso.symm z
      obtain ⟨hzL, hchart_u, _⟩ := hProd' u 0 (hu_n.symm ▸ hzt) (hu_n.symm ▸ mem_closedUnitDisk_iff.mp hz_pd.1) (by simp)
      have huz : oaiEuc2Iso u = z := oaiEuc2Iso.apply_symm_apply z
      simp only [huz, map_zero, smul_zero] at hzL hchart_u
      have hEqp : r₁B.surface.parametrization (r₁B.surface.sites.planeInclusion z) = (z, 0) := by
        change r₁B.surface.attachingBoundary.chart (z, 0) = (z, 0); rw [← hAttB]; exact hchart_u
      exact Or.inr (hEqp ▸ mem_image_of_mem Φ6 hzL)
  exact ⟨{
    extra := {
      T6 := T6, invSmooth := hInv6, B_tower := B.tower, B_adm := B.admissible, B_levels := B.hasLevels,
      B_nonempty := B.allUncappedNonempty, stage6 := fun s => (S6 s).stage, tower_eq := rfl,
      hL_disj_stage6 := fun s => ((hUmod_avoid s).mono (S6 s).interior_model subset_union_right).symm,
      dual_foreign_clear := hDual_foreign, dual_collar_clear := hCfin_in_pushBox_and_dual.1,
      dual_outside_patch_clear := hDual_outPatch, dual_higher_clear := hDual_higher,
      δ_push := δ_push, hδ_push_pos := hδp_pos, hδ_push_lt := hδp_lt,
      hδ_push_punc := hδp_punc, hδ_push_patch := hδp_patch,
      collar_L_sub_pushBox := union_subset hCfin_in_pushBox_and_dual.2.2.1 hΦ6_L_sub_pushBox,
      stage6_int_disj_annulus := fun s => disjoint_left.mpr fun y hy hK => (hStage6V s hy).2.2 (Or.inr hK),
      stage1_patch_core_iff := hPatch_iff },
    t_rim := t₁, ht_rim_pos := by linarith, ht_rim_lt := ht₁1,
    collar_L_disj_higher := hColL_higher,
    stage1_sites_in_rim := fun r₁ h₁ hEq p hp z hz => by cases (hEq.symm.trans hExtEq); exact (hρsites_bound p hp z hz).trans ht₁s,
    stage1_collar_L_iff := hStage1_rim_iff }⟩

end SixLevelRim

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_exists_rerootedSixLevelRim
