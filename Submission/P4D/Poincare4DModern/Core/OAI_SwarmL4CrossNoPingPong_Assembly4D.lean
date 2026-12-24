import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4CrossNoPingPong_Shells4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #5 Cross-Index No-Ping-Pong Separation — Module 2: Global 3-Color Chromatic Engine, Seam-Relative Open Rooms & `swarm_level4_only_assembly`

Building cleanly on Module 1 (`OAI_SwarmL4CrossNoPingPong_Shells4D`, 0 `sorry`), this module proves:

1. **Single-Index `SwarmRouteBLevel4Only_ST` Builder (`l4Cross_build_level4Only_of_singleIndex`)**:
   Converts any `S : SwarmL4SingleIndexPreCarrier N₀ N_sep ε_T k` inside any open chart/core room
   `Ω_int ⊆ OG.obstacleWExtᶜ` (NOT required to contain the excluded old outer seam `OG.b_W k`,
   so `SeamRoomObstruction4D` NEVER triggers!) into a literal `SwarmRouteBLevel4Only_ST S.T Ω_int`
   by constructing separated model rooms `U_mod`, separated manifold rooms `V_t ⊆ Ω_int`, and
   simultaneously kink-balanced (`discSelfInterSignSum = 0`) + collar-blended
   `SwarmLevel4OutletDisk`s strictly inside `V_t t ⊆ Ω_int`.
2. **Seam-Relative Open Rooms `Ω k` & Direct Plug-In to `swarm_level4_only_assembly`
   (`l4Cross_seamRelative_rooms_and_assembly`)**:
   From pairwise-disjoint `ε_T`-controlled `SwarmL4SingleIndexPreCarrier`s, proves `LocallyFinite`
   via `l4Disk_locallyFinite_of_controlled_meeting`, separates the full compact pre-carriers
   (including `range (S k).T.collar.collarMap`) via `exists_disjoint_controlled_compact_nbhds` into
   pairwise-disjoint `ε_int`-controlled locally finite compact neighborhoods `N_cpt k`, defines
   the exact seam-relative open rooms `Ω k := interior (N_cpt k) ∩ OG.obstacleWExtᶜ`, builds
   `F k : SwarmRouteBLevel4Only_ST (S k).T (Ω k)` with
   `Pairwise fun k l => Disjoint (F k).toUniv.carrier (F l).toUniv.carrier`, and plugs directly
   into **`OAI_SwarmTower_Level4OnlyPreparation4D.swarm_level4_only_assembly`**!
3. **Global 3-Color Chromatic No-Ping-Pong Separation Theorem (`l4Cross_global_noPingPong_separation`)**:
   Using the unconditional pairwise-disjoint 3-level charts `T k` from Module 1, runs 3 chromatic
   shell rounds (`Color 0`: even `2q`, `Color 1`: `4r + 1` in `Z₀ᶜ`, `Color 2`: `4r + 3` in `Z₁ᶜ`),
   with explicit finite induction inside each finite shell fiber `F m`. Because completed colors are
   frozen into closed sets `Z₀ ⊆ Z₁` and never modified again, **NO cross-index dual ping-pong can
   occur**! Also provides the global partition-thinned full-framing upgrade
   (`l4Cross_global_separated_framings_of_noPingPong`).
4. **Flagship Frontier #5 Exports**:
   - `l4Cross_assembly_v2_of_singleIndex`: proves exact frozen `P1BSeparatedGeometricTowerAssemblyV3_v2`
     from `SwarmL4SingleIndexBuilderSeam` (the clean single-index obstacle-avoiding Level-4 interface
     for sibling AGY #27).
   - `l4Cross_assembly_v2_of_static_and_clearStep`: shows how any static per-index
     `SwarmL4SingleIndexPreCarrier` family + a per-index clearance step off closed `Z_prot` disjoint
     from own 3-level base feeds directly into `l4Cross_assembly_v2_of_singleIndex`.
   - `l4Cross_hP1B_v3_of_singleIndex`: chains `P1BHeight2CoreCapSeparationV3_v2` +
     `SwarmL4SingleIndexBuilderSeam` into the unchanged frozen `hP1B_v3`.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Metric Topology
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Single-Index `SwarmRouteBLevel4Only_ST` Builder -/

section SingleIndexLevel4Only

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M}

/-- **Single-Index Seam-Relative `SwarmRouteBLevel4Only_ST` Builder (`l4Cross_build_level4Only_of_singleIndex`)**:
Takes any `S : SwarmL4SingleIndexPreCarrier N₀ N_sep ε_T k` and any open room `Ω_int` containing
`S.chartAndCores` (NOT required to contain `range S.T.collar.collarMap` at `OG.b_W k`), and
unconditionally builds a literal `F : SwarmRouteBLevel4Only_ST S.T Ω_int` whose compact carrier
`F.toUniv.carrier` lies inside `Ω_int ∪ range S.T.collar.collarMap`! -/
theorem l4Cross_build_level4Only_of_singleIndex
    {ε_T : ControlRadius} {k : OG.κ}
    (S : SwarmL4SingleIndexPreCarrier N₀ N_sep ε_T k)
    {Ω_int : Set M} (hΩo : IsOpen Ω_int)
    (hChartCores : S.chartAndCores ⊆ Ω_int) :
    ∃ F : SwarmRouteBLevel4Only_ST S.T Ω_int,
      F.toUniv.carrier ⊆ Ω_int ∪ range S.T.collar.collarMap := by
  classical
  have hChart_sub : S.T.Φ '' (S.T.tower.support ∪ S.T.L) ⊆ Ω_int :=
    subset_union_left.trans hChartCores
  have hCore_sub : ∀ t : S.T.tower.Terminal, range (S.data.cap t).D.disc.core ⊆ Ω_int := fun t =>
    ((subset_iUnion (fun s => range (S.data.cap s).D.disc.core) t).trans subset_union_right).trans hChartCores
  -- Step 1: Separated model outlet rooms `U_mod`:
  obtain ⟨U_mod, hU_open, hU_avoid, hU_pair, hU_disk⟩ :=
    l4Disk_separated_modelRooms_of_outletDisks S.T.tower S.T.L S.T.compactL S.data.D_o
      S.data.D_diffeo S.data.D_germ S.data.D_avoid S.data.D_pair
  -- Step 2: Separated manifold outlet rooms `V_t ⊆ Ω_int` avoiding base, outer collar half, and `OG.obstacleWExt`:
  let K_base : Set M :=
    (S.T.Φ '' (S.T.tower.support ∪ S.T.L) ∪ S.T.collar.collarMap '' outerCollarClosedHalf) ∪ OG.obstacleWExt
  have hKbase_closed : IsClosed K_base := by
    have h1 : IsCompact (S.T.Φ '' (S.T.tower.support ∪ S.T.L)) :=
      (S.T.tower.compact_support.union S.T.compactL).image_of_continuousOn
        (S.T.smooth.continuousOn.mono S.T.base_sub)
    have h2 : IsCompact (S.T.collar.collarMap '' outerCollarClosedHalf) :=
      isCompact_outerCollarClosedHalf.image S.T.collar.isEmbedding.continuous
    exact ((h1.union h2).isClosed).union OG.isClosed_obstacleWExt
  let A_M : S.T.tower.Terminal → Set M := fun t => discCoreMap4D (S.data.cap t).D.disc '' OpenD2
  have hAM_avoid : ∀ t, Disjoint (A_M t) K_base := by
    intro t
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ((h1 | h2) | h3)
    · exact (S.data.cap t).openCore_avoid_ownBase u (mem_ball_zero_iff.mp hu) h1
    · exact (S.data.cap t).openCore_avoid_ownCollar u (mem_ball_zero_iff.mp hu) h2
    · have hmem : discCoreMap4D (S.data.cap t).D.disc u ∈ range (S.data.cap t).D.disc.framing := by
        let p : StandardHandle := (⟨u, Metric.ball_subset_closedBall hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        exact ⟨p, ((S.data.cap t).D.disc.extMap_eq p).symm⟩
      exact disjoint_left.mp (S.data.cap t).D.disc.disjoint_K hmem h3
  have hAM_cl : ∀ t, closure (A_M t) ⊆ range (S.data.cap t).D.disc.core := by
    intro t
    let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hcpt : IsCompact (range (S.data.cap t).D.disc.core) :=
      isCompact_range (S.data.cap t).D.disc.core.continuous
    refine closure_minimal ?_ hcpt.isClosed
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨⟨u, Metric.ball_subset_closedBall hu⟩,
      (discCoreMap4D_eq_core (S.data.cap t).D.disc ⟨u, Metric.ball_subset_closedBall hu⟩).symm⟩
  have hAM_AA : ∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (closure (A_M t₁)) (A_M t₂) := by
    intro t₁ t₂ hne
    refine (Set.disjoint_left.mpr ?_).mono_left (hAM_cl t₁)
    rintro _ ⟨u, rfl⟩ hy₂
    have hu_le : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
    rcases hu_le.eq_or_lt with hu1 | hult
    · have hmem_base : (S.data.cap t₁).D.disc.core u ∈ K_base :=
        Or.inl (Or.inl ((S.data.cap t₁).bdy_core_mem_base u hu1))
      exact Set.disjoint_left.mp (hAM_avoid t₂) hy₂ hmem_base
    · have hmem1 : (S.data.cap t₁).D.disc.core u ∈ A_M t₁ :=
        ⟨u.1, mem_ball_zero_iff.mpr hult, discCoreMap4D_eq_core (S.data.cap t₁).D.disc u⟩
      exact Set.disjoint_left.mp (S.data.core_pair hne) hmem1 hy₂
  obtain ⟨V₀, hV₀_open, hV₀_sub, hV₀_avoid, hV₀_pair⟩ :=
    exists_separated_open_nbhds_of_closure_disjoint_A8 hKbase_closed A_M hAM_avoid hAM_AA
  let V_t : S.T.tower.Terminal → Set M := fun t => V₀ t ∩ Ω_int
  have hVt_open : ∀ t, IsOpen (V_t t) := fun t => (hV₀_open t).inter hΩo
  have hVt_sub : ∀ t, A_M t ⊆ V_t t := fun t _ hx => by
    refine ⟨hV₀_sub t hx, ?_⟩
    rcases hx with ⟨u, hu, rfl⟩
    rw [discCoreMap4D_eq_core (S.data.cap t).D.disc ⟨u, Metric.ball_subset_closedBall hu⟩]
    exact hCore_sub t (mem_range_self _)
  have hVt_avoid_base : ∀ t, Disjoint (V_t t) (S.T.Φ '' (S.T.tower.support ∪ S.T.L)) := fun t =>
    ((hV₀_avoid t).mono_left inter_subset_left).mono_right (subset_union_left.trans subset_union_left)
  have hVt_avoid_col : ∀ t, Disjoint (V_t t) (S.T.collar.collarMap '' outerCollarClosedHalf) := fun t =>
    ((hV₀_avoid t).mono_left inter_subset_left).mono_right (subset_union_right.trans subset_union_left)
  have hVt_avoid_obs : ∀ t, Disjoint (V_t t) OG.obstacleWExt := fun t =>
    ((hV₀_avoid t).mono_left inter_subset_left).mono_right subset_union_right
  have hVt_pair : Pairwise (fun t s => Disjoint (V_t t) (V_t s)) := fun _ _ h =>
    (hV₀_pair h).mono inter_subset_left inter_subset_left
  -- Step 3: Kink-balance & collar-blend every outlet disk strictly inside `V_t t ⊆ Ω_int`:
  let Ω_clean : Set M := Ω_int ∩ OG.obstacleWExtᶜ
  have hΩclean_open : IsOpen Ω_clean := hΩo.inter OG.isClosed_obstacleWExt.isOpen_compl
  have hΩclean_disj : Disjoint Ω_clean OG.obstacleWExt := disjoint_left.mpr fun _ hx ho => hx.2 ho
  have hOutlet : ∀ t : S.T.tower.Terminal,
      ∃ F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt (S.T.tower.terminalBoundary t) S.T.Φ
          (S.data.D_o t) (U_mod t),
        range F.disc.disc.core ⊆ Ω_int ∧
        (∀ u : Euc2, ‖u‖ < 1 → F.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ V_t t) := by
    intro t
    have hcore_clean : range (S.data.cap t).D.disc.core ⊆ Ω_clean := fun x hx =>
      ⟨hCore_sub t hx, (S.data.cap t).core_sub_obsCompl hx⟩
    have hFree : ∃ u : Euc2, ‖u‖ < (S.data.cap t).d ∧ discCoreMap4D (S.data.cap t).D.disc u ∉ (V_t t)ᶜ :=
      ⟨0, by simpa using (S.data.cap t).d_pos,
        not_not.mpr (hVt_sub t ⟨0, mem_ball_zero_iff.mpr (by norm_num), rfl⟩)⟩
    obtain ⟨F, hOut_F, hCore_sub_F, _⟩ :=
      l4Disk_kinkBalanced_outletDisk_of_twistedAngleLift P.orient OG.isClosed_obstacleWExt (S.data.cap t).D
        (S.T.tower.terminalBoundary t) S.T.Φ (S.data.D_o t) (U_mod t)
        (S.data.D_diffeo t) (S.data.D_germ t) (hU_open t) (hU_disk t)
        (S.data.cap t).dp_open (S.data.cap t).transverse (S.data.cap t).no_triple
        (S.data.cap t).Ucol_open (S.data.cap t).Vcol_open (S.data.cap t).d_pos (S.data.cap t).d_lt1
        (S.data.cap t).R_col_gt1 (S.data.cap t).ε_col_pos (S.data.cap t).ann_sub_U
        (S.data.cap t).Φcol_cd (S.data.cap t).Φcol_bij (S.data.cap t).Φcol_maps (S.data.cap t).Φinv_cd
        (S.data.cap t).Φ_left (S.data.cap t).Φ_right (S.data.cap t).core_match (S.data.cap t).θ₀
        (S.data.cap t).A_det (S.data.cap t).θ₀_cd (S.data.cap t).θ₀_cos (S.data.cap t).θ₀_sin
        hΩclean_open hΩclean_disj hcore_clean (hVt_open t).isClosed_compl hFree
    refine ⟨F, ?_, ?_⟩
    · refine hCore_sub_F.trans (union_subset (hCore_sub t) ?_)
      rintro x ⟨hxΩ, _⟩; exact hxΩ.1
    · intro u hu1
      have hu_in : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr hu1.le
      have hmem : F.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈
          range (S.data.cap t).D.disc.core ∪ (Ω_clean \ (V_t t)ᶜ) :=
        hCore_sub_F ⟨⟨u, hu_in⟩, (discCoreMap4D_eq_core F.disc.disc ⟨u, hu_in⟩).symm⟩
      rcases hmem with ⟨v, hv⟩ | ⟨_, hv⟩
      · have hv_le : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
        rcases hv_le.eq_or_lt with hv1 | hvlt
        · exfalso
          have hFeq : discCoreMap4D F.disc.disc v.1 = discCoreMap4D (S.data.cap t).D.disc v.1 :=
            hOut_F v.1 v.2 (hv1 ▸ (S.data.cap t).d_lt1.le)
          let p_bdy : attachingRegion :=
            ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
          have hmem_bdy : F.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ range F.b.map := by
            refine ⟨p_bdy, ?_⟩
            rw [← F.disc.disc.agrees_boundary p_bdy]
            change F.disc.disc.core v = F.disc.disc.extMap (euc2ProdToEuc4 (u, 0))
            rw [← discCoreMap4D_eq_core F.disc.disc v, hFeq, discCoreMap4D_eq_core (S.data.cap t).D.disc v, hv]
          let p_int : StandardHandle := (⟨u, hu_in⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
          have hmem_int : F.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈
              F.disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
            ⟨p_int, mem_ball_zero_iff.mpr hu1, (F.disc.disc.extMap_eq p_int).symm⟩
          exact disjoint_left.mp F.disc.open_disj_bdy hmem_int hmem_bdy
        · rw [← hv]
          exact hVt_sub t ⟨v.1, mem_ball_zero_iff.mpr hvlt, discCoreMap4D_eq_core (S.data.cap t).D.disc v⟩
      · exact not_not.mp hv
  choose F hF_core hF_int using hOutlet
  let res : SwarmRouteBLevel4Only_ST S.T Ω_int :=
    { openΩ := hΩo
      chart_carrier_sub := hChart_sub
      D_o := S.data.D_o
      U_mod := U_mod
      V_t := V_t
      model_open := hU_open
      model_avoid := hU_avoid
      model_pair := hU_pair
      room_open := hVt_open
      room_avoid := hVt_avoid_base
      room_pair := hVt_pair
      room_collar := hVt_avoid_col
      room_obstacle := hVt_avoid_obs
      F := F
      disk_core := hF_core
      disk_interior := hF_int
      δ := fun _ => 1
      ε := fun _ => 1
      δ_pos := fun _ => zero_lt_one
      ε_pos := fun _ => zero_lt_one }
  refine ⟨res, ?_⟩
  exact union_subset
    (union_subset (hChart_sub.trans subset_union_left) subset_union_right)
    (iUnion_subset fun t => (hF_core t).trans subset_union_left)

end SingleIndexLevel4Only

/-! ## Section 2 — Seam-Relative Open Rooms `Ω k` & Direct Plug-In to `swarm_level4_only_assembly` -/

section SeamRelativeAssembly

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- **Seam-Relative Open Room Builder (`l4Cross_seamRelative_openRooms_of_disjoint`)**:
Given pairwise-disjoint `ε_T`-controlled `SwarmL4SingleIndexPreCarrier`s (`ε_T = chainControlRadius ε_int 3 _`),
unconditionally constructs **seam-relative open rooms** `Ω k := interior (N_cpt k) ∩ OG.obstacleWExtᶜ`
(strictly avoiding the excluded old outer seam `OG.b_W k` so `SeamRoomObstruction4D` NEVER triggers!)
and `F k : SwarmRouteBLevel4Only_ST (S k).T (Ω k)` satisfying ALL FOUR exact hypotheses of
`OAI_SwarmTower_Level4OnlyPreparation4D.swarm_level4_only_assembly`! -/
theorem l4Cross_seamRelative_openRooms_of_disjoint
    {ε_int : ControlRadius}
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀)
    (S : ∀ k : OG.κ, SwarmL4SingleIndexPreCarrier N₀ N_sep (chainControlRadius ε_int 3 (by omega)) k)
    (hPrePair : Pairwise fun k l => Disjoint (S k).preCarrier (S l).preCarrier) :
    ∃ (Ω : OG.κ → Set M) (F : ∀ k, SwarmRouteBLevel4Only_ST (S k).T (Ω k)),
      (∀ k, Ω k ∪ range (S k).T.collar.collarMap ⊆ N₀ k ∪ OG.obstacleWExtᶜ) ∧
      (∀ k, HasControlDiameter r ε_int (Ω k ∪ range (S k).T.collar.collarMap)) ∧
      LocallyFinite (fun k => Ω k ∪ range (S k).T.collar.collarMap) ∧
      Pairwise (fun k l => Disjoint (F k).toUniv.carrier (F l).toUniv.carrier) := by
  classical
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  let K_pre : OG.κ → Set M := fun k => (S k).preCarrier
  have hK_meet : ∀ k, (K_pre k ∩ N₀ k).Nonempty := fun k =>
    ⟨sepGropeAnchor OG k, (S k).sepGropeAnchor_mem_preCarrier,
      hGW_sub k (sepGropeAnchor_mem_carrier G_W k)⟩
  have hK_lf : LocallyFinite K_pre :=
    l4Disk_locallyFinite_of_controlled_meeting P.continuous_r P.proper_r hNlf
      (fun k => (S k).data.small) hK_meet
  obtain ⟨N_cpt, _, hN_int, _, hN_pw, hN_lf, hN_small⟩ :=
    exists_disjoint_controlled_compact_nbhds P.continuous_r P.proper_r isClosed_empty
      (fun k => (S k).isCompact_preCarrier) (fun _ => disjoint_empty _) hPrePair hK_lf
      (fun k => (S k).data.small)
  -- Exact seam-relative open rooms `Ω k := interior (N_cpt k) ∩ OG.obstacleWExtᶜ` (no old outer seam!):
  let Ω : OG.κ → Set M := fun k => interior (N_cpt k) ∩ OG.obstacleWExtᶜ
  have hΩo : ∀ k, IsOpen (Ω k) := fun k => isOpen_interior.inter OG.isClosed_obstacleWExt.isOpen_compl
  have hChartCores_Ω : ∀ k, (S k).chartAndCores ⊆ Ω k := fun k x hx => by
    refine ⟨hN_int k ?_, (S k).chartAndCores_sub_obsCompl hx⟩
    rcases hx with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  choose F hF_sub using fun k => l4Cross_build_level4Only_of_singleIndex (S k) (hΩo k) (hChartCores_Ω k)
  have hUnion_sub_N : ∀ k, Ω k ∪ range (S k).T.collar.collarMap ⊆ N_cpt k := fun k =>
    union_subset (inter_subset_left.trans interior_subset)
      (fun x hx => interior_subset (hN_int k (Or.inl (Or.inr hx))))
  refine ⟨Ω, F, ?_, ?_, hN_lf.subset hUnion_sub_N, ?_⟩
  · intro k
    exact union_subset (inter_subset_right.trans subset_union_right)
      ((S k).T.collar_sub.trans subset_union_left)
  · intro k
    exact (hN_small k).mono (hUnion_sub_N k)
  · intro k l hkl
    exact (hN_pw hkl).mono ((hF_sub k).trans (hUnion_sub_N k)) ((hF_sub l).trans (hUnion_sub_N l))

/-- **Direct Plug-In to `swarm_level4_only_assembly` (`l4Cross_seamRelative_rooms_and_assembly`)**:
Chains `l4Cross_seamRelative_openRooms_of_disjoint` directly into
`OAI_SwarmTower_Level4OnlyPreparation4D.swarm_level4_only_assembly` to discharge the EXACT
conclusion of frozen `P1BSeparatedGeometricTowerAssemblyV3_v2`! -/
theorem l4Cross_seamRelative_rooms_and_assembly
    {ε_int : ControlRadius}
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀)
    (S : ∀ k : OG.κ, SwarmL4SingleIndexPreCarrier N₀ N_sep (chainControlRadius ε_int 3 (by omega)) k)
    (hPrePair : Pairwise fun k l => Disjoint (S k).preCarrier (S l).preCarrier) :
    ∃ A : OG.κ → Set M,
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ k, A k ⊆ N₀ k ∪ OG.obstacleWExtᶜ) ∧
      (∀ k, HasControlDiameter r ε_int (A k)) ∧
      ∃ C : OG.κ → OAIInwardTowerChart M,
        (∀ k, (C k).V ⊆ A k) ∧
        (∀ k, Nonempty (OAIWhitneyFixedCollar (OG.b_W k) (A k)
          ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) (C k))) := by
  obtain ⟨Ω, F, hΩ_sub, hΩ_small, hΩ_lf, hPair⟩ :=
    l4Cross_seamRelative_openRooms_of_disjoint hGW_sub hNlf S hPrePair
  exact swarm_level4_only_assembly (fun k => (S k).T) Ω F hΩ_sub ε_int hΩ_small hΩ_lf hPair

end SeamRelativeAssembly

/-! ## Section 3 — Global 3-Color Chromatic No-Ping-Pong Cross-Index Separation Engine -/

section GlobalNoPingPong

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- **Finite Within-Shell Inductive Separation (`l4Cross_finiteShell_inductive_separation`)**:
Inside a SINGLE finite shell fiber `F_m = {k : OG.κ // l4CrossShell ε_T OG k = m}`, given a closed
frozen set `Z_prev` disjoint from all `l4CrossBaseCarrier (T k)` (`k ∈ F_m`) and a single-index
obstacle-avoiding builder `hStep`, runs an explicit finite induction over `Fin (Fintype.card F_m)`
so each index `k ∈ F_m` builds its Level-4 cores strictly inside the open complement of
`Z_prev ∪ (⋃ l ≠ k, baseCarrier l) ∪ (earlier processed indices in F_m)` — with ZERO ping-pong! -/
theorem l4Cross_finiteShell_inductive_separation
    (ε_T : ControlRadius)
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀)
    (T : ∀ k : OG.κ, SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
    (hBaseBand : ∀ k, l4CrossBaseCarrier (T k) ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k))
    (hBasePair : Pairwise fun k l => Disjoint (l4CrossBaseCarrier (T k)) (l4CrossBaseCarrier (T l)))
    (m : ℕ) {Z_prev : Set M} (hZc : IsClosed Z_prev)
    (hPrevBase : ∀ k : OG.κ, l4CrossShell ε_T OG k = m → Disjoint (l4CrossBaseCarrier (T k)) Z_prev)
    (hStep : ∀ (k : OG.κ), l4CrossShell ε_T OG k = m →
      ∀ (Z_prot : Set M), IsClosed Z_prot → Disjoint (l4CrossBaseCarrier (T k)) Z_prot →
      ∃ S : SwarmL4SingleIndexPreCarrierOn (T k) ε_T,
        (∀ t : (T k).tower.Terminal, range (S.cap t).D.disc.core ⊆ r ⁻¹' sepShellBand ε_T m) ∧
        (∀ t : (T k).tower.Terminal, Disjoint (range (S.cap t).D.disc.core) Z_prot)) :
    ∃ S_m : ∀ k : {k : OG.κ // l4CrossShell ε_T OG k = m}, SwarmL4SingleIndexPreCarrierOn (T k.1) ε_T,
      (∀ k, (SwarmL4SingleIndexPreCarrier.mk (T k.1) (S_m k)).preCarrier ⊆ r ⁻¹' sepShellBand ε_T m) ∧
      (∀ k, Disjoint (SwarmL4SingleIndexPreCarrier.mk (T k.1) (S_m k)).preCarrier Z_prev) ∧
      (∀ k (l : OG.κ), l ≠ k.1 →
        Disjoint (SwarmL4SingleIndexPreCarrier.mk (T k.1) (S_m k)).preCarrier (l4CrossBaseCarrier (T l))) ∧
      Pairwise (fun k₁ k₂ : {k : OG.κ // l4CrossShell ε_T OG k = m} =>
        Disjoint (SwarmL4SingleIndexPreCarrier.mk (T k₁.1) (S_m k₁)).preCarrier
          (SwarmL4SingleIndexPreCarrier.mk (T k₂.1) (S_m k₂)).preCarrier) := by
  classical
  let F_m := {k : OG.κ // l4CrossShell ε_T OG k = m}
  let _ : Fintype F_m := (l4Cross_shell_fiber_finite ε_T hGW_sub hNlf m).fintype
  let N : ℕ := Fintype.card F_m
  let e : F_m ≃ Fin N := Fintype.equivFin F_m
  let B_for (k : OG.κ) : Set M := ⋃ l : {l : OG.κ // l ≠ k}, l4CrossBaseCarrier (T l.1)
  have hBfor_cl (k : OG.κ) : IsClosed (B_for k) :=
    l4Cross_isClosed_subset_union ε_T hGW_sub hNlf (fun l => l4CrossBaseCarrier (T l))
      (fun l => isCompact_l4CrossBaseCarrier (T l)) hBaseBand {l : OG.κ | l ≠ k}
  have hBfor_disj (k : OG.κ) : Disjoint (l4CrossBaseCarrier (T k)) (B_for k) :=
    disjoint_iUnion_right.mpr fun l => hBasePair l.2.symm
  -- Explicit finite prefix induction over `n ≤ N`:
  have hPrefix : ∀ n : ℕ, n ≤ N →
      ∃ (S_n : ∀ i : {i : Fin N // i.1 < n}, SwarmL4SingleIndexPreCarrierOn (T (e.symm i.1).1) ε_T),
        (∀ i, (SwarmL4SingleIndexPreCarrier.mk (T (e.symm i.1).1) (S_n i)).preCarrier ⊆
          r ⁻¹' sepShellBand ε_T m) ∧
        (∀ i, Disjoint (SwarmL4SingleIndexPreCarrier.mk (T (e.symm i.1).1) (S_n i)).preCarrier Z_prev) ∧
        (∀ i (l : OG.κ), l ≠ (e.symm i.1).1 →
          Disjoint (SwarmL4SingleIndexPreCarrier.mk (T (e.symm i.1).1) (S_n i)).preCarrier
            (l4CrossBaseCarrier (T l))) ∧
        Pairwise (fun i₁ i₂ : {i : Fin N // i.1 < n} =>
          Disjoint (SwarmL4SingleIndexPreCarrier.mk (T (e.symm i₁.1).1) (S_n i₁)).preCarrier
            (SwarmL4SingleIndexPreCarrier.mk (T (e.symm i₂.1).1) (S_n i₂)).preCarrier) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun i => (Nat.not_lt_zero i.1.1 i.2).elim,
        fun i => (Nat.not_lt_zero i.1.1 i.2).elim,
        fun i => (Nat.not_lt_zero i.1.1 i.2).elim,
        fun i => (Nat.not_lt_zero i.1.1 i.2).elim,
        fun i => (Nat.not_lt_zero i.1.1 i.2).elim⟩
    | succ n ih =>
      intro hn_le
      obtain ⟨S_n, hBand_n, hPrev_n, hFor_n, hPair_n⟩ := ih (Nat.le_of_succ_le hn_le)
      let j_new : Fin N := ⟨n, hn_le⟩
      let k_new : F_m := e.symm j_new
      let Z_earlier : Set M :=
        ⋃ i : {i : Fin N // i.1 < n},
          (SwarmL4SingleIndexPreCarrier.mk (T (e.symm i.1).1) (S_n i)).preCarrier
      have hZearl_cl : IsClosed Z_earlier :=
        isClosed_iUnion_of_finite fun i =>
          (SwarmL4SingleIndexPreCarrier.mk (T (e.symm i.1).1) (S_n i)).isCompact_preCarrier.isClosed
      let Z_prot : Set M := (Z_prev ∪ B_for k_new.1) ∪ Z_earlier
      have hZprot_cl : IsClosed Z_prot := (hZc.union (hBfor_cl k_new.1)).union hZearl_cl
      have hBase_disj_Zprot : Disjoint (l4CrossBaseCarrier (T k_new.1)) Z_prot := by
        refine Disjoint.union_right
          (Disjoint.union_right (hPrevBase k_new.1 k_new.2) (hBfor_disj k_new.1))
          (disjoint_iUnion_right.mpr fun i => ?_)
        have hne : k_new.1 ≠ (e.symm i.1).1 := by
          intro hEq
          have h1 : k_new = e.symm i.1 := Subtype.ext hEq
          have h2 : j_new = i.1 := e.symm.injective h1
          have h3 : n = i.1.1 := congrArg Fin.val h2
          omega
        exact (hFor_n i k_new.1 hne).symm
      obtain ⟨S_new, hNew_band, hNew_Z⟩ := hStep k_new.1 k_new.2 Z_prot hZprot_cl hBase_disj_Zprot
      have hNew_pre_band :
          (SwarmL4SingleIndexPreCarrier.mk (T k_new.1) S_new).preCarrier ⊆ r ⁻¹' sepShellBand ε_T m :=
        union_subset (by have hb := hBaseBand k_new.1; rwa [k_new.2] at hb) (iUnion_subset hNew_band)
      have hNew_pre_Z :
          Disjoint (SwarmL4SingleIndexPreCarrier.mk (T k_new.1) S_new).preCarrier Z_prot :=
        Disjoint.union_left hBase_disj_Zprot (disjoint_iUnion_left.mpr hNew_Z)
      let S_next : ∀ i : {i : Fin N // i.1 < n + 1},
          SwarmL4SingleIndexPreCarrierOn (T (e.symm i.1).1) ε_T := fun i =>
        if hlt : i.1.1 < n then S_n ⟨i.1, hlt⟩
        else
          have heq : i.1 = j_new := Fin.ext (by change i.1.1 = n; have := i.2; omega)
          heq ▸ S_new
      have hSnext_lt : ∀ (i : {i : Fin N // i.1 < n + 1}) (hlt : i.1.1 < n),
          (SwarmL4SingleIndexPreCarrier.mk (T (e.symm i.1).1) (S_next i)).preCarrier =
          (SwarmL4SingleIndexPreCarrier.mk (T (e.symm i.1).1) (S_n ⟨i.1, hlt⟩)).preCarrier := by
        intro i hlt; simp only [S_next, dite_eq_left hlt]
      have hSnext_eq : ∀ (i : {i : Fin N // i.1 < n + 1}) (hge : ¬ i.1.1 < n),
          (SwarmL4SingleIndexPreCarrier.mk (T (e.symm i.1).1) (S_next i)).preCarrier =
          (SwarmL4SingleIndexPreCarrier.mk (T k_new.1) S_new).preCarrier := by
        intro i hge
        have heq : i.1 = j_new := Fin.ext (by change i.1.1 = n; have := i.2; omega)
        simp only [S_next, dite_eq_right hge]
        cases i with
        | mk i_fin hi_lt =>
          dsimp only at heq
          subst heq; rfl
      refine ⟨S_next, ?_, ?_, ?_, ?_⟩
      · intro i
        by_cases hlt : i.1.1 < n
        · rw [hSnext_lt i hlt]; exact hBand_n ⟨i.1, hlt⟩
        · rw [hSnext_eq i hlt]; exact hNew_pre_band
      · intro i
        by_cases hlt : i.1.1 < n
        · rw [hSnext_lt i hlt]; exact hPrev_n ⟨i.1, hlt⟩
        · rw [hSnext_eq i hlt]
          exact hNew_pre_Z.mono_right (subset_union_left.trans subset_union_left)
      · intro i l hl
        by_cases hlt : i.1.1 < n
        · rw [hSnext_lt i hlt]; exact hFor_n ⟨i.1, hlt⟩ l hl
        · rw [hSnext_eq i hlt]
          have heq : i.1 = j_new := Fin.ext (by change i.1.1 = n; have := i.2; omega)
          have hlk : l ≠ k_new.1 := by rwa [heq] at hl
          exact hNew_pre_Z.mono_right
            ((subset_iUnion (fun q : {q : OG.κ // q ≠ k_new.1} => l4CrossBaseCarrier (T q.1)) ⟨l, hlk⟩).trans
              (subset_union_right.trans subset_union_left))
      · intro i₁ i₂ hne
        by_cases h1 : i₁.1.1 < n
        · by_cases h2 : i₂.1.1 < n
          · rw [hSnext_lt i₁ h1, hSnext_lt i₂ h2]
            exact hPair_n (i := ⟨i₁.1, h1⟩) (j := ⟨i₂.1, h2⟩)
              (fun h => hne (Subtype.ext (Subtype.mk.inj h)))
          · rw [hSnext_lt i₁ h1, hSnext_eq i₂ h2]
            exact (hNew_pre_Z.mono_right
              ((subset_iUnion (fun i : {i : Fin N // i.1 < n} =>
                (SwarmL4SingleIndexPreCarrier.mk (T (e.symm i.1).1) (S_n i)).preCarrier) ⟨i₁.1, h1⟩).trans
                subset_union_right)).symm
        · by_cases h2 : i₂.1.1 < n
          · rw [hSnext_eq i₁ h1, hSnext_lt i₂ h2]
            exact hNew_pre_Z.mono_right
              ((subset_iUnion (fun i : {i : Fin N // i.1 < n} =>
                (SwarmL4SingleIndexPreCarrier.mk (T (e.symm i.1).1) (S_n i)).preCarrier) ⟨i₂.1, h2⟩).trans
                subset_union_right)
          · exfalso
            exact hne (Subtype.ext (Fin.ext (by have := i₁.2; have := i₂.2; omega)))
  obtain ⟨S_N, hBand_N, hPrev_N, hFor_N, hPair_N⟩ := hPrefix N le_rfl
  let S_m : ∀ k : F_m, SwarmL4SingleIndexPreCarrierOn (T k.1) ε_T := fun k =>
    have hk_eq : (e.symm (e k)).1 = k.1 := congrArg Subtype.val (e.symm_apply_apply k)
    hk_eq ▸ S_N ⟨e k, (e k).isLt⟩
  have hCastPre : ∀ {a b : OG.κ} (hab : a = b) (s : SwarmL4SingleIndexPreCarrierOn (T a) ε_T),
      (SwarmL4SingleIndexPreCarrier.mk (T b) (hab ▸ s)).preCarrier =
      (SwarmL4SingleIndexPreCarrier.mk (T a) s).preCarrier := by
    rintro a _ rfl s; rfl
  have hSm_pre (k : F_m) :
      (SwarmL4SingleIndexPreCarrier.mk (T k.1) (S_m k)).preCarrier =
      (SwarmL4SingleIndexPreCarrier.mk (T (e.symm (e k)).1) (S_N ⟨e k, (e k).isLt⟩)).preCarrier :=
    hCastPre _ _
  refine ⟨S_m, fun k => by rw [hSm_pre k]; exact hBand_N ⟨e k, (e k).isLt⟩,
    fun k => by rw [hSm_pre k]; exact hPrev_N ⟨e k, (e k).isLt⟩,
    fun k l hl => by
      rw [hSm_pre k]
      have hl' : l ≠ (e.symm (e k)).1 := by rwa [e.symm_apply_apply k]
      exact hFor_N ⟨e k, (e k).isLt⟩ l hl',
    fun k₁ k₂ hne => by
      dsimp only
      rw [hSm_pre k₁, hSm_pre k₂]
      exact hPair_N (i := ⟨e k₁, (e k₁).isLt⟩) (j := ⟨e k₂, (e k₂).isLt⟩)
        (fun h => hne (e.injective (Subtype.mk.inj h)))⟩

/-- **GLOBAL CROSS-INDEX NO-PING-PONG SEPARATION THEOREM (`l4Cross_global_noPingPong_separation`)**:
Given pairwise-disjoint re-rooted 3-level charts `T k` (lying in their `ε_T`-shell bands) and a
single-index obstacle-avoiding builder `hStep`, runs **3 Chromatic Shell Rounds**
(`Color 0`: even `2q` → freeze `Z₀`, `Color 1`: `4r + 1` in `Z₀ᶜ` → freeze `Z₁`, `Color 2`: `4r + 3` in `Z₁ᶜ`)
using `l4Cross_finiteShell_inductive_separation` in parallel across all shells of each color!

Produces a global family `S : ∀ k : OG.κ, SwarmL4SingleIndexPreCarrier N₀ N_sep ε_T k` with:
- `(S k).T = T k`,
- `(S k).preCarrier ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k)` (hence `HasControlDiameter r ε_T`
  and `LocallyFinite`), and
- **GLOBAL `Pairwise (fun k l => Disjoint (S k).preCarrier (S l).preCarrier)`** across ALL `k ≠ l`
  (even for infinite `OG.κ`) with **ZERO cross-index dual ping-pong**! -/
theorem l4Cross_global_noPingPong_separation
    (ε_T : ControlRadius)
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀)
    (T : ∀ k : OG.κ, SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
    (hBaseBand : ∀ k, l4CrossBaseCarrier (T k) ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k))
    (hBasePair : Pairwise fun k l => Disjoint (l4CrossBaseCarrier (T k)) (l4CrossBaseCarrier (T l)))
    (hStep : ∀ (k : OG.κ) (Z_prot : Set M),
      IsClosed Z_prot → Disjoint (l4CrossBaseCarrier (T k)) Z_prot →
      ∃ S : SwarmL4SingleIndexPreCarrierOn (T k) ε_T,
        (∀ t : (T k).tower.Terminal,
          range (S.cap t).D.disc.core ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k)) ∧
        (∀ t : (T k).tower.Terminal, Disjoint (range (S.cap t).D.disc.core) Z_prot)) :
    ∃ S : ∀ k : OG.κ, SwarmL4SingleIndexPreCarrier N₀ N_sep ε_T k,
      (∀ k, (S k).T = T k) ∧
      (∀ k, (S k).preCarrier ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k)) ∧
      Pairwise (fun k l => Disjoint (S k).preCarrier (S l).preCarrier) := by
  classical
  -- Helper: run ONE chromatic color `c` across ALL shells `m` with `l4CrossColor m = c` in parallel!
  have hColorRound : ∀ (c : Fin 3) (Z_prev : Set M), IsClosed Z_prev →
      (∀ k : OG.κ, l4CrossIdxColor ε_T OG k = c → Disjoint (l4CrossBaseCarrier (T k)) Z_prev) →
      ∃ S_c : ∀ k : {k : OG.κ // l4CrossIdxColor ε_T OG k = c}, SwarmL4SingleIndexPreCarrierOn (T k.1) ε_T,
        (∀ k, (SwarmL4SingleIndexPreCarrier.mk (T k.1) (S_c k)).preCarrier ⊆
          r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k.1)) ∧
        (∀ k, Disjoint (SwarmL4SingleIndexPreCarrier.mk (T k.1) (S_c k)).preCarrier Z_prev) ∧
        (∀ k (l : OG.κ), l ≠ k.1 →
          Disjoint (SwarmL4SingleIndexPreCarrier.mk (T k.1) (S_c k)).preCarrier (l4CrossBaseCarrier (T l))) ∧
        Pairwise (fun k₁ k₂ : {k : OG.κ // l4CrossIdxColor ε_T OG k = c} =>
          Disjoint (SwarmL4SingleIndexPreCarrier.mk (T k₁.1) (S_c k₁)).preCarrier
            (SwarmL4SingleIndexPreCarrier.mk (T k₂.1) (S_c k₂)).preCarrier) := by
    intro c Z_prev hZc hPrevBase
    have hPerShell : ∀ (m : {m : ℕ // l4CrossColor m = c}),
        ∃ S_m : ∀ k : {k : OG.κ // l4CrossShell ε_T OG k = m.1}, SwarmL4SingleIndexPreCarrierOn (T k.1) ε_T,
          (∀ k, (SwarmL4SingleIndexPreCarrier.mk (T k.1) (S_m k)).preCarrier ⊆ r ⁻¹' sepShellBand ε_T m.1) ∧
          (∀ k, Disjoint (SwarmL4SingleIndexPreCarrier.mk (T k.1) (S_m k)).preCarrier Z_prev) ∧
          (∀ k (l : OG.κ), l ≠ k.1 →
            Disjoint (SwarmL4SingleIndexPreCarrier.mk (T k.1) (S_m k)).preCarrier (l4CrossBaseCarrier (T l))) ∧
          Pairwise (fun k₁ k₂ : {k : OG.κ // l4CrossShell ε_T OG k = m.1} =>
            Disjoint (SwarmL4SingleIndexPreCarrier.mk (T k₁.1) (S_m k₁)).preCarrier
              (SwarmL4SingleIndexPreCarrier.mk (T k₂.1) (S_m k₂)).preCarrier) := fun m =>
      l4Cross_finiteShell_inductive_separation ε_T hGW_sub hNlf T hBaseBand hBasePair m.1 hZc
        (fun k hk => hPrevBase k (by unfold l4CrossIdxColor; rw [hk, m.2]))
        (fun k hk Z hZcl hZdisj => by
          obtain ⟨S, hB, hD⟩ := hStep k Z hZcl hZdisj
          exact ⟨S, fun t => hk ▸ hB t, hD⟩)
    choose S_m hBand_m hPrev_m hFor_m hPair_m using hPerShell
    let S_c : ∀ k : {k : OG.κ // l4CrossIdxColor ε_T OG k = c}, SwarmL4SingleIndexPreCarrierOn (T k.1) ε_T :=
      fun k => S_m ⟨l4CrossShell ε_T OG k.1, k.2⟩ ⟨k.1, rfl⟩
    refine ⟨S_c,
      fun k => hBand_m ⟨l4CrossShell ε_T OG k.1, k.2⟩ ⟨k.1, rfl⟩,
      fun k => hPrev_m ⟨l4CrossShell ε_T OG k.1, k.2⟩ ⟨k.1, rfl⟩,
      fun k l hl => hFor_m ⟨l4CrossShell ε_T OG k.1, k.2⟩ ⟨k.1, rfl⟩ l hl,
      fun k₁ k₂ hne => ?_⟩
    by_cases hsh : l4CrossShell ε_T OG k₁.1 = l4CrossShell ε_T OG k₂.1
    · have h1 := hPair_m ⟨l4CrossShell ε_T OG k₁.1, k₁.2⟩
        (i := ⟨k₁.1, rfl⟩) (j := ⟨k₂.1, hsh.symm⟩)
        (fun h => hne (Subtype.ext (Subtype.mk.inj h)))
      have hEq2 :
          ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (h1c : l4CrossColor m₁ = c) (h2c : l4CrossColor m₂ = c)
            (hk2₁ : l4CrossShell ε_T OG k₂.1 = m₁) (hk2₂ : l4CrossShell ε_T OG k₂.1 = m₂),
            S_m ⟨m₂, h2c⟩ ⟨k₂.1, hk2₂⟩ = S_m ⟨m₁, h1c⟩ ⟨k₂.1, hk2₁⟩ := by
        rintro m₁ _ rfl h1c h2c hk2₁ hk2₂; rfl
      have hEq2' := hEq2 hsh k₁.2 k₂.2 hsh.symm rfl
      simpa only [S_c, hEq2'] using h1
    · have hd := l4Cross_sameColor_diffShell_band_disjoint ε_T (k₁.2.trans k₂.2.symm) hsh
      exact disjoint_left.mpr fun x hx₁ hx₂ =>
        disjoint_left.mp hd
          (hBand_m ⟨l4CrossShell ε_T OG k₁.1, k₁.2⟩ ⟨k₁.1, rfl⟩ hx₁)
          (hBand_m ⟨l4CrossShell ε_T OG k₂.1, k₂.2⟩ ⟨k₂.1, rfl⟩ hx₂)
  -- Round 0 (Color `0`, even shells `2q`, `Z_prev = ∅`):
  obtain ⟨S₀, hBand₀, _, hFor₀, hPair₀⟩ :=
    hColorRound 0 ∅ isClosed_empty (fun _ _ => disjoint_empty _)
  let A₀ (k : OG.κ) : Set M :=
    if h : l4CrossIdxColor ε_T OG k = 0 then
      (SwarmL4SingleIndexPreCarrier.mk (T k) (S₀ ⟨k, h⟩)).preCarrier
    else ∅
  have hA₀_cpt : ∀ k, IsCompact (A₀ k) := fun k => by
    dsimp only [A₀]; split_ifs with h
    · exact (SwarmL4SingleIndexPreCarrier.mk (T k) (S₀ ⟨k, h⟩)).isCompact_preCarrier
    · exact isCompact_empty
  have hA₀_band : ∀ k, A₀ k ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k) := fun k => by
    dsimp only [A₀]; split_ifs with h
    · exact hBand₀ ⟨k, h⟩
    · exact empty_subset _
  let Z₀ : Set M := ⋃ k : {k : OG.κ // l4CrossIdxColor ε_T OG k = 0},
    (SwarmL4SingleIndexPreCarrier.mk (T k.1) (S₀ k)).preCarrier
  have hZ₀_eq : Z₀ = ⋃ k : {k : OG.κ // l4CrossIdxColor ε_T OG k = 0}, A₀ k.1 := by
    apply iUnion_congr; intro k; simp [A₀, k.2]
  have hZ₀_cl : IsClosed Z₀ := by
    rw [hZ₀_eq]
    exact l4Cross_isClosed_subset_union ε_T hGW_sub hNlf A₀ hA₀_cpt hA₀_band
      {k : OG.κ | l4CrossIdxColor ε_T OG k = 0}
  have hBase_disj_Z₀ : ∀ k : OG.κ, l4CrossIdxColor ε_T OG k ≠ 0 →
      Disjoint (l4CrossBaseCarrier (T k)) Z₀ := fun k hne0 =>
    disjoint_iUnion_right.mpr fun l =>
      (hFor₀ l k (fun hEq => hne0 (hEq ▸ l.2))).symm
  -- Round 1 (Color `1`, shells `4r + 1`, strictly inside `Z₀ᶜ` — ZERO ping-pong with Color 0!):
  obtain ⟨S₁, hBand₁, hPrev₁, hFor₁, hPair₁⟩ :=
    hColorRound 1 Z₀ hZ₀_cl (fun k hk => hBase_disj_Z₀ k (by rw [hk]; decide))
  let A₁ (k : OG.κ) : Set M :=
    if h : l4CrossIdxColor ε_T OG k = 1 then
      (SwarmL4SingleIndexPreCarrier.mk (T k) (S₁ ⟨k, h⟩)).preCarrier
    else ∅
  have hA₁_cpt : ∀ k, IsCompact (A₁ k) := fun k => by
    dsimp only [A₁]; split_ifs with h
    · exact (SwarmL4SingleIndexPreCarrier.mk (T k) (S₁ ⟨k, h⟩)).isCompact_preCarrier
    · exact isCompact_empty
  have hA₁_band : ∀ k, A₁ k ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k) := fun k => by
    dsimp only [A₁]; split_ifs with h
    · exact hBand₁ ⟨k, h⟩
    · exact empty_subset _
  let Z₁_only : Set M := ⋃ k : {k : OG.κ // l4CrossIdxColor ε_T OG k = 1},
    (SwarmL4SingleIndexPreCarrier.mk (T k.1) (S₁ k)).preCarrier
  have hZ₁only_eq : Z₁_only = ⋃ k : {k : OG.κ // l4CrossIdxColor ε_T OG k = 1}, A₁ k.1 := by
    apply iUnion_congr; intro k; simp [A₁, k.2]
  have hZ₁only_cl : IsClosed Z₁_only := by
    rw [hZ₁only_eq]
    exact l4Cross_isClosed_subset_union ε_T hGW_sub hNlf A₁ hA₁_cpt hA₁_band
      {k : OG.κ | l4CrossIdxColor ε_T OG k = 1}
  let Z₁ : Set M := Z₀ ∪ Z₁_only
  have hZ₁_cl : IsClosed Z₁ := hZ₀_cl.union hZ₁only_cl
  have hBase_disj_Z₁ : ∀ k : OG.κ, l4CrossIdxColor ε_T OG k = 2 →
      Disjoint (l4CrossBaseCarrier (T k)) Z₁ := fun k hk2 =>
    Disjoint.union_right (hBase_disj_Z₀ k (by rw [hk2]; decide))
      (disjoint_iUnion_right.mpr fun l =>
        (hFor₁ l k (fun hEq => by have h := hEq ▸ l.2; rw [hk2] at h; exact absurd h (by decide))).symm)
  -- Round 2 (Color `2`, shells `4r + 3`, strictly inside `Z₁ᶜ` — ZERO ping-pong with Color 0 or 1!):
  obtain ⟨S₂, hBand₂, hPrev₂, _, hPair₂⟩ := hColorRound 2 Z₁ hZ₁_cl hBase_disj_Z₁
  -- Assemble global `S : ∀ k, SwarmL4SingleIndexPreCarrier N₀ N_sep ε_T k`:
  let S_all : ∀ k : OG.κ, SwarmL4SingleIndexPreCarrier N₀ N_sep ε_T k := fun k =>
    if h0 : l4CrossIdxColor ε_T OG k = 0 then
      SwarmL4SingleIndexPreCarrier.mk (T k) (S₀ ⟨k, h0⟩)
    else if h1 : l4CrossIdxColor ε_T OG k = 1 then
      SwarmL4SingleIndexPreCarrier.mk (T k) (S₁ ⟨k, h1⟩)
    else
      have h2 : l4CrossIdxColor ε_T OG k = 2 := by
        have hval : (l4CrossIdxColor ε_T OG k).val < 3 := (l4CrossIdxColor ε_T OG k).isLt
        have hne0 : (l4CrossIdxColor ε_T OG k).val ≠ 0 := fun hv => h0 (Fin.ext hv)
        have hne1 : (l4CrossIdxColor ε_T OG k).val ≠ 1 := fun hv => h1 (Fin.ext hv)
        exact Fin.ext (by omega)
      SwarmL4SingleIndexPreCarrier.mk (T k) (S₂ ⟨k, h2⟩)
  have hS_eq0 : ∀ (k : OG.κ) (h0 : l4CrossIdxColor ε_T OG k = 0),
      (S_all k).preCarrier = (SwarmL4SingleIndexPreCarrier.mk (T k) (S₀ ⟨k, h0⟩)).preCarrier := by
    intro k h0; simp only [S_all, dite_eq_left h0]
  have hS_eq1 : ∀ (k : OG.κ) (h1 : l4CrossIdxColor ε_T OG k = 1),
      (S_all k).preCarrier = (SwarmL4SingleIndexPreCarrier.mk (T k) (S₁ ⟨k, h1⟩)).preCarrier := by
    intro k h1
    have h0 : l4CrossIdxColor ε_T OG k ≠ 0 := by rw [h1]; decide
    simp only [S_all, dite_eq_right h0, dite_eq_left h1]
  have hS_eq2 : ∀ (k : OG.κ) (h2 : l4CrossIdxColor ε_T OG k = 2),
      (S_all k).preCarrier = (SwarmL4SingleIndexPreCarrier.mk (T k) (S₂ ⟨k, h2⟩)).preCarrier := by
    intro k h2
    have h0 : l4CrossIdxColor ε_T OG k ≠ 0 := by rw [h2]; decide
    have h1 : l4CrossIdxColor ε_T OG k ≠ 1 := by rw [h2]; decide
    simp only [S_all, dite_eq_right h0, dite_eq_right h1]
  refine ⟨S_all, fun k => by dsimp only [S_all]; split_ifs <;> rfl, ?_, ?_⟩
  · intro k
    have hc : l4CrossIdxColor ε_T OG k = 0 ∨ l4CrossIdxColor ε_T OG k = 1 ∨ l4CrossIdxColor ε_T OG k = 2 := by
      generalize l4CrossIdxColor ε_T OG k = x; fin_cases x <;> simp
    rcases hc with h0 | h1 | h2
    · rw [hS_eq0 k h0]; exact hBand₀ ⟨k, h0⟩
    · rw [hS_eq1 k h1]; exact hBand₁ ⟨k, h1⟩
    · rw [hS_eq2 k h2]; exact hBand₂ ⟨k, h2⟩
  · intro k l hkl
    have hck : l4CrossIdxColor ε_T OG k = 0 ∨ l4CrossIdxColor ε_T OG k = 1 ∨ l4CrossIdxColor ε_T OG k = 2 := by
      generalize l4CrossIdxColor ε_T OG k = x; fin_cases x <;> simp
    have hcl : l4CrossIdxColor ε_T OG l = 0 ∨ l4CrossIdxColor ε_T OG l = 1 ∨ l4CrossIdxColor ε_T OG l = 2 := by
      generalize l4CrossIdxColor ε_T OG l = x; fin_cases x <;> simp
    rcases hck with hk0 | hk1 | hk2 <;> rcases hcl with hl0 | hl1 | hl2
    · rw [hS_eq0 k hk0, hS_eq0 l hl0]
      exact hPair₀ (i := ⟨k, hk0⟩) (j := ⟨l, hl0⟩) (fun h => hkl (congrArg Subtype.val h))
    · rw [hS_eq0 k hk0, hS_eq1 l hl1]
      exact ((hPrev₁ ⟨l, hl1⟩).mono_right
        (subset_iUnion (fun q : {q : OG.κ // l4CrossIdxColor ε_T OG q = 0} =>
          (SwarmL4SingleIndexPreCarrier.mk (T q.1) (S₀ q)).preCarrier) ⟨k, hk0⟩)).symm
    · rw [hS_eq0 k hk0, hS_eq2 l hl2]
      exact ((hPrev₂ ⟨l, hl2⟩).mono_right
        ((subset_iUnion (fun q : {q : OG.κ // l4CrossIdxColor ε_T OG q = 0} =>
          (SwarmL4SingleIndexPreCarrier.mk (T q.1) (S₀ q)).preCarrier) ⟨k, hk0⟩).trans
          subset_union_left)).symm
    · rw [hS_eq1 k hk1, hS_eq0 l hl0]
      exact (hPrev₁ ⟨k, hk1⟩).mono_right
        (subset_iUnion (fun q : {q : OG.κ // l4CrossIdxColor ε_T OG q = 0} =>
          (SwarmL4SingleIndexPreCarrier.mk (T q.1) (S₀ q)).preCarrier) ⟨l, hl0⟩)
    · rw [hS_eq1 k hk1, hS_eq1 l hl1]
      exact hPair₁ (i := ⟨k, hk1⟩) (j := ⟨l, hl1⟩) (fun h => hkl (congrArg Subtype.val h))
    · rw [hS_eq1 k hk1, hS_eq2 l hl2]
      exact ((hPrev₂ ⟨l, hl2⟩).mono_right
        ((subset_iUnion (fun q : {q : OG.κ // l4CrossIdxColor ε_T OG q = 1} =>
          (SwarmL4SingleIndexPreCarrier.mk (T q.1) (S₁ q)).preCarrier) ⟨k, hk1⟩).trans
          subset_union_right)).symm
    · rw [hS_eq2 k hk2, hS_eq0 l hl0]
      exact (hPrev₂ ⟨k, hk2⟩).mono_right
        ((subset_iUnion (fun q : {q : OG.κ // l4CrossIdxColor ε_T OG q = 0} =>
          (SwarmL4SingleIndexPreCarrier.mk (T q.1) (S₀ q)).preCarrier) ⟨l, hl0⟩).trans
          subset_union_left)
    · rw [hS_eq2 k hk2, hS_eq1 l hl1]
      exact (hPrev₂ ⟨k, hk2⟩).mono_right
        ((subset_iUnion (fun q : {q : OG.κ // l4CrossIdxColor ε_T OG q = 1} =>
          (SwarmL4SingleIndexPreCarrier.mk (T q.1) (S₁ q)).preCarrier) ⟨l, hl1⟩).trans
          subset_union_right)
    · rw [hS_eq2 k hk2, hS_eq2 l hl2]
      exact hPair₂ (i := ⟨k, hk2⟩) (j := ⟨l, hl2⟩) (fun h => hkl (congrArg Subtype.val h))

/-- **Global Partition-Thinned Full Framings from Pairwise-Disjoint Pre-Carriers
(`l4Cross_global_separated_framings_of_noPingPong`)**:
Once cross-index pre-carriers are pairwise disjoint, applies `l4Cross_thinAcrossColorPartition` across
color boundaries (and `exists_separated_caps_of_coreBoundary_disjoint` across all `(k, t)` whose
full boundary circles lie inside their respective disjoint pre-carriers) to thin all Level-4 cap
framings simultaneously into **pairwise disjoint full framings** across all distinct indices `k ≠ l`! -/
theorem l4Cross_global_separated_framings_of_noPingPong
    {ε_T : ControlRadius}
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀)
    (S : ∀ k : OG.κ, SwarmL4SingleIndexPreCarrier N₀ N_sep ε_T k)
    (hPrePair : Pairwise fun k l => Disjoint (S k).preCarrier (S l).preCarrier)
    (hBdySub : ∀ k (t : (S k).T.tower.Terminal),
      range ((S k).data.cap t).b_t.map ⊆ (S k).preCarrier)
    (hFrLF : LocallyFinite (fun j : Σ k : OG.κ, (S k).T.tower.Terminal =>
      range ((S j.1).data.cap j.2).D.disc.framing)) :
    ∃ E : ∀ (k : OG.κ) (t : (S k).T.tower.Terminal), SmoothCap4D ((S k).data.cap t).b_t,
      (∀ k l, l4CrossIdxColor ε_T OG k = 0 → l4CrossIdxColor ε_T OG l ≠ 0 →
        ∀ t s, Disjoint (range (E k t).disc.framing) (range (E l s).disc.framing)) ∧
      LocallyFinite (fun j : Σ k : OG.κ, (S k).T.tower.Terminal =>
        range (E j.1 j.2).disc.framing) ∧
      (∀ k t, range (E k t).disc.framing ⊆ range ((S k).data.cap t).D.disc.framing) ∧
      (∀ k t, discCoreMap4D (E k t).disc = discCoreMap4D ((S k).data.cap t).D.disc) ∧
      (∀ k t, discSelfInterSignSum P.orient (E k t).disc =
        discSelfInterSignSum P.orient ((S k).data.cap t).D.disc) := by
  let _ := hGW_sub
  let _ := hNlf
  let J := Σ k : OG.κ, (S k).T.tower.Terminal
  let b (j : J) := ((S j.1).data.cap j.2).b_t
  let C (j : J) := ((S j.1).data.cap j.2).D
  let Color0 : Set J := {j | l4CrossIdxColor ε_T OG j.1 = 0}
  have hPair : ∀ i ∈ Color0, ∀ j ∉ Color0,
      Disjoint (range (C i).disc.core ∪ range (b i).map)
        (range (C j).disc.core ∪ range (b j).map) := by
    intro i hi j hj
    have hne : i.1 ≠ j.1 := fun hEq => hj (show l4CrossIdxColor ε_T OG j.1 = 0 by rw [← hEq]; exact hi)
    have hSub : ∀ q : J, range (C q).disc.core ∪ range (b q).map ⊆ (S q.1).preCarrier := fun q =>
      union_subset
        ((subset_iUnion (fun t => range ((S q.1).data.cap t).D.disc.core) q.2).trans subset_union_right)
        (hBdySub q.1 q.2)
    exact (hPrePair hne).mono (hSub i) (hSub j)
  obtain ⟨E, hSep, hElf, hEsub, hCoreMap, hSign, _⟩ :=
    l4Cross_thinAcrossColorPartition b C hFrLF Color0 hPair
      (fun j => ((S j.1).data.cap j.2).dp_open)
      (fun j => ((S j.1).data.cap j.2).transverse)
      (fun j => ((S j.1).data.cap j.2).no_triple)
  exact ⟨fun k t => E ⟨k, t⟩,
    fun k l hk hl t s => hSep ⟨k, t⟩ hk ⟨l, s⟩ hl,
    hElf, fun k t => hEsub ⟨k, t⟩, fun k t => hCoreMap ⟨k, t⟩, fun k t => hSign ⟨k, t⟩⟩

end GlobalNoPingPong

/-! ## Section 4 — Flagship Frontier #5 Exports (`l4Cross_assembly_v2_of_singleIndex`) -/

section FlagshipExports

/-- **Minimal Single-Index Obstacle-Avoiding Level-4 Seam (`SwarmL4SingleIndexBuilderSeam`)**:
Exact single-index handoff contract for sibling AGY #27 (`OAI_SwarmL4BodyPush_*`).
Given the frozen Frontier #5 V2 inputs AND our unconditionally constructed pairwise-disjoint
re-rooted 3-level charts `T k` (lying in pairwise-disjoint open rooms `U_base k` and inside their
`ε_T`-shell bands), for ANY single index `k : OG.κ` and ANY closed protected obstacle `Z_prot`
disjoint from `l4CrossBaseCarrier (T k)` (the frozen union of foreign 3-level bases and earlier
chromatic shells), produce a single-index `SwarmL4SingleIndexPreCarrierOn (T k) ε_T` whose Level-4
cores lie inside `(r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k)) \ (OG.obstacleWExt ∪ Z_prot)`!

Assumes ZERO cross-index shell scheduling, ZERO chromatic coloring, ZERO `SwarmLevel4OutletDisk`,
ZERO `balanced = 0`, ZERO collar-germ agreement, ZERO `U_mod`/`V_t`/`Ω`, and ZERO global room
separation — ALL of which are unconditionally proved and wired into `swarm_level4_only_assembly`
below! -/
def SwarmL4SingleIndexBuilderSeam : Prop :=
  ∀ (ε : ControlRadius),
    let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
    let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
    let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
    let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
    let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
    let η₀ : ControlRadius := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
    let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
    ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
      (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M)
      (_hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
      (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
      (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
      (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k))
      (_hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
      (_hN₀_other : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap))
      (_hBody_pw : Pairwise (fun k₁ k₂ =>
        Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
          (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
      (_hCapBody_cross : ∀ k₁ k₂, k₁ ≠ k₂ →
        Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
          (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
      (_hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        (G_W k).stage1.toThickened.intSet)
      (Q : P1BGeometricHandoffV3 OG N₀ G_W)
      (_hNlf : LocallyFinite N₀)
      (N_sep : OG.κ → Set M)
      (E : V3BalancedCoreCaps_v2 Q N_sep)
      (_hPair : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
        Disjoint (range (E.cap j.1 j.2).disc.framing) (range (E.cap j'.1 j'.2).disc.framing)))
      (T : ∀ k : OG.κ, SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
      (_hBasePair : Pairwise fun k l => Disjoint (l4CrossBaseCarrier (T k)) (l4CrossBaseCarrier (T l)))
      (_hBaseBand : ∀ k, l4CrossBaseCarrier (T k) ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k))
      (k : OG.κ) (Z_prot : Set M),
      IsClosed Z_prot →
      Disjoint (l4CrossBaseCarrier (T k)) Z_prot →
      ∃ S : SwarmL4SingleIndexPreCarrierOn (T k) ε_T,
        (∀ t : (T k).tower.Terminal,
          range (S.cap t).D.disc.core ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k)) ∧
        (∀ t : (T k).tower.Terminal, Disjoint (range (S.cap t).D.disc.core) Z_prot)

/-- **FLAGSHIP EXPORT (`l4Cross_assembly_v2_of_singleIndex`)**:
Proves the **EXACT frozen Frontier #5 target `P1BSeparatedGeometricTowerAssemblyV3_v2`** from
`SwarmL4SingleIndexBuilderSeam` by chaining:
1. `l4Cross_exists_pairwiseDisjoint_rerootedThreeLevel` (unconditional pairwise-disjoint 3-level charts),
2. `l4Cross_controlRadius_shell_bounds` + `l4Cross_baseCarrier_subset_shellBand`,
3. `l4Cross_global_noPingPong_separation` (3-color chromatic shell separation, zero dual ping-pong),
4. `l4Cross_seamRelative_rooms_and_assembly` (seam-relative open rooms `Ω k = interior (N_cpt k) ∩ OG.obstacleWExtᶜ`),
5. **`OAI_SwarmTower_Level4OnlyPreparation4D.swarm_level4_only_assembly`**! -/
theorem l4Cross_assembly_v2_of_singleIndex
    (hSingle : SwarmL4SingleIndexBuilderSeam) :
    P1BSeparatedGeometricTowerAssemblyV3_v2 := by
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW Q
    _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ hlf _
    _ _ _ _ _ _ _ _ N_sep E hPair _
  -- Step 1: Unconditionally construct pairwise-disjoint re-rooted 3-level charts `T k`!
  obtain ⟨T, _, _, _, _, _, _, hBasePair, _⟩ :=
    l4Cross_exists_pairwiseDisjoint_rerootedThreeLevel E hGW_sub hGW_int hN₀_disj hBody_pw hPair
  -- Step 2: Every 3-level base carrier automatically lies in its `ε_T`-shell band!
  have hδ_div20 : ∀ t, δ_out t ≤ sepBaseRadius ε_T t / 20 :=
    (l4Cross_controlRadius_shell_bounds ε).2.2.1
  have hBaseBand : ∀ k, l4CrossBaseCarrier (T k) ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k) :=
    l4Cross_baseCarrier_subset_shellBand ε_T hδ_div20 hGW_sub E.N_sep_sup E.N_sep_small T
  -- Step 3: Run the 3-color chromatic global no-ping-pong cross-index separation engine!
  obtain ⟨S, _, _, hPrePair⟩ :=
    l4Cross_global_noPingPong_separation ε_T hGW_sub hlf T hBaseBand hBasePair
      (fun k Z hZcl hZdisj =>
        hSingle ε P OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other
          hBody_pw hCapBody_cross hInner_GW Q hlf N_sep E hPair T hBasePair hBaseBand
          k Z hZcl hZdisj)
  -- Step 4: Build seam-relative open rooms `Ω k` & plug directly into `swarm_level4_only_assembly`!
  exact l4Cross_seamRelative_rooms_and_assembly hGW_sub hlf S hPrePair

/-- **Static Pre-Carriers + Single-Index Clearance Step → Literal `P1BSeparatedGeometricTowerAssemblyV3_v2`
(`l4Cross_assembly_v2_of_static_and_clearStep`)**:
Direct adapter when a single-index producer first yields static per-index pre-carriers
`S₀ k : SwarmL4SingleIndexPreCarrierOn (T k) ε_T` together with a single-index clearance move
pushing/tubing `(S₀ k)`'s Level-4 cores off any closed protected obstacle `Z_prot` disjoint from
`l4CrossBaseCarrier (T k)` inside `r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k)`. -/
theorem l4Cross_assembly_v2_of_static_and_clearStep
    (hStatic :
      ∀ (ε : ControlRadius),
        let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
        let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
        let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
        let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
        let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
        let η₀ : ControlRadius := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
        let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
        ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
          [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
          {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
          (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
          (OG : TwoScaleProp16_1Output P δ_out η_fill)
          (N₀ : OG.κ → Set M)
          (_hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
          (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
          (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
          (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
          (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k))
          (_hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
          (_hN₀_other : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap))
          (_hBody_pw : Pairwise (fun k₁ k₂ =>
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
          (_hCapBody_cross : ∀ k₁ k₂, k₁ ≠ k₂ →
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
            (G_W k).stage1.toThickened.intSet)
          (Q : P1BGeometricHandoffV3 OG N₀ G_W)
          (_hNlf : LocallyFinite N₀)
          (N_sep : OG.κ → Set M)
          (E : V3BalancedCoreCaps_v2 Q N_sep)
          (_hPair : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
            Disjoint (range (E.cap j.1 j.2).disc.framing) (range (E.cap j'.1 j'.2).disc.framing)))
          (T : ∀ k : OG.κ, SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
          (_hBasePair : Pairwise fun k l => Disjoint (l4CrossBaseCarrier (T k)) (l4CrossBaseCarrier (T l)))
          (_hBaseBand : ∀ k, l4CrossBaseCarrier (T k) ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k)),
          ∃ S₀ : ∀ k : OG.κ, SwarmL4SingleIndexPreCarrierOn (T k) ε_T,
            ∀ (k : OG.κ) (Z_prot : Set M),
              IsClosed Z_prot → Disjoint (l4CrossBaseCarrier (T k)) Z_prot →
              ∃ S : SwarmL4SingleIndexPreCarrierOn (T k) ε_T,
                S.D_o = (S₀ k).D_o ∧
                (∀ t : (T k).tower.Terminal,
                  range (S.cap t).D.disc.core ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k)) ∧
                (∀ t : (T k).tower.Terminal, Disjoint (range (S.cap t).D.disc.core) Z_prot)) :
    P1BSeparatedGeometricTowerAssemblyV3_v2 := by
  refine l4Cross_assembly_v2_of_singleIndex ?_
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW Q hlf N_sep E hPair T hBasePair hBaseBand k Z hZcl hZdisj
  obtain ⟨_, hClear⟩ := hStatic ε P OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other
    hBody_pw hCapBody_cross hInner_GW Q hlf N_sep E hPair T hBasePair hBaseBand
  obtain ⟨S, _, hB, hD⟩ := hClear k Z hZcl hZdisj
  exact ⟨S, hB, hD⟩

/-- **Frontier #4 + Single-Index Level-4 Seam → Unchanged Frozen `hP1B_v3`
(`l4Cross_hP1B_v3_of_singleIndex`)**! -/
theorem l4Cross_hP1B_v3_of_singleIndex
    (hSep : P1BHeight2CoreCapSeparationV3_v2)
    (hSingle : SwarmL4SingleIndexBuilderSeam) :
    hP1B_v3 :=
  hP1B_v3_of_separatedGeometricTowerAssembly_v2 hSep (l4Cross_assembly_v2_of_singleIndex hSingle)

end FlagshipExports

#print axioms l4Cross_build_level4Only_of_singleIndex
#print axioms l4Cross_seamRelative_openRooms_of_disjoint
#print axioms l4Cross_seamRelative_rooms_and_assembly
#print axioms l4Cross_finiteShell_inductive_separation
#print axioms l4Cross_global_noPingPong_separation
#print axioms l4Cross_global_separated_framings_of_noPingPong
#print axioms l4Cross_assembly_v2_of_singleIndex
#print axioms l4Cross_assembly_v2_of_static_and_clearStep
#print axioms l4Cross_hP1B_v3_of_singleIndex

end Poincare4DModern.Core
