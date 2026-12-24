import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_Level4OnlyPreparation4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_Assemble4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_PartitionThin4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_ProperThin4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_FinitePush4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_OddBatch4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #5 Cross-Index No-Ping-Pong Separation — Module 1: Disjoint 3-Level Charts, Single-Index Interface, 3-Color Chromatic `r`-Shells & Collar-Preserving Push-Down

Provides the geometric and topological foundations for global cross-index (`k ≠ l`) Level-4 carrier
separation without dual ping-pong, strictly on top of compiled hot artifacts (zero legacy
`OAI_SwarmTower_BodyStages4D` imports, zero edits to frozen/peer files):

1. **Unconditional Pairwise-Disjoint Re-Rooted 3-Level Charts (`l4Cross_exists_pairwiseDisjoint_rerootedThreeLevel`)**:
   Upgrades `swarm_exists_actual_rerooted_threeLevel` by first separating the compact 3-level
   pre-carriers `(G_W k).bodyCarrier ∪ ⋃ i, range (E.cap k i).disc.framing` via
   `sepLocallyFinite_disjointOpen` into pairwise-disjoint open rooms `U_base k`, then constructing
   every `T k : SwarmActualRerootedThreeLevel_ST N₀ N_sep k` strictly inside `U_base k` with
   `range (T k).collar.collarMap ⊆ (G_W k).stage1.toThickened.thickening ⊆ U_base k`.
   Hence ALL compact 3-level base carriers `l4CrossBaseCarrier (T k)` (and even full open 3-level
   chart images!) are unconditionally **pairwise disjoint** across all `k ≠ l`.
2. **Clean Per-Index Input Interface (`SwarmL4SinglePreOutletCap`, `SwarmL4SingleIndexPreCarrierOn`,
   `SwarmL4SingleIndexPreCarrier`)**:
   Packages a single index `k`'s re-rooted 3-level chart `T k`, embedded model outlet disks `D_o`,
   and body-clear, `OG.obstacleWExt`-avoiding, `ε_T`-controlled, regular, self-transverse,
   triple-free Level-4 pre-outlet caps carrying the kink-adjusted angle lift
   (`e(νD, Φ_col) + 2 s_D k(D) = 0`) — ZERO `SwarmLevel4OutletDisk`, ZERO `balanced = 0`, ZERO
   collar-germ agreement, ZERO `U_mod`/`V_t`/`Ω`, and ZERO cross-index disjointness assumed!
3. **3-Color Chromatic Adaptive `r`-Shell Partition (`l4CrossShell`, `l4CrossColor`)**:
   Partitions `OG.κ` into finite `ε_T`-shells with 3 chromatic colors:
   - Color `0`: `m % 2 = 0` (`m = 2q`), bands `sepEvenBand ε_T q`,
   - Color `1`: `m % 4 = 1` (`m = 4r + 1`), bands `sepOddBand ε_T (2r)`,
   - Color `2`: `m % 4 = 3` (`m = 4r + 3`), bands `sepOddBand ε_T (2r + 1)`.
   Proves `l4Cross_sameColor_diffShell_band_disjoint` (distinct shells of the SAME color have
   pairwise-disjoint open `r`-bands!), `l4Cross_shell_fiber_finite`, `l4Cross_locallyFinite_of_shellBand`,
   `l4Cross_isClosed_colorUnion`, and `l4Cross_chromatic_openRooms`.
4. **Proper Thinning, Cross-Color Partition Thinning & Collar-Preserving Finite Push-Down**:
   - `l4Cross_properThin_preOutletCap`: thins any `SwarmL4SinglePreOutletCap` into an open room `V`
     preserving `discCoreMap4D`, `dp_open`, `transverse`, `no_triple`, `discSelfInterSignSum`,
     `frameOrientSign4D`, `core_match`, `A_det`, and the exact same `θ₀` on a shrunken collar!
   - `l4Cross_thinAcrossColorPartition`: wraps `sepFamily_thinAcrossPartition` (`PartitionThin4D`) to
     separate full cap framings across chromatic color boundaries preserving all invariants.
   - `l4Cross_pushDown_off_fixedCaps_preserving_preCap`: wraps
     `l4Disk_pushDown_off_fixedCaps_preserving_invariants` with an automatic compact collar-annulus
     protection neighborhood `O ⊆ Z₀`, pushing a `SwarmL4SinglePreOutletCap` off any finite family of
     fixed caps while keeping `Z_extra` (own base, own collar, frozen earlier shells!) fixed
     pointwise and preserving EVERY `SwarmL4SinglePreOutletCap` invariant (`dp_open`, `transverse`,
     `no_triple`, `discSelfInterSignSum`, `frameOrientSign4D`, `core_match`, `A_det`, `θ₀`)!
   - `l4Cross_finiteBatch_pushDown_preserving_preCaps`: finite-induction cap-vs-cap separation across
     a finite batch inside an open room `N_win` fixing any closed `Z_frozen` disjoint from the batch.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Metric Topology
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Unconditional Pairwise-Disjoint Re-Rooted 3-Level Charts -/

section PairwiseDisjointThreeLevel

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}

/-- Compact 3-level base carrier `T.Φ '' (T.tower.support ∪ T.L) ∪ range T.collar.collarMap`. -/
def l4CrossBaseCarrier {k : OG.κ} (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k) : Set M :=
  T.Φ '' (T.tower.support ∪ T.L) ∪ range T.collar.collarMap

theorem isCompact_l4CrossBaseCarrier {k : OG.κ}
    (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k) :
    IsCompact (l4CrossBaseCarrier T) := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace outerCollarAnnulus := by
    have hc : IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖} :=
      isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
    let : CompactSpace StandardHandle := inferInstanceAs (CompactSpace (ClosedD2 × ClosedD2))
    exact isCompact_iff_compactSpace.mp hc.isCompact
  exact ((T.tower.compact_support.union T.compactL).image_of_continuousOn
    (T.smooth.continuousOn.mono T.base_sub)).union (isCompact_range T.collar.isEmbedding.continuous)

/-- Every `l4CrossBaseCarrier T` contains `sepGropeAnchor OG k` on `range (OG.b_W k).map`. -/
theorem sepGropeAnchor_mem_l4CrossBaseCarrier {k : OG.κ}
    (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k) :
    sepGropeAnchor OG k ∈ l4CrossBaseCarrier T := by
  right
  let p : attachingRegion :=
    ⟨(⟨torusBaseE0, mem_closedBall_zero_iff.mpr (by rw [norm_torusBaseE0])⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
  exact ⟨⟨p.1, by change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩,
    T.collar.outer_eq p⟩

/-- Every `l4CrossBaseCarrier T` lies inside `N_sep k` (assuming `N₀ k ⊆ N_sep k`). -/
theorem l4CrossBaseCarrier_subset_N_sep {k : OG.κ}
    (hNsep_sup : N₀ k ⊆ N_sep k) (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k) :
    l4CrossBaseCarrier T ⊆ N_sep k :=
  union_subset
    ((image_mono T.base_sub).trans (T.image_sub.trans (inter_subset_left.trans interior_subset)))
    (T.collar_sub.trans hNsep_sup)

/-- Every `l4CrossBaseCarrier T` lies inside the allowed V2 set `N₀ k ∪ OG.obstacleWExtᶜ`. -/
theorem l4CrossBaseCarrier_subset_allowed {k : OG.κ}
    (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k) :
    l4CrossBaseCarrier T ⊆ N₀ k ∪ OG.obstacleWExtᶜ :=
  union_subset
    ((image_mono T.base_sub).trans (T.image_sub.trans (inter_subset_right.trans subset_union_right)))
    (T.collar_sub.trans subset_union_left)

private theorem l4Cross_outerPoint_not_seam {b₀ b₁ : FramedDiskBoundary M OG.obstacleW}
    (C : OuterWhitneyCollar4D b₀ b₁) (p : outerCollarAnnulus)
    (hp : 1 / 2 < ‖(p.1.1 : Euc2)‖) :
    C.collarMap p ∉ range b₀.map := by
  rintro ⟨q, hq⟩
  have he : C.collarMap (oaiSeamPoint q) = b₀.map q := C.seam_eq q
  have h := C.isEmbedding.injective (he.trans hq)
  have hn := congrArg (fun x : outerCollarAnnulus => ‖(x.1.1 : Euc2)‖) h
  rw [oaiSeamPoint_norm q] at hn
  linarith

private lemma l4Cross_oldSeamPoint_of_half {b₀ : FramedDiskBoundary M OG.obstacleW}
    {L : Set M} {b₁ : FramedDiskBoundary M L}
    (C : OuterWhitneyCollar4D b₀ b₁) (p : outerCollarAnnulus)
    (hp : ‖(p.1.1 : Euc2)‖ = 1 / 2) :
    C.collarMap p ∈ range b₀.map := by
  let u := (2 : ℝ) • p.1.1.1
  have hu : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hp]; norm_num
  let q : attachingRegion :=
    ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, p.1.2), mem_sphere_zero_iff_norm.mpr hu⟩
  have he : oaiSeamPoint q = p := by
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext
      change (1 / 2 : ℝ) • ((2 : ℝ) • p.1.1.1) = p.1.1.1
      rw [smul_smul]; norm_num
    · rfl
  have hs : C.collarMap (oaiSeamPoint q) = b₀.map q := C.seam_eq q
  rw [he] at hs
  exact ⟨q, hs.symm⟩

set_option maxHeartbeats 0 in
private theorem l4Cross_exists_rerooted_threeLevel_in_open
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hPair : Pairwise (fun i j : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (E.cap i.1 i.2).disc.framing) (range (E.cap j.1 j.2).disc.framing)))
    (k : OG.κ) {U : Set M} (hUo : IsOpen U)
    (hBodyU : (G_W k).toEmbeddedCappedGrope4D.bodyCarrier ⊆ U)
    (hCapU : ∀ i : Height2CapIndex (G_W k), range (E.cap k i).disc.framing ⊆ U) :
    ∃ T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k,
      T.Φ '' T.W ⊆ U ∧
      range T.collar.collarMap ⊆ (G_W k).stage1.toThickened.thickening ∧
      l4CrossBaseCarrier T ⊆ U := by
  classical
  obtain ⟨δ, hδ, hδq, hPunc, b', C₀, hC₀, hCroot, hCN, hb', hFar₀⟩ :=
    swarm_fixedCollar_exists_root_exact Q hGW hN₀_disj k
  obtain ⟨S', hGenus, hCut, hA, hB⟩ := swarm_exists_rerooted_surface_stage Q k hδ hδq hPunc b' hb'
  have hSsub : S'.toThickened.thickening ⊆ (G_W k).stage1.toThickened.thickening :=
    hCut.symm ▸ swarm_rerooted_root_sub Q k (1 / 2 - δ)
  obtain ⟨G', hStage, hBodySub, hBodyEq, e, hBoundary, _, hSector⟩ :=
    swarm_height2_rebase_root (G_W k) S' hGenus hSsub hA hB
  have hRootClear : Disjoint (S'.toThickened.thickening \ range b'.map)
      (C₀.collarMap '' outerCollarClosedHalf) := by
    rw [hCut]
    exact swarm_root_exactCollar_clear_rerooted Q k hδ hδq hPunc C₀ hC₀
  have hUpper := swarm_root_exactCollar_disjoint_upper Q k hδ hδq hPunc C₀ hC₀
  have hBodyClear : Disjoint (G'.toEmbeddedCappedGrope4D.bodyCarrier \ range b'.map)
      (C₀.collarMap '' outerCollarClosedHalf) := by
    rw [disjoint_left]
    intro x hx hy
    rw [hBodyEq] at hx
    rcases hx.1 with (h | h) | h
    · exact disjoint_left.mp hRootClear ⟨h, hx.2⟩ hy
    · obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact disjoint_left.mp (hUpper j .first) (image_subset_range _ _ hy) hj
    · obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact disjoint_left.mp (hUpper j .second) (image_subset_range _ _ hy) hj
  have hOldB : Disjoint G'.toEmbeddedCappedGrope4D.bodyCarrier (range (OG.b_W k).map) := by
    rw [disjoint_left]
    rintro x hx ⟨p, rfl⟩
    let q : outerCollarAnnulus := ⟨p.1, by
      change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩
    have hq : 1 / 2 < ‖(q.1.1 : Euc2)‖ := by
      change 1 / 2 < ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num
    have he : C₀.collarMap q = (OG.b_W k).map p := C₀.outer_eq p
    rw [← he] at hx
    exact disjoint_left.mp hBodyClear ⟨hx, l4Cross_outerPoint_not_seam C₀ q hq⟩ ⟨q, hq.le, rfl⟩
  let Ω := (interior (N_sep k) ∩ OG.obstacleWExtᶜ) ∩ U
  have hΩ : IsOpen Ω := (isOpen_interior.inter OG.isClosed_obstacleWExt.isOpen_compl).inter hUo
  have hBodyΩ : G'.toEmbeddedCappedGrope4D.bodyCarrier ⊆ Ω := by
    intro x hx
    have hOld := (G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier (hBodySub hx)
    have hn : x ∈ N_sep k := E.N_sep_sup k (hGW k hOld)
    refine ⟨⟨interior_mono (E.N_sep_sup k) (hGW_int k ⟨hOld, fun hb => disjoint_left.mp hOldB hx hb⟩), ?_⟩,
      hBodyU (hBodySub hx)⟩
    rintro (hObs | hCol)
    · exact disjoint_left.mp (E.N_sep_disj k) hn hObs
    · obtain ⟨l, p, hp, rfl⟩ := mem_iUnion.mp hCol
      by_cases hkl : k = l
      · subst l
        have hge : 1 / 2 ≤ ‖(p.1.1 : Euc2)‖ := hp
        rcases hge.eq_or_lt with he | hlt
        · exact disjoint_left.mp hOldB hx (l4Cross_oldSeamPoint_of_half (OG.outerCollar k) p he.symm)
        · exact disjoint_left.mp (E.N_sep_outer k k) hn ⟨p, hlt, rfl⟩
      · exact disjoint_left.mp (E.N_sep_other k l hkl) hn ⟨p, rfl⟩
  let Ωi := Ω \ range C₀.collarMap
  let : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  have hΩi : IsOpen Ωi := hΩ.sdiff (isCompact_range C₀.isEmbedding.continuous).isClosed
  let cap (i : Height2CapIndex G') := (E.cap k (e i)).retagBoundary
    (fun p => (congrArg (fun w : FramedDiskBoundary M OG.obstacleW => w.map p) (hBoundary i)).symm)
  have hFrame (i : Height2CapIndex G') :
      (cap i).disc.framing = (E.cap k (e i)).disc.framing := rfl
  let E' : SwarmBalancedCapFamily G' P.orient Ω Ωi :=
    { cap := cap
      cap_sub := by
        intro i
        refine (swarm_cap_frame_sub_open_union_boundary (cap i).disc).trans (union_subset ?_ ?_)
        · rw [hFrame]
          exact fun x hx => ⟨⟨E.cap_open_int k _ hx, E.cap_open_ext k _ hx⟩,
            hCapU (e i) (image_subset_range _ _ hx)⟩
        · exact (height2CapBoundary_subset_body G' i).trans hBodyΩ
      cap_open_int := by
        intro i
        rw [hFrame]
        intro x hx
        exact ⟨⟨⟨E.cap_open_int k _ hx, E.cap_open_ext k _ hx⟩,
            hCapU (e i) (image_subset_range _ _ hx)⟩,
          fun hc => disjoint_left.mp (E.cap_open_body k (e i) k) hx
            (Or.inl (Or.inl (hCroot hc)))⟩
      cap_open_body := fun i => (E.cap_open_body k (e i) k).mono_right hBodySub
      cap_transverse_tripleFree := fun i => E.cap_transverse_tripleFree_ST k (e i)
      cap_balance := fun i => E.cap_balance k (e i)
      frame_pair := by
        intro i j hij
        rw [hFrame, hFrame]
        exact hPair (show (⟨k, e i⟩ : Σ l, Height2CapIndex (G_W l)) ≠ ⟨k, e j⟩ from
          fun h => hij (e.injective (by simpa using h)))
      body_sub := hBodyΩ
      sector_int := by
        intro i
        rw [hSector]
        intro x hx
        refine ⟨⟨swarm_capSector_sub_controlled_interior E hGW hGW_int k _ hx,
            hBodyU (swarm_capSector_sub_body (G_W k) (e i) false hx)⟩, ?_⟩
        have hbranch := swarm_capSector_sub_branch (G_W k) (e i) false hx
        intro hc
        generalize he : e i = a at hbranch
        rcases a with ⟨a, l⟩
        cases a with
        | inl j => exact disjoint_left.mp (hUpper j .first) hc hbranch
        | inr j => exact disjoint_left.mp (hUpper j .second) hc hbranch }
  obtain ⟨B, t, R, T, W, Φ, φ, htq, ht, hR, _, ha, hl, hatt, _, hWo, hVo, hWL, hVΩ, hφ, hcd,
      hbij, hinv, hProd, hGerm, hInt3, hTerm⟩ :=
    swarm_exists_generic_actual_threeLevel E' hΩ hΩi
  have hProdB : ∀ u v : Euc2, t ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      let z : complexTwoSpace := (oaiEuc2Iso u, R • oaiEuc2Iso v)
      z ∈ swarmIncomingGuard t R ∧ B.bodyTower.attachingBoundary.chart z = z ∧
        B.Φ z = G'.stage1.baseMap (euc2ProdToEuc4 (u, (2 * R) • v)) := by
    intro u v hu hu1 hv
    obtain ⟨hz, hc, he⟩ := hProd u v hu hu1 hv
    refine ⟨hz, ?_, ?_⟩
    · rwa [hatt] at hc
    · exact ((hGerm _ (Or.inr hz)).eq_of_nhds).symm.trans he
  obtain ⟨t', R', ht'q, ht', hR', _, hGuardSub, hRim, hProd'⟩ :=
    swarm_incoming_guard_shrink_rim B htq ht hR hProdB
  have hRootN : (G_W k).stage1.toThickened.thickening ⊆ N₀ k := fun x hx =>
    hGW k ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier (Or.inl (Or.inl hx)))
  have hR'1 : 2 * R' ≤ 1 := by linarith [B.R_in_lt_quarter]
  obtain ⟨b'', C, hCRoot', hColProd, hFar, hHalves, hOut⟩ :=
    swarm_exists_fullGuard_fixedCollar S' C₀ hSsub hCroot ((hN₀_disj k).mono_left hRootN)
      hRootClear ht'q ht' hR' hR'1
  have hCN' : range C.collarMap ⊆ N₀ k := hCRoot'.trans hRootN
  let L := swarmIncomingGuard t' R'
  have hWL' : T.support ∪ L ⊆ W := (union_subset_union Subset.rfl hGuardSub).trans hWL
  have hInj : InjOn Φ W := by
    intro x hx y hy he
    have h := φ.symm.injective (show φ.symm ⟨x, hx⟩ = φ.symm ⟨y, hy⟩ from
      Subtype.ext ((hφ ⟨x, hx⟩).symm.trans (he.trans (hφ ⟨y, hy⟩))))
    exact congrArg Subtype.val h
  have hP (p : outerCollarAnnulus) (hp : t' / 2 ≤ ‖(p.1.1 : Euc2)‖) (hq : ‖(p.1.1 : Euc2)‖ ≤ 1 / 2) :
      let z := T.attachingBoundary.chart ((2 : ℝ) • oaiEuc2Iso p.1.1.1, R' • oaiEuc2Iso p.1.2.1)
      z ∈ L ∧ Φ z = C.collarMap p := by
    let u := (2 : ℝ) • p.1.1.1
    have hu : t' ≤ ‖u‖ := by
      dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
    have hu1 : ‖u‖ ≤ 1 := by
      dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
    obtain ⟨hz, hchart, hEq⟩ := hProd' u p.1.2.1 hu hu1 (mem_closedBall_zero_iff.mp p.1.2.2)
    change (oaiEuc2Iso u, R' • oaiEuc2Iso p.1.2.1) ∈ L at hz
    have hchart' : T.attachingBoundary.chart (oaiEuc2Iso u, R' • oaiEuc2Iso p.1.2.1) =
        (oaiEuc2Iso u, R' • oaiEuc2Iso p.1.2.1) := hatt.symm ▸ hchart
    change T.attachingBoundary.chart ((2 : ℝ) • oaiEuc2Iso p.1.1.1, R' • oaiEuc2Iso p.1.2.1) ∈ L ∧ _
    have hUmap : oaiEuc2Iso u = (2 : ℝ) • oaiEuc2Iso p.1.1.1 := by
      dsimp [u]; exact oaiEuc2Iso.map_smul (2 : ℝ) p.1.1.1
    rw [← hUmap, hchart']
    refine ⟨hz, ?_⟩
    rw [(hGerm _ (Or.inr (hGuardSub hz))).eq_of_nhds, hEq, hStage, hColProd p hp hq]
  have hBaseClear : Disjoint (Φ '' T.interiorSupport) (C.collarMap '' outerCollarClosedHalf) := by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨p, hp, he⟩
    have hxW := hWL' (Or.inl (T.nostrict hx))
    have hC₀mem : Φ x ∈ C₀.collarMap '' outerCollarClosedHalf := hHalves ⟨p, hp, he⟩
    by_cases hxB : x ∈ B.bodyTower.interiorSupport
    · have hΦB := (hGerm x (Or.inl (B.bodyTower.nostrict hxB))).eq_of_nhds
      have hGB : Φ x ∈ G'.toEmbeddedCappedGrope4D.bodyCarrier :=
        hΦB.symm ▸ B.body_image_sub (mem_image_of_mem _ (B.bodyTower.nostrict hxB))
      have hbb : Φ x ∈ range b'.map := by
        by_contra hn
        exact disjoint_left.mp hBodyClear ⟨hGB, hn⟩ hC₀mem
      have hp1 : ‖(p.1.1 : Euc2)‖ = 1 / 2 := by
        have hge : 1 / 2 ≤ ‖(p.1.1 : Euc2)‖ := hp
        rcases hge.eq_or_lt with hh | hh
        · exact hh.symm
        · obtain ⟨q, hq, hEq⟩ := hOut p hh
          exact (l4Cross_outerPoint_not_seam C₀ q hq ((he.symm.trans hEq) ▸ hbb)).elim
      have hu : t' / 2 ≤ ‖(p.1.1 : Euc2)‖ := by rw [hp1]; linarith
      have hPval := hP p hu hp1.le
      let z : complexTwoSpace := ((2 : ℝ) • oaiEuc2Iso p.1.1.1, R' • oaiEuc2Iso p.1.2.1)
      have hzNorm : ‖z.1‖ = 1 := by
        change ‖(2 : ℝ) • oaiEuc2Iso p.1.1.1‖ = 1
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          LinearIsometryEquiv.norm_map, hp1]; norm_num
      have hzEq : T.attachingBoundary.chart z = z := by
        have h := (hProd' ((2 : ℝ) • p.1.1.1) p.1.2.1
          (by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hp1]; linarith)
          (by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hp1]; norm_num)
          (mem_closedBall_zero_iff.mp p.1.2.2)).2.1
        rw [hatt]; rw [LinearIsometryEquiv.map_smul] at h; exact h
      change T.attachingBoundary.chart z ∈ L ∧ Φ (T.attachingBoundary.chart z) = C.collarMap p at hPval
      rw [hzEq] at hPval
      have hzW := hWL' (Or.inr hPval.1)
      have hzx := hInj hzW hxW (hPval.2.trans he)
      exact hRim z hPval.1 hzNorm (hzx.symm ▸ hxB)
    · have hi := hInt3 (mem_image_of_mem _ ⟨hx, hxB⟩)
      exact hi.2 (image_subset_range _ _ hC₀mem)
  let T_out : SwarmActualRerootedThreeLevel_ST N₀ N_sep k :=
    { tower := T, admissible := ha, levels := hl, W := W, Φ := Φ, chart := φ,
      openW := hWo, openV := hVo, chart_eq := hφ, smooth := hcd, regular := hbij,
      injective := hInj, invSmooth := hinv, L := L, compactL := swarmIncomingGuard_compact t' R',
      base_sub := hWL', image_sub := hVΩ.trans inter_subset_left, innerBoundary := b'', collar := C,
      collar_sub := hCN', R := R', R_pos := hR', t₀ := t' / 2, t₀_lt := by linarith,
      product_eq := hP,
      old_inner_far := fun x hx => by
        obtain ⟨p, hp, he⟩ := hFar₀ hx
        exact ⟨p, hp, (hFar p hp.1).trans he⟩,
      base_clear := hBaseClear,
      terminal_sub := fun j => (hTerm j).trans (sdiff_subset.trans inter_subset_left) }
  have hΦW_U : T_out.Φ '' T_out.W ⊆ U := hVΩ.trans inter_subset_right
  have hColU : range T_out.collar.collarMap ⊆ U :=
    fun x hx => hBodyU (Or.inl (Or.inl (hCRoot' hx)))
  exact ⟨T_out, hΦW_U, hCRoot', union_subset ((image_mono hWL').trans hΦW_U) hColU⟩

/-- **Unconditional Pairwise-Disjoint Re-Rooted 3-Level Charts (`l4Cross_exists_pairwiseDisjoint_rerootedThreeLevel`)**:
Directly from the frozen V2 handoff inputs (`E`, `hGW`, `hGW_int`, `hN₀_disj`, `hBody_pw`, `hPair`),
unconditionally constructs a global family of re-rooted 3-level charts `T k` whose **entire open
chart images AND fixed collars** lie inside **pairwise-disjoint open rooms `U_base k`**!
Consequently `Pairwise (fun k l => Disjoint (l4CrossBaseCarrier (T k)) (l4CrossBaseCarrier (T l)))`
holds unconditionally with ZERO extra hypotheses! -/
theorem l4Cross_exists_pairwiseDisjoint_rerootedThreeLevel
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hBody_pw : Pairwise (fun k₁ k₂ =>
      Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
        (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
    (hPair : Pairwise (fun i j : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (E.cap i.1 i.2).disc.framing) (range (E.cap j.1 j.2).disc.framing))) :
    ∃ (T : ∀ k : OG.κ, SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
      (U_base : OG.κ → Set M),
      (∀ k, IsOpen (U_base k)) ∧
      (∀ k, (T k).Φ '' (T k).W ⊆ U_base k) ∧
      (∀ k, range (T k).collar.collarMap ⊆ (G_W k).stage1.toThickened.thickening) ∧
      (∀ k, l4CrossBaseCarrier (T k) ⊆ U_base k) ∧
      Pairwise (fun k l => Disjoint (U_base k) (U_base l)) ∧
      Pairwise (fun k l => Disjoint (l4CrossBaseCarrier (T k)) (l4CrossBaseCarrier (T l))) ∧
      (∀ k, l4CrossBaseCarrier (T k) ⊆ N_sep k) := by
  classical
  let K₃ (k : OG.κ) : Set M :=
    (G_W k).toEmbeddedCappedGrope4D.bodyCarrier ∪
      ⋃ i : Height2CapIndex (G_W k), range (E.cap k i).disc.framing
  have hK₃_cpt : ∀ k, IsCompact (K₃ k) := fun k => by
    let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact (G_W k).isCompact_bodyCarrier_v2.union
      (isCompact_iUnion fun i => isCompact_range (E.cap k i).disc.framing.continuous)
  have hK₃_sub : ∀ k, K₃ k ⊆ N_sep k := fun k =>
    union_subset
      ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans ((hGW k).trans (E.N_sep_sup k)))
      (iUnion_subset fun i => E.cap_sub k i)
  have hK₃_lf : LocallyFinite K₃ := E.N_sep_lf.subset hK₃_sub
  have hK₃_pw : Pairwise (fun k l => Disjoint (K₃ k) (K₃ l)) := by
    intro k l hkl
    refine Disjoint.union_left
      (Disjoint.union_right (hBody_pw hkl)
        (disjoint_iUnion_right.mpr fun j => (E.cap_foreign_body l j k hkl.symm).symm))
      (Disjoint.union_right
        (disjoint_iUnion_left.mpr fun i => E.cap_foreign_body k i l hkl)
        (disjoint_iUnion_left.mpr fun i => disjoint_iUnion_right.mpr fun j =>
          hPair (show (⟨k, i⟩ : Σ m, Height2CapIndex (G_W m)) ≠ ⟨l, j⟩ from
            fun h => hkl (congrArg Sigma.fst h))))
  obtain ⟨U_base, hUo, hK₃U, _, hUpw⟩ :=
    sepLocallyFinite_disjointOpen K₃ (fun _ => univ) hK₃_cpt hK₃_lf hK₃_pw
      (fun _ => isOpen_univ) (fun _ => subset_univ _)
  choose T hΦU hColRoot hBaseU using fun k =>
    l4Cross_exists_rerooted_threeLevel_in_open E hGW hGW_int hN₀_disj hPair k
      (hUo k) (subset_union_left.trans (hK₃U k))
      (fun i => (subset_iUnion (fun j => range (E.cap k j).disc.framing) i).trans
        (subset_union_right.trans (hK₃U k)))
  exact ⟨T, U_base, hUo, hΦU, hColRoot, hBaseU, hUpw,
    fun k l hkl => (hUpw hkl).mono (hBaseU k) (hBaseU l),
    fun k => l4CrossBaseCarrier_subset_N_sep (E.N_sep_sup k) (T k)⟩

end PairwiseDisjointThreeLevel

/-! ## Section 2 — Clean Per-Index Input Interface (`SwarmL4SingleIndexPreCarrier`) -/

section SingleIndexInterface

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M}

/-- **Single-Index Level-4 Pre-Outlet Cap (`SwarmL4SinglePreOutletCap`)**:
One regular, self-transverse, triple-free, `OG.obstacleWExt`-avoiding Level-4 cap `D` attached to
terminal outlet `t` of re-rooted 3-level chart `T`, avoiding `T`'s own 3-level base and own outer
collar half, matching `T.Φ ∘ (T.tower.terminalBoundary t).chart` on an annular collar
`{d < ‖u‖ < R_col}`, and carrying the kink-adjusted normal-block angle lift `θ₀`
(`e(νD, Φ_col) + 2 s_D k(D) = 0`).

Requires ZERO `SwarmLevel4OutletDisk`, ZERO `balanced = 0`, ZERO collar-germ agreement, ZERO
`U_mod`/`V_t`/`Ω`, and ZERO cross-index disjointness! -/
structure SwarmL4SinglePreOutletCap
    {k : OG.κ} (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k) (t : T.tower.Terminal) where
  b_t : FramedDiskBoundary M OG.obstacleWExt
  D : SmoothCap4D b_t
  dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
    discCoreMap4D D.disc u = discCoreMap4D D.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1
  transverse : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
    discCoreMap4D D.disc u = discCoreMap4D D.disc v →
    IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D D.disc) u v
  no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
    discCoreMap4D D.disc u = discCoreMap4D D.disc v →
    discCoreMap4D D.disc u = discCoreMap4D D.disc w → u = v ∨ u = w ∨ v = w
  openCore_avoid_ownBase : ∀ u : Euc2, ‖u‖ < 1 →
    discCoreMap4D D.disc u ∉ T.Φ '' (T.tower.support ∪ T.L)
  openCore_avoid_ownCollar : ∀ u : Euc2, ‖u‖ < 1 →
    discCoreMap4D D.disc u ∉ T.collar.collarMap '' outerCollarClosedHalf
  U_col : Set Euc4
  V_col : Set M
  Φ_inv : M → Euc4
  Ucol_open : IsOpen U_col
  Vcol_open : IsOpen V_col
  d : ℝ
  R_col : ℝ
  ε_col : ℝ
  d_pos : 0 < d
  d_lt1 : d < 1
  R_col_gt1 : 1 < R_col
  ε_col_pos : 0 < ε_col
  ann_sub_U : {q : Euc4 | d < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R_col ∧
    ‖(euc4ToEuc2Prod q).2‖ < ε_col} ⊆ U_col
  Φcol_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
    (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) U_col
  Φcol_bij : ∀ q ∈ U_col, Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) q) ∘
      (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm)) q)
  Φcol_maps : MapsTo (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) U_col V_col
  Φinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col
  Φ_left : ∀ q ∈ U_col, Φ_inv ((T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) q) = q
  Φ_right : ∀ y ∈ V_col, (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) (Φ_inv y) = y
  core_match : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_col →
    D.disc.extMap (euc2ProdToEuc4 (u, 0)) =
      (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0))
  θ₀ : Euc2 → ℝ
  A_det : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_col →
    0 < LinearMap.det (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap
  θ₀_cd : ContDiffOn ℝ ∞ θ₀ {u : Euc2 | d < ‖u‖ ∧ ‖u‖ < R_col}
  θ₀_cos : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_col →
    let N : ℤ := 2 * (frameOrientSign4D P.orient D.disc.extMap * (-discSelfInterSignSum P.orient D.disc))
    let A_adj := (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).comp
      (l4Disk_complexMulCLM ((OAIBridge.circlePow N
        (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val))
    Real.cos (θ₀ u) = A_adj (euc2BasisFun 0) 0 /
      Real.sqrt ((A_adj (euc2BasisFun 0) 0) ^ 2 + (A_adj (euc2BasisFun 0) 1) ^ 2)
  θ₀_sin : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_col →
    let N : ℤ := 2 * (frameOrientSign4D P.orient D.disc.extMap * (-discSelfInterSignSum P.orient D.disc))
    let A_adj := (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).comp
      (l4Disk_complexMulCLM ((OAIBridge.circlePow N
        (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val))
    Real.sin (θ₀ u) = A_adj (euc2BasisFun 0) 1 /
      Real.sqrt ((A_adj (euc2BasisFun 0) 0) ^ 2 + (A_adj (euc2BasisFun 0) 1) ^ 2)

/-- Every `SwarmL4SinglePreOutletCap` core automatically lies in `OG.obstacleWExtᶜ`. -/
lemma SwarmL4SinglePreOutletCap.core_sub_obsCompl
    {k : OG.κ} {T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k} {t : T.tower.Terminal}
    (C : SwarmL4SinglePreOutletCap T t) :
    range C.D.disc.core ⊆ OG.obstacleWExtᶜ :=
  fun _ hx ho => disjoint_left.mp C.D.disc.disjoint_K (C.D.disc.range_core_subset hx) ho

/-- On `‖u‖ = 1`, `C.D.disc.core` lands on `T.Φ '' (T.tower.terminalBoundary t).support ⊆ l4CrossBaseCarrier T`. -/
lemma SwarmL4SinglePreOutletCap.bdy_core_mem_base
    {k : OG.κ} {T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k} {t : T.tower.Terminal}
    (C : SwarmL4SinglePreOutletCap T t) (u : ClosedD2) (hu1 : ‖(u : Euc2)‖ = 1) :
    C.D.disc.core u ∈ T.Φ '' (T.tower.support ∪ T.L) := by
  rw [← discCoreMap4D_eq_core C.D.disc u]
  change C.D.disc.extMap (euc2ProdToEuc4 (u.1, 0)) ∈ _
  rw [C.core_match u.1 (hu1 ▸ C.d_lt1) (hu1 ▸ C.R_col_gt1)]
  have hatt : complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u.1, 0)) ∈ attachingCircle := by
    rw [attachingCircle_iff]
    simp [complexToEuc2CLE_A8_symm_norm, hu1]
  exact mem_image_of_mem T.Φ (Or.inl (T.tower.outlet_subset t (mem_image_of_mem _ hatt)))

/-- **Per-Index Level-4 Pre-Carrier on a Fixed Re-Rooted 3-Level Chart `T`** (`SwarmL4SingleIndexPreCarrierOn`):
Packages embedded model outlet disks `D_o`, body-clear Level-4 pre-outlet caps `cap`, within-index
pairwise open-core disjointness `core_pair`, and `ε_T`-control of the compact pre-carrier. -/
structure SwarmL4SingleIndexPreCarrierOn
    {k : OG.κ} (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k) (ε_T : ControlRadius) where
  D_o : T.tower.Terminal → ambientSelfMap
  D_diffeo : ∀ t, DiffeoOn (D_o t) (zeroSlice closedUnitDisk)
  D_germ : ∀ t, SameBoundaryGerm (D_o t) (T.tower.terminalBoundary t).chart
  D_avoid : ∀ t, Disjoint (D_o t '' zeroSlice (Metric.ball (0 : ℂ) 1)) (T.tower.support ∪ T.L)
  D_pair : Pairwise fun t₁ t₂ =>
    Disjoint (D_o t₁ '' zeroSlice (Metric.ball (0 : ℂ) 1))
      (D_o t₂ '' zeroSlice (Metric.ball (0 : ℂ) 1))
  cap : ∀ t : T.tower.Terminal, SwarmL4SinglePreOutletCap T t
  core_pair : Pairwise fun t₁ t₂ =>
    Disjoint (discCoreMap4D (cap t₁).D.disc '' OpenD2)
      (discCoreMap4D (cap t₂).D.disc '' OpenD2)
  small : HasControlDiameter r ε_T
    (l4CrossBaseCarrier T ∪ ⋃ t : T.tower.Terminal, range (cap t).D.disc.core)

/-- **Clean Per-Index Input Interface (`SwarmL4SingleIndexPreCarrier`)**:
For a single index `k : OG.κ`, packages the re-rooted 3-level chart `T` together with its
body-clear, `OG.obstacleWExt`-avoiding, `ε_T`-controlled Level-4 pre-caps (`SwarmL4SingleIndexPreCarrierOn`). -/
structure SwarmL4SingleIndexPreCarrier
    (N₀ N_sep : OG.κ → Set M) (ε_T : ControlRadius) (k : OG.κ) where
  T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k
  data : SwarmL4SingleIndexPreCarrierOn T ε_T

/-- Full compact pre-carrier `l4CrossBaseCarrier S.T ∪ ⋃ t, range (S.data.cap t).D.disc.core`
(before kink balancing and collar blending). -/
def SwarmL4SingleIndexPreCarrier.preCarrier
    {ε_T : ControlRadius} {k : OG.κ} (S : SwarmL4SingleIndexPreCarrier N₀ N_sep ε_T k) : Set M :=
  l4CrossBaseCarrier S.T ∪ ⋃ t : S.T.tower.Terminal, range (S.data.cap t).D.disc.core

/-- Open-room portion of the pre-carrier (excluding the compact outer collar at `OG.b_W k`):
`S.T.Φ '' (S.T.tower.support ∪ S.T.L) ∪ ⋃ t, range (S.data.cap t).D.disc.core ⊆ OG.obstacleWExtᶜ`. -/
def SwarmL4SingleIndexPreCarrier.chartAndCores
    {ε_T : ControlRadius} {k : OG.κ} (S : SwarmL4SingleIndexPreCarrier N₀ N_sep ε_T k) : Set M :=
  S.T.Φ '' (S.T.tower.support ∪ S.T.L) ∪ ⋃ t : S.T.tower.Terminal, range (S.data.cap t).D.disc.core

theorem SwarmL4SingleIndexPreCarrier.isCompact_preCarrier
    {ε_T : ControlRadius} {k : OG.κ} (S : SwarmL4SingleIndexPreCarrier N₀ N_sep ε_T k) :
    IsCompact S.preCarrier := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact (isCompact_l4CrossBaseCarrier S.T).union
    (isCompact_iUnion fun t => isCompact_range (S.data.cap t).D.disc.core.continuous)

theorem SwarmL4SingleIndexPreCarrier.chartAndCores_sub_obsCompl
    {ε_T : ControlRadius} {k : OG.κ} (S : SwarmL4SingleIndexPreCarrier N₀ N_sep ε_T k) :
    S.chartAndCores ⊆ OG.obstacleWExtᶜ :=
  union_subset
    ((image_mono S.T.base_sub).trans (S.T.image_sub.trans inter_subset_right))
    (iUnion_subset fun t => (S.data.cap t).core_sub_obsCompl)

theorem SwarmL4SingleIndexPreCarrier.preCarrier_sub_allowed
    {ε_T : ControlRadius} {k : OG.κ} (S : SwarmL4SingleIndexPreCarrier N₀ N_sep ε_T k) :
    S.preCarrier ⊆ N₀ k ∪ OG.obstacleWExtᶜ :=
  union_subset (l4CrossBaseCarrier_subset_allowed S.T)
    (iUnion_subset fun t => (S.data.cap t).core_sub_obsCompl.trans subset_union_right)

theorem SwarmL4SingleIndexPreCarrier.sepGropeAnchor_mem_preCarrier
    {ε_T : ControlRadius} {k : OG.κ} (S : SwarmL4SingleIndexPreCarrier N₀ N_sep ε_T k) :
    sepGropeAnchor OG k ∈ S.preCarrier :=
  Or.inl (sepGropeAnchor_mem_l4CrossBaseCarrier S.T)

end SingleIndexInterface

/-! ## Section 3 — 3-Color Chromatic Adaptive `r`-Shell Partition & Local Finiteness -/

section ChromaticShells

private lemma l4Cross_le_sepBase_div20_of_ccr_div
    {δ ρ : ControlRadius} {N₁ : ℕ} (hN₁ : 1 ≤ N₁) {C : ℝ} (hC : 0 < C)
    (h1280 : (1280 : ℝ) ≤ C * (4 * (N₁ : ℝ)))
    (hρ : ∀ x, ρ x ≤ chainControlRadius δ N₁ hN₁ x / C) (x : HalfLine) :
    ρ x ≤ sepBaseRadius δ x / 20 := by
  have h1 : (20 : ℝ) * ρ x ≤ sepBaseRadius δ x := by
    unfold sepBaseRadius chainControlRadius
    change 20 * ρ x ≤ infConvFun δ (4 * ((16 : ℕ) : ℝ)) (1 / (4 * ((16 : ℕ) : ℝ))) x
    have h64 : (4 * ((16 : ℕ) : ℝ)) = 64 := by norm_num
    rw [h64]
    refine le_ciInf fun z => ?_
    have hN1_pos : (0 : ℝ) < 4 * (N₁ : ℝ) := by positivity
    have hρx : ρ x ≤ (δ z / (4 * (N₁ : ℝ)) + (1 / (4 * (N₁ : ℝ))) * dist x z) / C :=
      (hρ x).trans (div_le_div_of_nonneg_right
        (infConvFun_le δ hN1_pos (by positivity) x z) hC.le)
    have hmul : 20 * ρ x ≤ δ z / (C * (4 * (N₁ : ℝ)) / 20) +
        (1 / (C * (4 * (N₁ : ℝ)) / 20)) * dist x z := by
      have hCN : C * (4 * (N₁ : ℝ)) ≠ 0 := (mul_pos hC hN1_pos).ne'
      have h1' : (δ z / (4 * (N₁ : ℝ)) + (1 / (4 * (N₁ : ℝ))) * dist x z) / C =
          (δ z + dist x z) / (C * (4 * (N₁ : ℝ))) := by field_simp [hC.ne', hN1_pos.ne']
      have h2' : δ z / (C * (4 * (N₁ : ℝ)) / 20) +
          (1 / (C * (4 * (N₁ : ℝ)) / 20)) * dist x z =
          20 * ((δ z + dist x z) / (C * (4 * (N₁ : ℝ)))) := by field_simp [hCN]
      rw [h2', ← h1']; linarith
    have h64_le : (64 : ℝ) ≤ C * (4 * (N₁ : ℝ)) / 20 := by linarith
    refine hmul.trans (add_le_add ?_ ?_)
    · exact div_le_div_of_nonneg_left (δ.pos z).le (by norm_num) h64_le
    · exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) h64_le) dist_nonneg
  linarith

/-- **Frontier #5 Control-Radius Adaptive Shell Scale Bounds (`l4Cross_controlRadius_shell_bounds`)**:
Every inner scale (`gropeHeightRaisingRadius δ_out`, `δ_out`, `η₀`, `chainControlRadius η_fill 3`)
sits strictly below `sepBaseRadius ε_T / 20`, and `η_fill ≤ sepBaseRadius ε_int / 20`. -/
theorem l4Cross_controlRadius_shell_bounds (ε : ControlRadius) :
    let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
    let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
    let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
    let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
    let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
    let η₀ : ControlRadius := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
    let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
    (∀ t, chainControlRadius η_fill 3 (by omega) t ≤ sepBaseRadius ε_T t / 20) ∧
    (∀ t, η₀ t ≤ sepBaseRadius ε_T t / 20) ∧
    (∀ t, δ_out t ≤ sepBaseRadius ε_T t / 20) ∧
    (∀ t, gropeHeightRaisingRadius δ_out t ≤ sepBaseRadius ε_T t / 20) ∧
    (∀ t, η_fill t ≤ sepBaseRadius ε_int t / 20) := by
  intro ε_W ε_int ε_T ε₁ η_fill η₀ δ_out
  have hηf3 : ∀ t, chainControlRadius η_fill 3 (by omega) t ≤ sepBaseRadius ε_T t / 20 := fun t =>
    l4Cross_le_sepBase_div20_of_ccr_div (δ := ε_T) (N₁ := 3) (by omega) (C := 192)
      (by norm_num) (by norm_num) (fun x => by
        have h1 := chainControlRadius_le η_fill (N := 3) (by omega) x
        have h2 := chainControlRadius_le ε₁ (N := 4) (by omega) x
        norm_num at h1 h2
        linarith) t
  have hη₀ : ∀ t, η₀ t ≤ sepBaseRadius ε_T t / 20 := fun t =>
    (chainControlRadius_le_self _ (by omega) t).trans (hηf3 t)
  have hδout : ∀ t, δ_out t ≤ sepBaseRadius ε_T t / 20 := fun t =>
    (chainControlRadius_le_self _ (by omega) t).trans (hη₀ t)
  have hgrope : ∀ t, gropeHeightRaisingRadius δ_out t ≤ sepBaseRadius ε_T t / 20 := fun t =>
    ((l4Disk_controlRadius_chain_bounds ε).1 t).trans (hδout t)
  have hηfill_int : ∀ t, η_fill t ≤ sepBaseRadius ε_int t / 20 := fun t =>
    l4Cross_le_sepBase_div20_of_ccr_div (δ := ε_int) (N₁ := 3) (by omega) (C := 192)
      (by norm_num) (by norm_num) (fun x => by
        have h1 := chainControlRadius_le ε₁ (N := 4) (by omega) x
        have h2 := chainControlRadius_le ε_T (N := 3) (by omega) x
        norm_num at h1 h2
        linarith) t
  exact ⟨hηf3, hη₀, hδout, hgrope, hηfill_int⟩

/-- **Generalized Adaptive Shell Inclusion (`l4Cross_small_set_subset_sepShellBand_of_le_div20`)**:
Any `ρ`-controlled set (`ρ ≤ sepBaseRadius δ / 20`) containing `x` lies inside
`r ⁻¹' sepShellBand δ (sepShellIdx δ (r x))`. -/
theorem l4Cross_small_set_subset_sepShellBand_of_le_div20
    {M : Type*} {r : M → HalfLine} {δ ρ : ControlRadius}
    (hρ : ∀ t, ρ t ≤ sepBaseRadius δ t / 20)
    {S : Set M} (hS : HasControlDiameter r ρ S) {x : M} (hx : x ∈ S) :
    S ⊆ r ⁻¹' sepShellBand δ (sepShellIdx δ (r x)) := by
  intro y hy
  set m := sepShellIdx δ (r x)
  obtain ⟨hlo_x, hhi_x⟩ := sepShellIdx_spec δ (r x)
  have hrb := (sepBaseRadius_on_shell_bounds δ m hlo_x hhi_x.le).2
  have hd : |(r x).1 - (r y).1| < ρ (r x) := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hS x hx y hy
  have h20 := hρ (r x)
  have hpos := (sepBaseRadius δ).pos (sepShellPt δ m)
  have hbd : |(r x).1 - (r y).1| < sepShellWidth δ m / 16 := by
    unfold sepShellWidth; linarith
  have habs := abs_lt.mp hbd
  have hlo : (sepShellPt δ m).1 - sepShellWidth δ m / 16 < (r y).1 := by linarith
  have hhi : (r y).1 < (sepShellPt δ (m + 1)).1 + sepShellWidth δ m / 16 := by linarith
  have hwp := sepShellWidth_pos δ m
  change r y ∈ sepShellBand δ m
  unfold sepShellBand
  split_ifs with hev
  · have hm : 2 * (m / 2) = m := by omega
    exact ⟨by rw [hm]; linarith, by rw [hm]; linarith⟩
  · have hm : 2 * (m / 2) + 1 = m := by omega
    have hm2 : 2 * (m / 2) + 2 = m + 1 := by omega
    have hm3 : 2 * (m / 2) + 3 = m + 2 := by omega
    have hp0 := sepShellPt_succ δ (2 * (m / 2))
    have hp2 := sepShellPt_succ δ (m + 1)
    have hw0 := sepShellWidth_step_bounds δ (2 * (m / 2))
    have hw1 := sepShellWidth_pos δ (m + 1)
    have hwm := sepShellWidth_step_bounds δ m
    refine ⟨?_, ?_⟩
    · rw [hm] at hp0 hw0; linarith
    · rw [hm2, hm3]; linarith

/-- **3-Color Chromatic Assignment on Adaptive `r`-Shells (`l4CrossColor`)**:
- Color `0`: even shells `m = 2q` (`sepShellBand` spans even band `[q, q]`),
- Color `1`: `m = 4r + 1` (`sepShellBand` spans `[2r, 2r + 1]`),
- Color `2`: `m = 4r + 3` (`sepShellBand` spans `[2r + 1, 2r + 2]`). -/
def l4CrossColor (m : ℕ) : Fin 3 :=
  if m % 2 = 0 then 0 else if m % 4 = 1 then 1 else 2

/-- **Key Chromatic Separation Lemma (`l4Cross_sameColor_diffShell_band_disjoint`)**:
For ANY two distinct shell indices `m ≠ n` sharing the same chromatic color
`l4CrossColor m = l4CrossColor n`, their open `r`-bands `sepShellBand δ m` and `sepShellBand δ n`
are **STRICTLY DISJOINT**! -/
theorem l4Cross_sameColor_diffShell_band_disjoint (δ : ControlRadius) {m n : ℕ}
    (hcol : l4CrossColor m = l4CrossColor n) (hne : m ≠ n) :
    Disjoint (sepShellBand δ m) (sepShellBand δ n) := by
  suffices hlt : ∀ a b : ℕ, l4CrossColor a = l4CrossColor b → a < b →
      Disjoint (sepShellBand δ a) (sepShellBand δ b) by
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt m n hcol h
    · exact (hlt n m hcol.symm h).symm
  intro a b hEq hab
  have hlast_lt : sepShellLast a < sepShellFirst b := by
    unfold l4CrossColor at hEq
    unfold sepShellLast sepShellFirst
    split_ifs at hEq with ha2 hb2 ha4 hb4 <;> simp_all <;> omega
  exact sepShellBand_disjoint_of_last_lt_first δ hlast_lt

section IndexedChromaticShells

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- Adaptive Level-4 `r`-shell index of `k : OG.κ` at scale `δ_shell` (e.g. `ε_T`). -/
def l4CrossShell (δ_shell : ControlRadius) (OG : TwoScaleProp16_1Output P δ_out η_fill) (k : OG.κ) : ℕ :=
  sepShellIdx δ_shell (r (sepGropeAnchor OG k))

/-- Chromatic color (`0`, `1`, or `2`) of index `k : OG.κ` at shell scale `δ_shell`. -/
def l4CrossIdxColor (δ_shell : ControlRadius) (OG : TwoScaleProp16_1Output P δ_out η_fill) (k : OG.κ) : Fin 3 :=
  l4CrossColor (l4CrossShell δ_shell OG k)

/-- Every Level-4 `δ_shell`-shell fiber `{k : OG.κ | l4CrossShell δ_shell OG k = m}` is **FINITE**. -/
theorem l4Cross_shell_fiber_finite
    (δ_shell : ControlRadius)
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀) (m : ℕ) :
    {k : OG.κ | l4CrossShell δ_shell OG k = m}.Finite := by
  let R : ℝ := (sepShellPt δ_shell (m + 1)).1
  have hH_cpt : IsCompact {z : HalfLine | z.1 ≤ R} := by
    have hImg : (Subtype.val : HalfLine → ℝ) '' {z : HalfLine | z.1 ≤ R} = Set.Icc (0 : ℝ) R := by
      ext t; constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨z.2, hz⟩
      · rintro ⟨h0, hR⟩; exact ⟨⟨t, h0⟩, hR, rfl⟩
    have hind : Topology.IsInducing (Subtype.val : HalfLine → ℝ) := Topology.IsInducing.subtypeVal
    exact hind.isCompact_iff.mpr (by rw [hImg]; exact isCompact_Icc)
  have hK_cpt : IsCompact (r ⁻¹' {z : HalfLine | z.1 ≤ R}) := by
    have hmem : r ⁻¹' {z : HalfLine | z.1 ≤ R}ᶜ ∈ Filter.cocompact M :=
      P.proper_r (Filter.mem_cocompact.mpr ⟨{z : HalfLine | z.1 ≤ R}, hH_cpt, Subset.rfl⟩)
    obtain ⟨C, hC_cpt, hC_sub⟩ := Filter.mem_cocompact.mp hmem
    exact hC_cpt.of_isClosed_subset (hH_cpt.isClosed.preimage P.continuous_r)
      (fun x hx => by_contra fun hxC => hC_sub hxC hx)
  have hfin : {k : OG.κ | (N₀ k ∩ (r ⁻¹' {z : HalfLine | z.1 ≤ R})).Nonempty}.Finite := by
    have hcov : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ {k : OG.κ | (N₀ k ∩ U).Nonempty}.Finite := by
      intro x
      obtain ⟨t, ht, htf⟩ := hNlf x
      obtain ⟨U, hUt, hUo, hxU⟩ := _root_.mem_nhds_iff.mp ht
      exact ⟨U, hUo, hxU, htf.subset fun k ⟨y, hyN, hyU⟩ => ⟨y, hyN, hUt hyU⟩⟩
    choose U hUo hxU hUf using hcov
    obtain ⟨s, hs⟩ := hK_cpt.elim_finite_subcover U hUo (fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩)
    refine (s.finite_toSet.biUnion fun x _ => hUf x).subset ?_
    rintro k ⟨y, hyN, hyK⟩
    rcases mem_iUnion₂.mp (hs hyK) with ⟨x, hxs, hyU⟩
    exact mem_iUnion₂.mpr ⟨x, hxs, y, hyN, hyU⟩
  refine hfin.subset fun k hk => ?_
  refine ⟨sepGropeAnchor OG k, hGW_sub k (sepGropeAnchor_mem_carrier G_W k), ?_⟩
  have hspec := (sepShellIdx_spec δ_shell (r (sepGropeAnchor OG k))).2
  change (r (sepGropeAnchor OG k)).1 ≤ (sepShellPt δ_shell (m + 1)).1
  have hkm : sepShellIdx δ_shell (r (sepGropeAnchor OG k)) = m := hk
  rw [← hkm]; exact hspec.le

/-- Any `N_sep k` (with `HasControlDiameter r δ_out (N_sep k)` and `δ_out ≤ sepBaseRadius ε_T / 20`)
and any `l4CrossBaseCarrier (T k)` automatically sit inside `r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k)`. -/
theorem l4Cross_baseCarrier_subset_shellBand
    (ε_T : ControlRadius) (hδ_div20 : ∀ t, δ_out t ≤ sepBaseRadius ε_T t / 20)
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNsep_sup : ∀ k, N₀ k ⊆ N_sep k)
    (hNsep_small : ∀ k, HasControlDiameter r δ_out (N_sep k))
    (T : ∀ k, SwarmActualRerootedThreeLevel_ST N₀ N_sep k) (k : OG.κ) :
    l4CrossBaseCarrier (T k) ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k) := by
  have hNsub : N_sep k ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k) :=
    l4Cross_small_set_subset_sepShellBand_of_le_div20 hδ_div20 (hNsep_small k)
      (hNsep_sup k (hGW_sub k (sepGropeAnchor_mem_carrier G_W k)))
  exact (l4CrossBaseCarrier_subset_N_sep (hNsep_sup k) (T k)).trans hNsub

/-- Any family `A : OG.κ → Set M` confined to its Level-4 shell bands
`r ⁻¹' sepShellBand δ_shell (l4CrossShell δ_shell OG k)` is AUTOMATICALLY `HasControlDiameter r δ_shell`
and `LocallyFinite` (anchored via `l4Disk_locallyFinite_of_controlled_meeting` or shell-fiber finiteness)! -/
theorem l4Cross_locallyFinite_of_shellBand
    (δ_shell : ControlRadius)
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀)
    (A : OG.κ → Set M)
    (hBand : ∀ k, A k ⊆ r ⁻¹' sepShellBand δ_shell (l4CrossShell δ_shell OG k)) :
    (∀ k, HasControlDiameter r δ_shell (A k)) ∧ LocallyFinite A := by
  have hSmall : ∀ k, HasControlDiameter r δ_shell (A k) := fun k =>
    (hasControlDiameter_sepShellBand δ_shell (l4CrossShell δ_shell OG k)).mono (hBand k)
  have hLF : LocallyFinite A := by
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    let F : OG.κ → Set M := fun k => A k ∪ {sepGropeAnchor OG k}
    have hF_band : ∀ k, F k ⊆ r ⁻¹' sepShellBand δ_shell (l4CrossShell δ_shell OG k) := fun k =>
      union_subset (hBand k) (by
        intro x hx; rw [mem_singleton_iff.mp hx]
        set m := l4CrossShell δ_shell OG k
        have hsp : (sepShellPt δ_shell m).1 ≤ (r (sepGropeAnchor OG k)).1 ∧
            (r (sepGropeAnchor OG k)).1 < (sepShellPt δ_shell (m + 1)).1 :=
          sepShellIdx_spec δ_shell (r (sepGropeAnchor OG k))
        have hwp := sepShellWidth_pos δ_shell m
        change r (sepGropeAnchor OG k) ∈ sepShellBand δ_shell m
        unfold sepShellBand
        split_ifs with hev
        · have hm : 2 * (m / 2) = m := by omega
          exact ⟨by rw [hm]; linarith [hsp.1], by rw [hm]; linarith [hsp.2]⟩
        · have hm : 2 * (m / 2) + 1 = m := by omega
          have hm2 : 2 * (m / 2) + 2 = m + 1 := by omega
          have hm3 : 2 * (m / 2) + 3 = m + 2 := by omega
          have hp0 := sepShellPt_succ δ_shell (2 * (m / 2))
          have hp2 := sepShellPt_succ δ_shell (m + 1)
          have hw0 := sepShellWidth_step_bounds δ_shell (2 * (m / 2))
          have hw1 := sepShellWidth_pos δ_shell (m + 1)
          have hwm := sepShellWidth_step_bounds δ_shell m
          refine ⟨?_, ?_⟩
          · rw [hm] at hp0 hw0; linarith [hsp.1, hp0, hw0.1, hwp]
          · rw [hm2, hm3]; linarith [hsp.2, hp2, hw1])
    have hF_lf : LocallyFinite F :=
      l4Disk_locallyFinite_of_controlled_meeting P.continuous_r P.proper_r hNlf
        (fun k => (hasControlDiameter_sepShellBand δ_shell (l4CrossShell δ_shell OG k)).mono (hF_band k))
        (fun k => ⟨sepGropeAnchor OG k, Or.inr rfl, hGW_sub k (sepGropeAnchor_mem_carrier G_W k)⟩)
    exact hF_lf.subset fun _ => subset_union_left
  exact ⟨hSmall, hLF⟩

/-- Any union of compact sets `K k ⊆ r ⁻¹' sepShellBand δ_shell (l4CrossShell δ_shell OG k)` over
an arbitrary subset `S ⊆ OG.κ` (in particular, all indices of colors `< c`, or all foreign indices
`l ≠ k`) is **CLOSED**! -/
theorem l4Cross_isClosed_subset_union
    (δ_shell : ControlRadius)
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀)
    (A : OG.κ → Set M) (hAc : ∀ k, IsCompact (A k))
    (hBand : ∀ k, A k ⊆ r ⁻¹' sepShellBand δ_shell (l4CrossShell δ_shell OG k))
    (S : Set OG.κ) :
    IsClosed (⋃ k : S, A k.1) := by
  have hLF := (l4Cross_locallyFinite_of_shellBand δ_shell hGW_sub hNlf A hBand).2
  exact (hLF.comp_injective Subtype.val_injective).isClosed_iUnion fun k => (hAc k.1).isClosed

/-- **Chromatic Open Shell Windows (`l4Cross_chromatic_openRooms`)**:
For any chromatic color `c : Fin 3` and any closed frozen obstacle `Z_prev` (e.g. all carriers of
earlier colors `< c`), the shell working rooms
`W_m := (r ⁻¹' sepShellBand δ_shell m) \ (OG.obstacleWExt ∪ Z_prev)`
over all shells `m` with `l4CrossColor m = c` are **OPEN**, **`δ_shell`-controlled**, **obstacle-
and `Z_prev`-disjoint**, and **PAIRWISE DISJOINT** across all distinct shells `m ≠ n` of color `c`! -/
theorem l4Cross_chromatic_openRooms
    (δ_shell : ControlRadius) (c : Fin 3) {Z_prev : Set M} (hZc : IsClosed Z_prev) :
    let W (m : {m : ℕ // l4CrossColor m = c}) : Set M :=
      (r ⁻¹' sepShellBand δ_shell m.1) \ (OG.obstacleWExt ∪ Z_prev)
    (∀ m, IsOpen (W m)) ∧
    (∀ m, HasControlDiameter r δ_shell (W m)) ∧
    (∀ m, Disjoint (W m) OG.obstacleWExt) ∧
    (∀ m, Disjoint (W m) Z_prev) ∧
    Pairwise (fun m n => Disjoint (W m) (W n)) := by
  intro W
  refine ⟨fun m => ((isOpen_sepShellBand δ_shell m.1).preimage P.continuous_r).sdiff
      (OG.isClosed_obstacleWExt.union hZc),
    fun m => (hasControlDiameter_sepShellBand δ_shell m.1).mono sdiff_subset,
    fun m => disjoint_left.mpr fun _ hx ho => hx.2 (Or.inl ho),
    fun m => disjoint_left.mpr fun _ hx hz => hx.2 (Or.inr hz),
    fun m n hne => ?_⟩
  have hne' : m.1 ≠ n.1 := fun h => hne (Subtype.ext h)
  have hd := l4Cross_sameColor_diffShell_band_disjoint δ_shell (m.2.trans n.2.symm) hne'
  exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp hd hx.1 hy.1

end IndexedChromaticShells

end ChromaticShells

/-! ## Section 4 — Proper Thinning, Cross-Color Partition Thinning & Collar-Preserving Finite Push-Down -/

section ThinningAndPushDown

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M}

/-- **Collar-Preserving Proper Thinning of a `SwarmL4SinglePreOutletCap` (`l4Cross_properThin_preOutletCap`)**:
Thins the open-base framing of any `C : SwarmL4SinglePreOutletCap T t` into an arbitrary open room `V`
(using `SmoothCap4D.thinNormal` with `R_thin = max (max (1/2) r_col) C.d`), preserving:
- `discCoreMap4D` identically,
- `range framing ⊆ range C.D.disc.framing` and `openBase ⊆ V`,
- `extMap` identically on the entire open outer collar `{d' < ‖(euc4ToEuc2Prod z).1‖}` (including `1 < ‖u‖ < C.R_col`!),
- `dp_open`, `transverse`, `no_triple`, `discSelfInterSignSum`, `frameOrientSign4D`, `core_match`,
  `A_det`, and the **exact same angle lift `C.θ₀`** on `{d' < ‖u‖ < C.R_col}`! -/
theorem l4Cross_properThin_preOutletCap
    {k : OG.κ} {T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k} {t : T.tower.Terminal}
    (C : SwarmL4SinglePreOutletCap T t)
    {V : Set M} (hVo : IsOpen V)
    (hCore : ∀ u : ClosedD2, (u : Euc2) ∈ OpenD2 → C.D.disc.core u ∈ V)
    (r_col : ℝ) (hrcol : r_col < 1)
    (hCollar : ∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
      (p.1 : Euc2) ∈ OpenD2 → C.D.disc.framing p ∈ V) :
    ∃ C' : SwarmL4SinglePreOutletCap T t,
      C'.b_t = C.b_t ∧
      range C'.D.disc.framing ⊆ range C.D.disc.framing ∧
      C'.D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V ∧
      discCoreMap4D C'.D.disc = discCoreMap4D C.D.disc ∧
      range C'.D.disc.core = range C.D.disc.core ∧
      discSelfInterSignSum P.orient C'.D.disc = discSelfInterSignSum P.orient C.D.disc := by
  let R : ℝ := max (max (1 / 2) r_col) C.d
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans (le_max_left _ _))
  have hR1 : R < 1 := max_lt (max_lt (by norm_num) hrcol) C.d_lt1
  let L : Set Euc4 := euc2ProdToEuc4 '' (closedBall (0 : Euc2) R ×ˢ {(0 : Euc2)})
  have hLc : IsCompact L :=
    ((isCompact_closedBall _ _).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hLV : L ⊆ C.D.disc.extMap ⁻¹' V := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have hv0 : v = 0 := hv; subst v
    have hnorm : ‖u‖ ≤ R := mem_closedBall_zero_iff.mp hu
    let a : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (hnorm.trans hR1.le)⟩
    change C.D.disc.extMap (handleToEuc4 (a, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ V
    rw [C.D.disc.extMap_eq]
    exact hCore a (mem_ball_zero_iff.mpr (hnorm.trans_lt hR1))
  obtain ⟨η, hη, hηL⟩ := hLc.exists_thickening_subset_open
    (hVo.preimage C.D.disc.contMDiff_extMap.continuous) hLV
  let ρ := min 1 (η / 2)
  have hρ0 : 0 < ρ := lt_min zero_lt_one (by positivity)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  let D' := C.D.thinNormal hρ0 hρ1 hR0 hR1
  have hD'_sub : range D'.disc.framing ⊆ range C.D.disc.framing :=
    C.D.thinNormal_range_subset hρ0 hρ1 hR0 hR1
  have hD'_V : D'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases hpr : ‖(p.1 : Euc2)‖ ≤ R
    · change (C.D.thinNormal hρ0 hρ1 hR0 hR1).disc.framing p ∈ V
      rw [C.D.thinNormal_framing_of_le hρ0 hρ1 hR0 hR1 p hpr]
      apply hηL
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
        ⟨(p.1.1, 0), ⟨mem_closedBall_zero_iff.mpr hpr, rfl⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]; unfold scaleV4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ • p.2.1) p.1.1 0
      rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0] at h
      have hρle : ρ ≤ η / 2 := min_le_right _ _
      nlinarith only [h, hρle, hρ0, mem_closedBall_zero_iff.mp p.2.2, hη]
    · let s : ℝ := thinNormalScale ρ R ‖(p.1 : Euc2)‖
      have hs0 : 0 ≤ s := hρ0.le.trans (thinNormalScale_bounds hρ1 _).1
      have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ1 _).2
      let q : StandardHandle := (p.1, ⟨s • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
      change C.D.disc.framing q ∈ V
      exact hCollar q (((le_max_right _ _).trans (le_max_left _ _)).trans (le_of_not_ge hpr)) hp
  have hCoreMap : discCoreMap4D D'.disc = discCoreMap4D C.D.disc := by
    funext u
    change C.D.disc.extMap (thinNormalMap4D ρ R (euc2ProdToEuc4 (u, 0))) = _
    rw [thinNormalMap4D_core]; rfl
  have hRangeCore : range D'.disc.core = range C.D.disc.core :=
    congrArg range (funext (C.D.thinNormal_core_eq hρ0 hρ1 hR0 hR1))
  obtain ⟨hdp, htr, hnt, hSign⟩ :=
    l4Disk_preserve_dp_invariants_of_eqCore P.orient C.D D' (fun u _ => congrFun hCoreMap u)
      C.dp_open C.transverse C.no_triple
  let d' : ℝ := (1 + R) / 2
  have hd'_gt_d : C.d < d' := by
    have h1 : C.d ≤ R := le_max_right _ _
    dsimp only [d']; linarith
  have hd'_pos : 0 < d' := C.d_pos.trans hd'_gt_d
  have hd'_lt1 : d' < 1 := by dsimp only [d']; linarith
  have hExt_eq_near : ∀ u : Euc2, d' < ‖u‖ →
      D'.disc.extMap =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))] C.D.disc.extMap := by
    intro u hu
    let O_u : Set Euc4 := {z : Euc4 | d' < ‖(euc4ToEuc2Prod z).1‖}
    have hOu_open : IsOpen O_u :=
      isOpen_lt continuous_const (continuous_norm.comp (continuous_fst.comp continuous_euc4ToEuc2Prod))
    have hmem : euc2ProdToEuc4 (u, 0) ∈ O_u := by
      change d' < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1‖
      rwa [euc4ToEuc2Prod_euc2ProdToEuc4]
    refine Filter.eventually_of_mem (hOu_open.mem_nhds hmem) fun z hz => ?_
    change C.D.disc.extMap (thinNormalMap4D ρ R z) = C.D.disc.extMap z
    rw [thinNormalMap4D_eq_id_of_ge hR1 (le_of_lt hz)]
  have hFderiv_eq : ∀ u : Euc2, d' < ‖u‖ →
      fderiv ℝ (C.Φ_inv ∘ D'.disc.extMap) (euc2ProdToEuc4 (u, 0)) =
        fderiv ℝ (C.Φ_inv ∘ C.D.disc.extMap) (euc2ProdToEuc4 (u, 0)) := fun u hu =>
    ((hExt_eq_near u hu).fun_comp C.Φ_inv).fderiv_eq
  have hOrient_eq : frameOrientSign4D P.orient D'.disc.extMap = frameOrientSign4D P.orient C.D.disc.extMap := by
    let u₀ : Euc2 := euc2BasisFun 0
    have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀, euc2BasisFun]
    have hu₀_in : u₀ ∈ ClosedD2 := mem_closedBall_zero_iff.mpr hu₀_norm.le
    have h1 : frameOrientSignAt4D P.orient D'.disc.extMap u₀ = frameOrientSign4D P.orient D'.disc.extMap :=
      frameOrientSignAt4D_const P.orient D'.disc.contMDiff_extMap
        (fun u hu => D'.bij_fderiv (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)) hu₀_in
    have h2 : frameOrientSignAt4D P.orient C.D.disc.extMap u₀ = frameOrientSign4D P.orient C.D.disc.extMap :=
      frameOrientSignAt4D_const P.orient C.D.disc.contMDiff_extMap
        (fun u hu => C.D.bij_fderiv (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)) hu₀_in
    rw [← h1, ← h2]
    have hev := hExt_eq_near u₀ (hu₀_norm.symm ▸ hd'_lt1)
    have hpt : D'.disc.extMap (euc2ProdToEuc4 (u₀, 0)) = C.D.disc.extMap (euc2ProdToEuc4 (u₀, 0)) :=
      hev.eq_of_nhds
    dsimp only [frameOrientSignAt4D]
    rw [hpt, (hev.fun_comp (chartAt Euc4 (C.D.disc.extMap (euc2ProdToEuc4 (u₀, 0))))).fderiv_eq]
  refine ⟨{
    b_t := C.b_t
    D := D'
    dp_open := hdp
    transverse := htr
    no_triple := hnt
    openCore_avoid_ownBase := fun u hu => by
      rw [congrFun hCoreMap u]; exact C.openCore_avoid_ownBase u hu
    openCore_avoid_ownCollar := fun u hu => by
      rw [congrFun hCoreMap u]; exact C.openCore_avoid_ownCollar u hu
    U_col := C.U_col
    V_col := C.V_col
    Φ_inv := C.Φ_inv
    Ucol_open := C.Ucol_open
    Vcol_open := C.Vcol_open
    d := d'
    R_col := C.R_col
    ε_col := C.ε_col
    d_pos := hd'_pos
    d_lt1 := hd'_lt1
    R_col_gt1 := C.R_col_gt1
    ε_col_pos := C.ε_col_pos
    ann_sub_U := fun q hq => C.ann_sub_U ⟨hd'_gt_d.trans hq.1, hq.2.1, hq.2.2⟩
    Φcol_cd := C.Φcol_cd
    Φcol_bij := C.Φcol_bij
    Φcol_maps := C.Φcol_maps
    Φinv_cd := C.Φinv_cd
    Φ_left := C.Φ_left
    Φ_right := C.Φ_right
    core_match := fun u h1 h2 => by
      have h0 := congrFun hCoreMap u
      change D'.disc.extMap (euc2ProdToEuc4 (u, 0)) = C.D.disc.extMap (euc2ProdToEuc4 (u, 0)) at h0
      rw [h0]; exact C.core_match u (hd'_gt_d.trans h1) h2
    θ₀ := C.θ₀
    A_det := fun u h1 h2 => by
      rw [hFderiv_eq u h1]; exact C.A_det u (hd'_gt_d.trans h1) h2
    θ₀_cd := C.θ₀_cd.mono fun u hu => ⟨hd'_gt_d.trans hu.1, hu.2⟩
    θ₀_cos := fun u h1 h2 => by
      dsimp only
      rw [hOrient_eq, hSign, hFderiv_eq u h1]
      exact C.θ₀_cos u (hd'_gt_d.trans h1) h2
    θ₀_sin := fun u h1 h2 => by
      dsimp only
      rw [hOrient_eq, hSign, hFderiv_eq u h1]
      exact C.θ₀_sin u (hd'_gt_d.trans h1) h2
  }, rfl, hD'_sub, hD'_V, hCoreMap, hRangeCore, hSign⟩

/-- **Cross-Color Partition Thinning (`l4Cross_thinAcrossColorPartition`)**:
Wraps `OAI_SwarmSep_PartitionThin4D.sepFamily_thinAcrossPartition` to separate full Level-4 cap
framings across any two-color partition `S ⊆ J` (e.g. `color k < c` vs `color l ≥ c`) from
core-plus-boundary clearance alone, preserving `discCoreMap4D`, `dp_open`, `transverse`,
`no_triple`, `discSelfInterSignSum`, and fixed outer collars! -/
theorem l4Cross_thinAcrossColorPartition
    {J : Type} (b : J → FramedDiskBoundary M OG.obstacleWExt)
    (C : ∀ j, SmoothCap4D (b j))
    (hLF : LocallyFinite (fun j => range (C j).disc.framing))
    (S : Set J)
    (hPair : ∀ i ∈ S, ∀ j ∉ S, Disjoint
      (range (C i).disc.core ∪ range (b i).map)
      (range (C j).disc.core ∪ range (b j).map))
    (hdp : ∀ j, ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D (C j).disc u = discCoreMap4D (C j).disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (htr : ∀ j, ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D (C j).disc u = discCoreMap4D (C j).disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D (C j).disc) (discCoreMap4D (C j).disc) u v)
    (hnt : ∀ j, ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D (C j).disc u = discCoreMap4D (C j).disc v →
      discCoreMap4D (C j).disc u = discCoreMap4D (C j).disc w → u = v ∨ u = w ∨ v = w) :
    ∃ E : ∀ j, SmoothCap4D (b j),
      (∀ i ∈ S, ∀ j ∉ S, Disjoint (range (E i).disc.framing) (range (E j).disc.framing)) ∧
      LocallyFinite (fun j => range (E j).disc.framing) ∧
      (∀ j, range (E j).disc.framing ⊆ range (C j).disc.framing) ∧
      (∀ j, discCoreMap4D (E j).disc = discCoreMap4D (C j).disc) ∧
      (∀ j, discSelfInterSignSum P.orient (E j).disc = discSelfInterSignSum P.orient (C j).disc) ∧
      (∀ j, ∃ rc : ℝ, rc < 1 ∧ ∀ p : StandardHandle, rc ≤ ‖(p.1 : Euc2)‖ →
        (E j).disc.framing p = (C j).disc.framing p) := by
  obtain ⟨E, hSep, hElf, hEsub, _, hCoreMap, _, hColl⟩ :=
    sepFamily_thinAcrossPartition b C hLF S hPair
  have hSign : ∀ j, discSelfInterSignSum P.orient (E j).disc = discSelfInterSignSum P.orient (C j).disc := by
    intro j
    exact (l4Disk_preserve_dp_invariants_of_eqCore P.orient (C j) (E j)
      (fun u _ => congrFun (hCoreMap j) u) (hdp j) (htr j) (hnt j)).2.2.2
  exact ⟨E, hSep, hElf, hEsub, hCoreMap, hSign, hColl⟩

/-- **Collar- and Angle-Lift-Preserving Push-Down Off Fixed Caps (`l4Cross_pushDown_off_fixedCaps_preserving_preCap`)**:
Wraps `l4Disk_pushDown_off_fixedCaps_preserving_invariants` with an automatically constructed open
collar-annulus protection neighborhood `O` (`closure O ⊆ Z₀`, disjoint from every fixed cap
`D i`), pushing a `SwarmL4SinglePreOutletCap` `C` off a finite family of fixed caps `D i` while:
- keeping `Z_extra` (e.g. own 3-level base, own outer collar, and frozen earlier shells!) fixed pointwise,
- staying inside the open room `N`,
- removing ALL intersections with `range (D i).disc.core`, and
- preserving EVERY `SwarmL4SinglePreOutletCap` invariant (`dp_open`, `transverse`, `no_triple`,
  `discSelfInterSignSum`, `frameOrientSign4D`, `core_match`, `A_det`, `θ₀`, own-base and
  own-collar clearance)! -/
theorem l4Cross_pushDown_off_fixedCaps_preserving_preCap
    {k : OG.κ} {T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k} {t : T.tower.Terminal}
    {K_D : Set M} {I : Type} [Finite I] {b_D : I → FramedDiskBoundary M K_D}
    (D : ∀ i, SmoothCap4D (b_D i)) (C : SwarmL4SinglePreOutletCap T t)
    (N Z_extra : Set M) (hNo : IsOpen N) (hZec : IsClosed Z_extra)
    (hNK : Disjoint N OG.obstacleWExt) (hCN : range C.D.disc.framing ⊆ N)
    (hDN : ∀ i, range (D i).disc.core ⊆ N)
    (hBdy_disj_D : ∀ i, Disjoint (range C.b_t.map) (range (D i).disc.core))
    (hDZfin : ∀ i, {u : Euc2 | u ∈ ClosedD2 ∧ (D i).zeroSheetPush u ∈ Z_extra}.Finite)
    (hCZ : ∀ i, Disjoint (range C.D.disc.core ∩ range (D i).disc.core) Z_extra)
    (hEndZ : ∀ i, (D i).zeroSheetPush basePointS1.1 ∉ Z_extra)
    (hEndOther : ∀ i j, i ≠ j → (D i).zeroSheetPush basePointS1.1 ∉ range (D j).disc.core)
    (hBd : ∀ i u, u ∈ BoundaryS1 → (D i).zeroSheetPush u ∉ range C.D.disc.core)
    (hSelfFin : ∀ i, {u : Euc2 | u ∈ ClosedD2 ∧ ∃ v ∈ ClosedD2, v ≠ u ∧
      (D i).zeroSheetPush u = (D i).zeroSheetPush v}.Finite)
    (hCrossFin : ∀ i, {u : Euc2 | u ∈ ClosedD2 ∧ (D i).zeroSheetPush u ∈ range C.D.disc.core}.Finite)
    (hOtherFin : ∀ i j, i ≠ j → {u : Euc2 | u ∈ ClosedD2 ∧ (D i).zeroSheetPush u ∈ range (D j).disc.core}.Finite)
    (hSingle : ∀ i u, u ∈ ClosedD2 → (D i).zeroSheetPush u ∈ range C.D.disc.core →
      ∀ v ∈ ClosedD2, (D i).zeroSheetPush u = (D i).zeroSheetPush v → v = u)
    (hNoTriple : ∀ i j, i ≠ j → Disjoint (range C.D.disc.core ∩ range (D i).disc.core) (range (D j).disc.core))
    -- Own 3-level base and outer collar half sit inside `Z_extra` so pushing preserves own-body clearance:
    (hOwnBase_Z : T.Φ '' (T.tower.support ∪ T.L) ⊆ Z_extra)
    (hOwnCol_Z : T.collar.collarMap '' outerCollarClosedHalf ⊆ Z_extra) :
    ∃ (C' : SwarmL4SinglePreOutletCap T t) (Φ : SmoothDiffeo4D M),
      C'.b_t = C.b_t ∧
      (∀ x ∉ N, Φ x = x) ∧ (∀ x ∈ Z_extra, Φ x = x) ∧
      range C'.D.disc.framing ⊆ N ∧
      (∀ i, Disjoint (range C'.D.disc.core) (range (D i).disc.core)) ∧
      (∀ S ⊆ Z_extra, range C'.D.disc.core ∩ S = range C.D.disc.core ∩ S) ∧
      discSelfInterSignSum P.orient C'.D.disc = discSelfInterSignSum P.orient C.D.disc := by
  classical
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  let F_D : Set M := ⋃ i : I, range (D i).disc.core
  have hFD_closed : IsClosed F_D :=
    isClosed_iUnion_of_finite fun i => (isCompact_range (D i).disc.core.continuous).isClosed
  -- Find a compact collar annulus `d₁ ≤ ‖u‖ ≤ R₁` around `S¹` disjoint from `F_D`!
  let S1_4D : Set Euc4 := euc2ProdToEuc4 '' (sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)})
  have hS1_cpt : IsCompact S1_4D :=
    ((isCompact_sphere (0 : Euc2) 1).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hS1_sub : S1_4D ⊆ C.D.disc.extMap ⁻¹' F_Dᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ hmem
    have hv0 : v = 0 := hv; subst v
    let p : attachingRegion :=
      ⟨(⟨u, sphere_subset_closedBall hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩), hu⟩
    have hpt : C.D.disc.extMap (euc2ProdToEuc4 (u, 0)) = C.b_t.map p :=
      (C.D.disc.extMap_eq p.1).trans (C.D.disc.agrees_boundary p)
    obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
    exact disjoint_left.mp (hBdy_disj_D i) ⟨p, hpt.symm⟩ hi
  obtain ⟨η, hη_pos, hη_sub⟩ := hS1_cpt.exists_thickening_subset_open
    (hFD_closed.isOpen_compl.preimage C.D.disc.contMDiff_extMap.continuous) hS1_sub
  let δ_col : ℝ := min (min ((1 - C.d) / 2) ((C.R_col - 1) / 2)) (η / 2)
  have hδ_pos : 0 < δ_col := lt_min (lt_min (by linarith [C.d_lt1]) (by linarith [C.R_col_gt1])) (by positivity)
  let d₁ : ℝ := 1 - δ_col
  let R₁ : ℝ := 1 + δ_col
  have hd_lt_d1 : C.d < d₁ := by
    have h1 : δ_col ≤ (1 - C.d) / 2 := (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [d₁]; linarith [C.d_lt1]
  have hd1_lt1 : d₁ < 1 := by dsimp only [d₁]; linarith
  have hR1_gt1 : 1 < R₁ := by dsimp only [R₁]; linarith
  have hR1_lt_R : R₁ < C.R_col := by
    have h1 : δ_col ≤ (C.R_col - 1) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [R₁]; linarith [C.R_col_gt1]
  let Ann_cl : Set Euc2 := {u : Euc2 | d₁ ≤ ‖u‖ ∧ ‖u‖ ≤ R₁}
  have hAnn_cpt : IsCompact Ann_cl :=
    (isCompact_closedBall (0 : Euc2) R₁).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun u hu => mem_closedBall_zero_iff.mpr hu.2)
  let K_col : Set M := C.D.disc.extMap '' (euc2ProdToEuc4 '' (Ann_cl ×ˢ {(0 : Euc2)}))
  have hKcol_cpt : IsCompact K_col :=
    ((hAnn_cpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous).image
      C.D.disc.contMDiff_extMap.continuous
  have hKcol_disj : Disjoint K_col F_D := by
    rw [disjoint_left]
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ hmem
    have hv0 : v = 0 := hv; subst v
    have hu_pos : 0 < ‖u‖ := (C.d_pos.trans hd_lt_d1).trans_le hu.1
    let u_unit : Euc2 := ‖u‖⁻¹ • u
    have hu_unit : ‖u_unit‖ = 1 := by
      dsimp only [u_unit]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
    have hthick : euc2ProdToEuc4 (u, 0) ∈ thickening η S1_4D := by
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u_unit, 0),
        ⟨(u_unit, 0), ⟨mem_sphere_zero_iff_norm.mpr hu_unit, rfl⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsub := norm_euc2ProdToEuc4_sub_le u 0 u_unit 0
      rw [sub_self, norm_zero, add_zero] at hsub
      have hdiff : u - u_unit = (‖u‖ - 1) • u_unit := by
        dsimp only [u_unit]
        rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
      have hnu : ‖u - u_unit‖ = |‖u‖ - 1| := by
        rw [hdiff, norm_smul, Real.norm_eq_abs, hu_unit, mul_one]
      have hδ_le : δ_col ≤ η / 2 := min_le_right _ _
      have habs : |‖u‖ - 1| ≤ δ_col := abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
      linarith
    exact hη_sub hthick hmem
  let K_prot : Set M := range C.b_t.map ∪ K_col
  have hKprot_cpt : IsCompact K_prot :=
    (isCompact_range C.b_t.isEmbedding.continuous).union hKcol_cpt
  have hKprot_sub : K_prot ⊆ F_Dᶜ := fun x hx hmem => by
    rcases hx with hb | hc
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
      exact disjoint_left.mp (hBdy_disj_D i) hb hi
    · exact disjoint_left.mp hKcol_disj hc hmem
  -- Separate `K_prot` from `F_D` by an open `O` with `closure O ⊆ F_Dᶜ`!
  obtain ⟨O, hOo, hKprot_O, hclO_sub⟩ :=
    exists_open_closure_subset_of_compact_A8 hKprot_cpt hFD_closed.isOpen_compl hKprot_sub
  let Z₀ : Set M := Z_extra ∪ closure O
  have hZ₀c : IsClosed Z₀ := hZec.union isClosed_closure
  have hclO_disj : ∀ i, Disjoint (range (D i).disc.core) (closure O) := fun i =>
    disjoint_left.mpr fun x hx hO => hclO_sub hO (mem_iUnion.mpr ⟨i, hx⟩)
  have hDZ₀fin : ∀ i, {u : Euc2 | u ∈ ClosedD2 ∧ (D i).zeroSheetPush u ∈ Z₀}.Finite := fun i =>
    (hDZfin i).subset fun u hu => by
      rcases hu.2 with hz | hO
      · exact ⟨hu.1, hz⟩
      · exfalso
        have hmem : (D i).zeroSheetPush u ∈ range (D i).disc.core :=
          ⟨⟨u, hu.1⟩, ((D i).zeroSheetPush_eq_core ⟨u, hu.1⟩).symm⟩
        exact disjoint_left.mp (hclO_disj i) hmem hO
  have hCZ₀ : ∀ i, Disjoint (range C.D.disc.core ∩ range (D i).disc.core) Z₀ := fun i =>
    Disjoint.union_right (hCZ i) ((hclO_disj i).mono_left inter_subset_right)
  have hEndZ₀ : ∀ i, (D i).zeroSheetPush basePointS1.1 ∉ Z₀ := fun i h => by
    rcases h with hz | hO
    · exact hEndZ i hz
    · have hmem : (D i).zeroSheetPush basePointS1.1 ∈ range (D i).disc.core :=
        ⟨boundaryS1ToD2 basePointS1, ((D i).zeroSheetPush_eq_core _).symm⟩
      exact disjoint_left.mp (hclO_disj i) hmem hO
  -- Run `SmoothCap4D.exists_pushDown_across_fixedCaps` + `C.D.mapDiffeoRel Φ` + `l4Disk_mapDiffeoRel_preserves_invariants_of_openId`:
  obtain ⟨C_raw, Φ, hΦout, hΦZ₀, _, hCrawFr, hCrawN, hCrawCore, hCrawDisj, hCrawProt⟩ :=
    SmoothCap4D.exists_pushDown_across_fixedCaps D C.D N Z₀ hNo hZ₀c hNK hCN
      ((subset_union_left.trans hKprot_O).trans (subset_closure.trans subset_union_right))
      hDN hDZ₀fin hCZ₀ hEndZ₀ hEndOther hBd hSelfFin hCrossFin hOtherFin hSingle hNoTriple
  have hΦFrN : Φ '' range C.D.disc.framing ⊆ N := hCrawFr ▸ hCrawN
  have hΦK : Disjoint (Φ '' range C.D.disc.framing) OG.obstacleWExt := hNK.mono_left hΦFrN
  have hΦO : ∀ x ∈ O, Φ x = x := fun x hx => hΦZ₀ x (Or.inr (subset_closure hx))
  have hΦ_Ze : ∀ x ∈ Z_extra, Φ x = x := fun x hx => hΦZ₀ x (Or.inl hx)
  have hΦfix : ∀ p : attachingRegion, Φ (C.b_t.map p) = C.b_t.map p := fun p =>
    hΦO _ (hKprot_O (Or.inl (mem_range_self p)))
  let D'' : SmoothCap4D C.b_t := C.D.mapDiffeoRel Φ hΦK hΦfix
  have hD''Imgs := C.D.mapDiffeoRel_image_eq Φ hΦK hΦfix
  have hD''Core : range D''.disc.core = range C_raw.disc.core := hD''Imgs.2.trans hCrawCore.symm
  have hD''Fr : range D''.disc.framing = Φ '' range C.D.disc.framing := hD''Imgs.1
  obtain ⟨hdp'', htr'', hnt'', hSign'', _⟩ :=
    l4Disk_mapDiffeoRel_preserves_invariants_of_openId P.orient C.D Φ hΦK hΦfix
      hOo (subset_union_left.trans hKprot_O) hΦO C.dp_open C.transverse C.no_triple
  have hD''Prot : ∀ S ⊆ Z_extra, range D''.disc.core ∩ S = range C.D.disc.core ∩ S := fun S hS =>
    hD''Core ▸ hCrawProt S (hS.trans subset_union_left)
  have hExt_eq_near : ∀ u : Euc2, d₁ < ‖u‖ → ‖u‖ < R₁ →
      D''.disc.extMap =ᶠ[𝓝 (euc2ProdToEuc4 (u, 0))] C.D.disc.extMap := by
    intro u h1 h2
    have hmemO : C.D.disc.extMap (euc2ProdToEuc4 (u, 0)) ∈ O :=
      hKprot_O (Or.inr ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨⟨h1.le, h2.le⟩, rfl⟩, rfl⟩, rfl⟩)
    filter_upwards [(hOo.preimage C.D.disc.contMDiff_extMap.continuous).mem_nhds hmemO] with z hz
    exact hΦO _ hz
  have hFderiv_eq : ∀ u : Euc2, d₁ < ‖u‖ → ‖u‖ < R₁ →
      fderiv ℝ (C.Φ_inv ∘ D''.disc.extMap) (euc2ProdToEuc4 (u, 0)) =
        fderiv ℝ (C.Φ_inv ∘ C.D.disc.extMap) (euc2ProdToEuc4 (u, 0)) := fun u h1 h2 =>
    ((hExt_eq_near u h1 h2).fun_comp C.Φ_inv).fderiv_eq
  have hOrient_eq : frameOrientSign4D P.orient D''.disc.extMap = frameOrientSign4D P.orient C.D.disc.extMap := by
    let u₀ : Euc2 := euc2BasisFun 0
    have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀, euc2BasisFun]
    have hu₀_in : u₀ ∈ ClosedD2 := mem_closedBall_zero_iff.mpr hu₀_norm.le
    have h1 : frameOrientSignAt4D P.orient D''.disc.extMap u₀ = frameOrientSign4D P.orient D''.disc.extMap :=
      frameOrientSignAt4D_const P.orient D''.disc.contMDiff_extMap
        (fun u hu => D''.bij_fderiv (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)) hu₀_in
    have h2 : frameOrientSignAt4D P.orient C.D.disc.extMap u₀ = frameOrientSign4D P.orient C.D.disc.extMap :=
      frameOrientSignAt4D_const P.orient C.D.disc.contMDiff_extMap
        (fun u hu => C.D.bij_fderiv (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)) hu₀_in
    rw [← h1, ← h2]
    have hev := hExt_eq_near u₀ (hu₀_norm.symm ▸ hd1_lt1) (hu₀_norm.symm ▸ hR1_gt1)
    have hpt : D''.disc.extMap (euc2ProdToEuc4 (u₀, 0)) = C.D.disc.extMap (euc2ProdToEuc4 (u₀, 0)) :=
      hev.eq_of_nhds
    dsimp only [frameOrientSignAt4D]
    rw [hpt, (hev.fun_comp (chartAt Euc4 (C.D.disc.extMap (euc2ProdToEuc4 (u₀, 0))))).fderiv_eq]
  have hAvoid_of_Z : ∀ (S : Set M), S ⊆ Z_extra →
      (∀ u : Euc2, ‖u‖ < 1 → discCoreMap4D C.D.disc u ∉ S) →
      ∀ u : Euc2, ‖u‖ < 1 → discCoreMap4D D''.disc u ∉ S := by
    intro S hSZ hCavoid u hu hmem
    have hu_in : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr hu.le
    have hmem_core : D''.disc.core ⟨u, hu_in⟩ ∈ range D''.disc.core ∩ S :=
      ⟨mem_range_self _, by rwa [← discCoreMap4D_eq_core D''.disc ⟨u, hu_in⟩]⟩
    rw [hD''Prot S hSZ] at hmem_core
    obtain ⟨⟨v, hv_eq⟩, _⟩ := hmem_core
    have hv_le : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
    rcases hv_le.eq_or_lt with hv1 | hvlt
    · let pv : attachingRegion := ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
      have hmb : D''.disc.core ⟨u, hu_in⟩ ∈ range C.b_t.map :=
        ⟨pv, (C.D.disc.agrees_boundary pv).symm.trans hv_eq⟩
      have hmi : D''.disc.core ⟨u, hu_in⟩ ∈ D''.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
        ⟨(⟨u, hu_in⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hu, rfl⟩
      exact disjoint_left.mp D''.open_disj_bdy hmi hmb
    · exact hCavoid v.1 hvlt (by rw [discCoreMap4D_eq_core C.D.disc v, hv_eq]; rwa [← discCoreMap4D_eq_core D''.disc ⟨u, hu_in⟩])
  refine ⟨{
    b_t := C.b_t
    D := D''
    dp_open := hdp''
    transverse := htr''
    no_triple := hnt''
    openCore_avoid_ownBase := hAvoid_of_Z _ hOwnBase_Z C.openCore_avoid_ownBase
    openCore_avoid_ownCollar := hAvoid_of_Z _ hOwnCol_Z C.openCore_avoid_ownCollar
    U_col := C.U_col
    V_col := C.V_col
    Φ_inv := C.Φ_inv
    Ucol_open := C.Ucol_open
    Vcol_open := C.Vcol_open
    d := d₁
    R_col := R₁
    ε_col := C.ε_col
    d_pos := C.d_pos.trans hd_lt_d1
    d_lt1 := hd1_lt1
    R_col_gt1 := hR1_gt1
    ε_col_pos := C.ε_col_pos
    ann_sub_U := fun q hq => C.ann_sub_U ⟨hd_lt_d1.trans hq.1, hq.2.1.trans hR1_lt_R, hq.2.2⟩
    Φcol_cd := C.Φcol_cd
    Φcol_bij := C.Φcol_bij
    Φcol_maps := C.Φcol_maps
    Φinv_cd := C.Φinv_cd
    Φ_left := C.Φ_left
    Φ_right := C.Φ_right
    core_match := fun u h1 h2 => by
      rw [(hExt_eq_near u h1 h2).eq_of_nhds]
      exact C.core_match u (hd_lt_d1.trans h1) (h2.trans hR1_lt_R)
    θ₀ := C.θ₀
    A_det := fun u h1 h2 => by
      rw [hFderiv_eq u h1 h2]
      exact C.A_det u (hd_lt_d1.trans h1) (h2.trans hR1_lt_R)
    θ₀_cd := C.θ₀_cd.mono fun u hu => ⟨hd_lt_d1.trans hu.1, hu.2.trans hR1_lt_R⟩
    θ₀_cos := fun u h1 h2 => by
      dsimp only
      rw [hOrient_eq, hSign'', hFderiv_eq u h1 h2]
      exact C.θ₀_cos u (hd_lt_d1.trans h1) (h2.trans hR1_lt_R)
    θ₀_sin := fun u h1 h2 => by
      dsimp only
      rw [hOrient_eq, hSign'', hFderiv_eq u h1 h2]
      exact C.θ₀_sin u (hd_lt_d1.trans h1) (h2.trans hR1_lt_R)
  }, Φ, rfl, hΦout, hΦ_Ze, hD''Fr ▸ hΦFrN, fun i => hD''Core ▸ hCrawDisj i, hD''Prot, hSign''⟩

/-- **Finite-Batch Core Separation Fixing Frozen Closed Earlier-Shell Output (`l4Cross_finiteBatch_pushDown_fixing_closed`)**:
Generalizes `exists_finite_coreSeparatedCaps` to keep an arbitrary closed frozen obstacle `Z_frozen`
(disjoint from all input cores in the batch, e.g., all earlier chromatic shells) fixed pointwise!
Produces pairwise core-disjoint `SmoothCap4D (b i)` inside `N`, completely disjoint from `Z_frozen`,
preserving `dp_open`, `transverse`, `no_triple`, `discSelfInterSignSum`, and the exact `attachingCircle`
collar germ of every cap in the batch! -/
theorem l4Cross_finiteBatch_pushDown_fixing_closed
    {I : Type} [Finite I] (b : I → FramedDiskBoundary M OG.obstacleWExt)
    (C : ∀ i, SmoothCap4D (b i))
    {N Z_frozen : Set M} (hNo : IsOpen N) (hZfc : IsClosed Z_frozen)
    (hNK : Disjoint N OG.obstacleWExt)
    (hCN : ∀ i, range (C i).disc.framing ⊆ N)
    (hCZ : ∀ i, Disjoint (range (C i).disc.core) Z_frozen)
    (hBoundary : ∀ i j, i ≠ j → Disjoint (range (C i).disc.core) (range (b j).map))
    (hSelfFin : ∀ i, {u : Euc2 | u ∈ ClosedD2 ∧ ∃ v ∈ ClosedD2, v ≠ u ∧
      (C i).zeroSheetPush u = (C i).zeroSheetPush v}.Finite)
    (hCrossFin : ∀ i j, i ≠ j → {u : Euc2 | u ∈ ClosedD2 ∧
      (C i).zeroSheetPush u ∈ range (C j).disc.core}.Finite)
    (hSingle : ∀ i j, i ≠ j → ∀ u ∈ ClosedD2,
      (C i).zeroSheetPush u ∈ range (C j).disc.core →
      ∀ v ∈ ClosedD2, (C i).zeroSheetPush u = (C i).zeroSheetPush v → v = u)
    (hNoTriple : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      Disjoint (range (C i).disc.core ∩ range (C j).disc.core) (range (C l).disc.core))
    (h_dp_open : ∀ i, ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D (C i).disc u = discCoreMap4D (C i).disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_tr : ∀ i, ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D (C i).disc u = discCoreMap4D (C i).disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D (C i).disc) (discCoreMap4D (C i).disc) u v)
    (h_no_triple : ∀ i, ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D (C i).disc u = discCoreMap4D (C i).disc v →
      discCoreMap4D (C i).disc u = discCoreMap4D (C i).disc w → u = v ∨ u = w ∨ v = w) :
    ∃ (E : ∀ i, SmoothCap4D (b i)) (Φ : I → SmoothDiffeo4D M),
      Pairwise (fun i j => Disjoint (range (E i).disc.core) (range (E j).disc.core)) ∧
      (∀ i, range (E i).disc.framing ⊆ N) ∧
      (∀ i, Disjoint (range (E i).disc.core) Z_frozen) ∧
      (∀ i x, x ∉ N → Φ i x = x) ∧
      (∀ i x, x ∈ Z_frozen → Φ i x = x) ∧
      (∀ i, discSelfInterSignSum P.orient (E i).disc = discSelfInterSignSum P.orient (C i).disc) ∧
      (∀ i, ((E i).disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        ((C i).disc.extMap ∘ complexTwoToEuc4CLE_A8)) := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  have hBaseCore (i : I) (u : Euc2) (hu : u ∈ ClosedD2) :
      (C i).zeroSheetPush u ∈ range (C i).disc.core :=
    ⟨⟨u, hu⟩, ((C i).zeroSheetPush_eq_core ⟨u, hu⟩).symm⟩
  have hBaseBoundary (i : I) {u : Euc2} (hu : u ∈ BoundaryS1) :
      (C i).zeroSheetPush u ∈ range (b i).map := by
    let p : attachingRegion := ⟨(⟨u, sphere_subset_closedBall hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩), hu⟩
    refine ⟨p, ?_⟩
    rw [← (C i).disc.agrees_boundary p, ← (C i).disc.extMap_eq p.1]; rfl
  have hind (s : Finset I) : ∃ (E : ∀ i, SmoothCap4D (b i)) (Φ : I → SmoothDiffeo4D M),
      (∀ i, i ∉ s → E i = C i) ∧
      (∀ i, i ∈ s → ∀ j, i ≠ j → Disjoint (range (E i).disc.core) (range (E j).disc.core)) ∧
      (∀ i, range (E i).disc.framing ⊆ N) ∧
      (∀ i, Disjoint (range (E i).disc.core) Z_frozen) ∧
      (∀ i x, x ∉ N → Φ i x = x) ∧
      (∀ i x, x ∈ Z_frozen → Φ i x = x) ∧
      (∀ i, discSelfInterSignSum P.orient (E i).disc = discSelfInterSignSum P.orient (C i).disc) ∧
      (∀ i, ((E i).disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        ((C i).disc.extMap ∘ complexTwoToEuc4CLE_A8)) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨C, fun _ => SmoothDiffeo4D.refl M, fun _ _ => rfl, by simp, hCN, hCZ,
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => Filter.EventuallyEq.rfl⟩
    | @insert i s hi ih =>
      obtain ⟨E, Φ, hRem, hDone, hEN, hEZ, hΦout, hΦZ, hESign, hEGerm⟩ := ih
      let J := {j : I // j ∉ insert i s}
      let D : ∀ j : J, SmoothCap4D (b j.1) := fun j => C j.1
      have hJn (j : J) : j.1 ≠ i := fun h => j.2 (Finset.mem_insert.mpr (Or.inl h))
      have hJs (j : J) : j.1 ∉ s := fun h => j.2 (Finset.mem_insert.mpr (Or.inr h))
      let F_J : Set M := ⋃ j : J, range (D j).disc.core
      have hFJ_cl : IsClosed F_J :=
        isClosed_iUnion_of_finite fun j => (isCompact_range (D j).disc.core.continuous).isClosed
      have hBdy_sub : range (b i).map ⊆ F_Jᶜ := fun x hx hmem => by
        obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
        exact disjoint_left.mp (hBoundary j.1 i (hJn j)) hj hx
      obtain ⟨O, hOo, hBdy_O, hclO_sub⟩ := exists_open_closure_subset_of_compact_A8
        (isCompact_range (b i).isEmbedding.continuous) hFJ_cl.isOpen_compl hBdy_sub
      let Z := (Z_frozen ∪ closure O) ∪ ⋃ j : {j : I // j ∈ s}, range (E j.1).disc.core
      have hZc : IsClosed Z := (hZfc.union isClosed_closure).union
        (isClosed_iUnion_of_finite fun j => (isCompact_range (E j.1).disc.core.continuous).isClosed)
      have hDdisj (j : J) : Disjoint (range (D j).disc.core) Z := by
        refine Disjoint.union_right (Disjoint.union_right (hCZ j.1) ?_) ?_
        · exact disjoint_left.mpr fun x hx hO => hclO_sub hO (mem_iUnion.mpr ⟨j, hx⟩)
        · refine disjoint_iUnion_right.mpr fun l => ?_
          change Disjoint (range (C j.1).disc.core) (range (E l.1).disc.core)
          rw [← hRem j.1 (hJs j)]
          exact (hDone l.1 l.2 j.1 (fun h => hJs j (h ▸ l.2))).symm
      have hDZfin (j : J) : {u : Euc2 | u ∈ ClosedD2 ∧ (D j).zeroSheetPush u ∈ Z}.Finite :=
        finite_empty.subset fun u ⟨hu, hz⟩ =>
          False.elim (disjoint_left.mp (hDdisj j) (hBaseCore j.1 u hu) hz)
      have hEnd (j l : J) (hjl : j ≠ l) :
          (D j).zeroSheetPush basePointS1.1 ∉ range (D l).disc.core := fun h =>
        disjoint_left.mp (hBoundary l.1 j.1 (fun he => hjl (Subtype.ext he.symm)))
          h (hBaseBoundary j.1 basePointS1.2)
      obtain ⟨A', Ψ, hΨout, hΨZ, hA'N, hSep, hProt, _, _, _, hA'Sign, hA'Germ⟩ :=
        l4Disk_pushDown_off_fixedCaps_preserving_invariants P.orient D (C i) N Z O hNo hZc hOo
          (subset_closure.trans (subset_union_right.trans subset_union_left)) hBdy_O
          hNK (hCN i) (fun j => (C j.1).disc.range_core_subset.trans (hCN j.1)) hDZfin
          (fun j => (hDdisj j).mono_left inter_subset_right)
          (fun j h => disjoint_left.mp (hDdisj j) (hBaseCore j.1 _ (sphere_subset_closedBall basePointS1.2)) h)
          hEnd
          (fun j u hu h => disjoint_left.mp (hBoundary i j.1 (hJn j).symm) h (hBaseBoundary j.1 hu))
          (fun j => hSelfFin j.1) (fun j => hCrossFin j.1 i (hJn j))
          (fun j l h => hCrossFin j.1 l.1 (fun he => h (Subtype.ext he)))
          (fun j => hSingle j.1 i (hJn j))
          (fun j l h => hNoTriple i j.1 l.1 (hJn j).symm (hJn l).symm (fun he => h (Subtype.ext he)))
          (h_dp_open i) (h_tr i) (h_no_triple i)
      let E' := Function.update E i A'
      let Φ' := Function.update Φ i Ψ
      have hA'Z : Disjoint (range A'.disc.core) Z_frozen := by
        rw [Set.disjoint_iff_inter_eq_empty, hProt Z_frozen (subset_union_left.trans subset_union_left)]
        exact Set.disjoint_iff_inter_eq_empty.mp (hCZ i)
      have hAdisj (j : I) (hj : j ≠ i) : Disjoint (range A'.disc.core) (range (E j).disc.core) := by
        by_cases hs : j ∈ s
        · have hsub : range (E j).disc.core ⊆ Z :=
            (subset_iUnion (fun l : {l : I // l ∈ s} => range (E l.1).disc.core) ⟨j, hs⟩).trans subset_union_right
          rw [Set.disjoint_iff_inter_eq_empty, hProt _ hsub, ← hRem i hi]
          exact Set.disjoint_iff_inter_eq_empty.mp (hDone j hs i hj).symm
        · rw [hRem j hs]
          exact hSep ⟨j, fun hm => (Finset.mem_insert.mp hm).elim hj hs⟩
      refine ⟨E', Φ', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [E', Φ']
      · intro j hj
        have hn : j ≠ i := fun h => hj (Finset.mem_insert.mpr (Or.inl h))
        rw [Function.update_of_ne hn]
        exact hRem j (fun h => hj (Finset.mem_insert.mpr (Or.inr h)))
      · intro j hj l hjl
        rcases Finset.mem_insert.mp hj with h | h
        · subst j; rw [Function.update_self, Function.update_of_ne hjl.symm]; exact hAdisj l hjl.symm
        · have hn : j ≠ i := fun he => hi (he ▸ h)
          rw [Function.update_of_ne hn]
          by_cases hl : l = i
          · subst l; rw [Function.update_self]; exact (hAdisj j hn).symm
          · rw [Function.update_of_ne hl]; exact hDone j h l hjl
      · intro j
        by_cases h : j = i
        · subst j; rw [Function.update_self]; exact hA'N
        · rw [Function.update_of_ne h]; exact hEN j
      · intro j
        by_cases h : j = i
        · subst j; rw [Function.update_self]; exact hA'Z
        · rw [Function.update_of_ne h]; exact hEZ j
      · intro j x hx
        by_cases h : j = i
        · subst j; rw [Function.update_self]; exact hΨout x hx
        · rw [Function.update_of_ne h]; exact hΦout j x hx
      · intro j x hx
        by_cases h : j = i
        · subst j; rw [Function.update_self]; exact hΨZ x (Or.inl (Or.inl hx))
        · rw [Function.update_of_ne h]; exact hΦZ j x hx
      · intro j
        by_cases h : j = i
        · subst j; rw [Function.update_self]; exact hA'Sign
        · rw [Function.update_of_ne h]; exact hESign j
      · intro j
        by_cases h : j = i
        · subst j; rw [Function.update_self]; exact hA'Germ
        · rw [Function.update_of_ne h]; exact hEGerm j
  obtain ⟨E, Φ, _, hDone, hEN, hEZ, hout, hZ, hSign, hGerm⟩ := hind Finset.univ
  exact ⟨E, Φ, fun i j hij => hDone i (Finset.mem_univ _) j hij, hEN, hEZ, hout, hZ, hSign, hGerm⟩

end ThinningAndPushDown

#print axioms l4Cross_exists_pairwiseDisjoint_rerootedThreeLevel
#print axioms l4Cross_controlRadius_shell_bounds
#print axioms l4Cross_small_set_subset_sepShellBand_of_le_div20
#print axioms l4Cross_sameColor_diffShell_band_disjoint
#print axioms l4Cross_shell_fiber_finite
#print axioms l4Cross_baseCarrier_subset_shellBand
#print axioms l4Cross_locallyFinite_of_shellBand
#print axioms l4Cross_isClosed_subset_union
#print axioms l4Cross_chromatic_openRooms
#print axioms l4Cross_properThin_preOutletCap
#print axioms l4Cross_thinAcrossColorPartition
#print axioms l4Cross_pushDown_off_fixedCaps_preserving_preCap
#print axioms l4Cross_finiteBatch_pushDown_fixing_closed

end Poincare4DModern.Core
