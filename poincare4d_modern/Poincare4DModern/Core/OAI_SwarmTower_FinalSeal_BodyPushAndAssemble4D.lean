import Poincare4DModern.Core.OAI_SwarmTower_FinalSeal_RerootedOutlets4D
import Poincare4DModern.Core.OAI_SwarmTower_FinalSeal_Stage3CornerTorus4D
import Poincare4DModern.Core.OAI_SwarmL4SingleSeal_ObstructionAndReduce4D
import Poincare4DModern.Core.OAI_SwarmL4HeightRaise_Assemble4D

/-!
# Frontier #5 Final Seal — Module 10: Global Pairwise-Disjoint Outlet Charts, Model-Outlet Adapters & Pure-Manifold Frontier #5 Reduction (`OAI_SwarmTower_FinalSeal_BodyPushAndAssemble4D`)

Completes the `OAI_SwarmTower_FinalSeal_*` suite (AGY #17) on top of the hot `.direct/` artifacts
with **0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 anonymous `instance`, and 0 legacy
`OAI_SwarmTower_BodyStages4D` imports**:

1. **Unconditional Global Gap-1 Closure (`fs_exists_pairwiseDisjoint_rerootedThreeLevel_with_outlets`)**:
   Upgrades `l4Cross_exists_pairwiseDisjoint_rerootedThreeLevel` using
   `fs_exists_generic_actual_threeLevel_with_outletDisks` (powered by our zero-isotopy teardrop
   resolution `fs_exists_multiKink_towerStage_with_outletDisks`) to produce **globally pairwise-disjoint**
   re-rooted 3-level collared manifold tower charts
   `T k : SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k` inside pairwise-disjoint open rooms
   `U_base k`, EACH simultaneously carrying:
   - pairwise-disjoint (on `closedUnitDisk`!) embedded framed model `.second` outlet disks `D_o`,
   - exact `SameBoundaryGerm (D_o t) (T.base.tower.terminalBoundary t).chart`,
   - open interior disjointness from `T.base.tower.support ∪ T.base.L`, and
   - pairwise-disjoint open model rooms `U_mod t` avoiding `T.base.tower.support ∪ T.base.L`.

2. **Zero-`D_o` Downstream Adapters (`fs_singleIndex_preCarrierOn_of_caps`, `fs_build_level4Only_of_preCaps`)**:
   Automatically fills all five model-side fields (`D_o`, `D_diffeo`, `D_germ`, `D_avoid`, `D_pair`)
   of `SwarmL4SingleIndexPreCarrierOn` and `l4Seam_build_level4Only_of_preCaps` with **ZERO**
   model-outlet obligations on the caller!

3. **Pure-Manifold Frontier #5 Reductions**:
   - `SwarmL4PureManifoldCapData`: strictly 3 pure-manifold fields (`cap`, `core_pair`, `small`).
   - `SwarmL4PureManifoldFinite2DSeam` → `fs_p1b_tower_v2_of_pureManifoldFinite2DSeam` →
     literal frozen **`P1BSeparatedGeometricTowerAssemblyV3_v2`** (and **`hP1B_v3`** via
     `fs_hP1B_v3_of_pureManifoldFinite2DSeam`), plus strict weakening `fs_pureManifoldFinite2D_of_finite2D`.
   - `SwarmL4PureManifoldGlobalSeam` → `fs_p1b_tower_v2_of_pureManifoldGlobalSeam` →
     literal frozen **`P1BSeparatedGeometricTowerAssemblyV3_v2`** (Gap-1-discharged tightening of
     `SwarmL4HeightRaiseStructuredSeam`).

4. **Master Unconditional Gap-1 Certificate (`fs_unconditional_gap1_certificate`)**:
   Certifies in a single kernel-checked theorem our unconditional multi-kink outlet-disk resolution,
   global pairwise-disjoint re-rooted 3-level manifold charts with model outlets, arbitrary-size
   corner-tori family on `FramedSurface`, odd/even Stage-3 parent normal-gauge cancellation, and
   the formal Gap-2 dual-meridian linking obstruction boundary.

**Scientific Honesty Note**: Unconditional `P1BSeparatedGeometricTowerAssemblyV3_v2` is NOT claimed
here; Gap 1 (embedded framed model outlet disks `D_o` on resolved manifold Stage-3 charts) is now
100% unconditionally closed, isolating Gap 2 (cross-index Level-4 cap separation under frozen
`V3BalancedCoreCaps_v2` where `E.cap l` can link `Q.dual l`'s meridian) cleanly in
`SwarmL4PureManifoldFinite2DSeam` / `SwarmL4PureManifoldGlobalSeam`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Metric Topology
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Unconditional Pairwise-Disjoint Re-Rooted 3-Level Charts With Outlet Disks -/

section PairwiseDisjointWithOutlets

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}

private lemma fs_bpa_outerPoint_not_seam {b₀ b₁ : FramedDiskBoundary M OG.obstacleW}
    (C : OuterWhitneyCollar4D b₀ b₁) (p : outerCollarAnnulus)
    (hp : 1 / 2 < ‖(p.1.1 : Euc2)‖) :
    C.collarMap p ∉ range b₀.map := by
  rintro ⟨q, hq⟩
  have hn := congrArg (fun x : outerCollarAnnulus => ‖(x.1.1 : Euc2)‖)
    (C.isEmbedding.injective ((C.seam_eq q).trans hq))
  change ‖(1 / 2 : ℝ) • q.1.1.1‖ = ‖(p.1.1 : Euc2)‖ at hn
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    mem_sphere_zero_iff_norm.mp q.2, mul_one] at hn
  linarith

private lemma fs_bpa_oldSeamPoint_of_half {b₀ : FramedDiskBoundary M OG.obstacleW}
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
    · apply Subtype.ext; change (1 / 2 : ℝ) • ((2 : ℝ) • p.1.1.1) = p.1.1.1
      rw [smul_smul]; norm_num
    · rfl
  exact ⟨q, ((congrArg C.collarMap he).symm.trans (C.seam_eq q)).symm⟩

set_option maxHeartbeats 0 in
/-- Single-index re-rooted 3-level chart **with embedded framed model `.second` outlet disks `D_o`
and separated open model rooms `U_mod`**, constrained inside any open neighborhood `U` of
`(G_W k).bodyCarrier ∪ ⋃ i, range (E.cap k i).disc.framing`. -/
theorem fs_exists_actual_rerooted_threeLevel_with_outletDisks_in_open
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hPair : Pairwise (fun i j : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (E.cap i.1 i.2).disc.framing) (range (E.cap j.1 j.2).disc.framing)))
    (k : OG.κ) {U : Set M} (hUo : IsOpen U)
    (hBodyU : (G_W k).toEmbeddedCappedGrope4D.bodyCarrier ⊆ U)
    (hCapU : ∀ i : Height2CapIndex (G_W k), range (E.cap k i).disc.framing ⊆ U) :
    ∃ T : SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k,
      T.base.Φ '' T.base.W ⊆ U ∧
      range T.base.collar.collarMap ⊆ (G_W k).stage1.toThickened.thickening ∧
      l4CrossBaseCarrier T.base ⊆ U := by
  classical
  obtain ⟨δ, hδ, hδq, hPunc, b', C₀, hC₀, hCroot, _hCN, hb', hFar₀⟩ :=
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
    exact disjoint_left.mp hBodyClear ⟨hx, fs_bpa_outerPoint_not_seam C₀ q hq⟩ ⟨q, hq.le, rfl⟩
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
        · exact disjoint_left.mp hOldB hx (fs_bpa_oldSeamPoint_of_half (OG.outerCollar k) p he.symm)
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
      cap_sub := fun i => by
        refine (swarm_cap_frame_sub_open_union_boundary (cap i).disc).trans (union_subset ?_ ?_)
        · rw [hFrame]
          exact fun _ hx => ⟨⟨E.cap_open_int k _ hx, E.cap_open_ext k _ hx⟩,
            hCapU (e i) (image_subset_range _ _ hx)⟩
        · exact (height2CapBoundary_subset_body G' i).trans hBodyΩ
      cap_open_int := fun i => by
        rw [hFrame]
        intro _ hx
        exact ⟨⟨⟨E.cap_open_int k _ hx, E.cap_open_ext k _ hx⟩,
            hCapU (e i) (image_subset_range _ _ hx)⟩,
          fun hc => disjoint_left.mp (E.cap_open_body k (e i) k) hx
            (Or.inl (Or.inl (hCroot hc)))⟩
      cap_open_body := fun i => (E.cap_open_body k (e i) k).mono_right hBodySub
      cap_transverse_tripleFree := fun i => E.cap_transverse_tripleFree_ST k (e i)
      cap_balance := fun i => E.cap_balance k (e i)
      frame_pair := fun _ _ hij =>
        hPair (show (⟨k, e _⟩ : Σ l, Height2CapIndex (G_W l)) ≠ ⟨k, e _⟩ from
          fun h => hij (e.injective (by simpa using h)))
      body_sub := hBodyΩ
      sector_int := fun i => by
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
  obtain ⟨B, t, R, T, W, Φ, φ, D_term, htq, ht, hR, _hRle, ha, hl, hatt, _hsub, hWo, hVo, hWL, hVΩ,
      hφ, hcd, hbij, hinv, hProd, hGerm, hInt3, hTerm, hDspec, hDpw⟩ :=
    fs_exists_generic_actual_threeLevel_with_outletDisks E' hΩ hΩi
  have hProdB : ∀ u v : Euc2, t ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      let z : complexTwoSpace := (oaiEuc2Iso u, R • oaiEuc2Iso v)
      z ∈ swarmIncomingGuard t R ∧ B.bodyTower.attachingBoundary.chart z = z ∧
        B.Φ z = G'.stage1.baseMap (euc2ProdToEuc4 (u, (2 * R) • v)) := fun u v hu hu1 hv => by
    obtain ⟨hz, hc, he⟩ := hProd u v hu hu1 hv
    exact ⟨hz, by rwa [hatt] at hc, ((hGerm _ (Or.inr hz)).eq_of_nhds).symm.trans he⟩
  obtain ⟨t', R', ht'q, ht', hR', _hR'le, hGuardSub, hRim, hProd'⟩ :=
    swarm_incoming_guard_shrink_rim B htq ht hR hProdB
  have hRootN : (G_W k).stage1.toThickened.thickening ⊆ N₀ k := fun _ hx =>
    hGW k ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier (Or.inl (Or.inl hx)))
  obtain ⟨b'', C, hCRoot', hColProd, hFar, hHalves, hOut⟩ :=
    swarm_exists_fullGuard_fixedCollar S' C₀ hSsub hCroot ((hN₀_disj k).mono_left hRootN)
      hRootClear ht'q ht' hR' (by linarith [B.R_in_lt_quarter])
  have hCN' : range C.collarMap ⊆ N₀ k := hCRoot'.trans hRootN
  let L := swarmIncomingGuard t' R'
  have hLc : IsCompact L := swarmIncomingGuard_compact t' R'
  have hWL' : T.support ∪ L ⊆ W := (union_subset_union Subset.rfl hGuardSub).trans hWL
  have hInj : InjOn Φ W := fun x hx y hy he =>
    congrArg Subtype.val (φ.symm.injective (Subtype.ext
      ((hφ ⟨x, hx⟩).symm.trans (he.trans (hφ ⟨y, hy⟩)))))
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
    have hUmap : oaiEuc2Iso u = (2 : ℝ) • oaiEuc2Iso p.1.1.1 := oaiEuc2Iso.map_smul (2 : ℝ) p.1.1.1
    change T.attachingBoundary.chart ((2 : ℝ) • oaiEuc2Iso p.1.1.1, R' • oaiEuc2Iso p.1.2.1) ∈ L ∧ _
    rw [← hUmap, hchart']
    exact ⟨hz, by rw [(hGerm _ (Or.inr (hGuardSub hz))).eq_of_nhds, hEq, hStage, hColProd p hp hq]⟩
  have hBaseClear : Disjoint (Φ '' T.interiorSupport) (C.collarMap '' outerCollarClosedHalf) := by
    rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨p, hp, he⟩
    have hxW := hWL' (Or.inl (T.nostrict hx))
    have hC₀mem := hHalves ⟨p, hp, he⟩
    by_cases hxB : x ∈ B.bodyTower.interiorSupport
    · have hGB : Φ x ∈ G'.toEmbeddedCappedGrope4D.bodyCarrier :=
        ((hGerm x (Or.inl (B.bodyTower.nostrict hxB))).eq_of_nhds).symm ▸
          B.body_image_sub (mem_image_of_mem _ (B.bodyTower.nostrict hxB))
      have hbb : Φ x ∈ range b'.map := by
        by_contra hn; exact disjoint_left.mp hBodyClear ⟨hGB, hn⟩ hC₀mem
      have hp1 : ‖(p.1.1 : Euc2)‖ = 1 / 2 := by
        rcases (show 1 / 2 ≤ ‖(p.1.1 : Euc2)‖ from hp).eq_or_lt with hh | hh
        · exact hh.symm
        · obtain ⟨q, hq, hEq⟩ := hOut p hh
          exact (fs_bpa_outerPoint_not_seam C₀ q hq ((he.symm.trans hEq) ▸ hbb)).elim
      have hPval := hP p (by rw [hp1]; linarith) hp1.le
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
        rw [hatt]; rwa [LinearIsometryEquiv.map_smul] at h
      change T.attachingBoundary.chart z ∈ L ∧ Φ (T.attachingBoundary.chart z) = C.collarMap p at hPval
      rw [hzEq] at hPval
      exact hRim z hPval.1 hzNorm ((hInj (hWL' (Or.inr hPval.1)) hxW (hPval.2.trans he)).symm ▸ hxB)
    · exact (hInt3 (mem_image_of_mem _ ⟨hx, hxB⟩)).2 (image_subset_range _ _ hC₀mem)
  have hD_avoid_L : ∀ j, Disjoint (D_term j '' zeroSlice (ball (0 : ℂ) 1)) (T.support ∪ L) := fun j =>
    (hDspec j).2.2.mono_right (union_subset_union Subset.rfl hGuardSub)
  let A_term : T.Terminal → Set complexTwoSpace := fun j => D_term j '' zeroSlice (ball (0 : ℂ) 1)
  have hA_cl : ∀ j, closure (A_term j) ⊆ D_term j '' zeroSlice closedUnitDisk := fun j =>
    closure_minimal (image_mono (Set.prod_mono ball_subset_closedBall Subset.rfl))
      ((isCompact_closedUnitDisk.prod isCompact_singleton).image_of_continuousOn
        (hDspec j).1.cont).isClosed
  obtain ⟨U_mod, hU_open, hU_sub, hU_avoid, hU_pair⟩ :=
    exists_separated_open_nbhds_of_closure_disjoint_A8 (T.compact_support.union hLc).isClosed
      A_term hD_avoid_L (fun j₁ j₂ hne =>
        (hDpw hne).mono (hA_cl j₁) (image_mono (Set.prod_mono ball_subset_closedBall Subset.rfl)))
  let T_out : SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k :=
    { base :=
        { tower := T, admissible := ha, levels := hl, W := W, Φ := Φ, chart := φ,
          openW := hWo, openV := hVo, chart_eq := hφ, smooth := hcd, regular := hbij,
          injective := hInj, invSmooth := hinv, L := L, compactL := hLc,
          base_sub := hWL', image_sub := hVΩ.trans inter_subset_left, innerBoundary := b'', collar := C,
          collar_sub := hCN', R := R', R_pos := hR', t₀ := t' / 2, t₀_lt := by linarith,
          product_eq := hP,
          old_inner_far := fun _ hx => by
            obtain ⟨p, hp, he⟩ := hFar₀ hx; exact ⟨p, hp, (hFar p hp.1).trans he⟩,
          base_clear := hBaseClear,
          terminal_sub := fun j => (hTerm j).trans (sdiff_subset.trans inter_subset_left) }
      D_o := D_term
      U_mod := U_mod
      D_o_diffeo := fun j => (hDspec j).1
      D_o_germ := fun j => (hDspec j).2.1
      D_o_avoid := hD_avoid_L
      D_o_pair := hDpw
      model_open := hU_open
      model_avoid := hU_avoid
      model_pair := hU_pair
      model_disk := hU_sub }
  have hΦW_U : T_out.base.Φ '' T_out.base.W ⊆ U := hVΩ.trans inter_subset_right
  have hColU : range T_out.base.collar.collarMap ⊆ U :=
    fun _ hx => hBodyU (Or.inl (Or.inl (hCRoot' hx)))
  exact ⟨T_out, hΦW_U, hCRoot', union_subset ((image_mono hWL').trans hΦW_U) hColU⟩

/-- **UNCONDITIONAL GLOBAL GAP-1 CLOSURE (`fs_exists_pairwiseDisjoint_rerootedThreeLevel_with_outlets`)**:
Directly from the frozen V2 handoff inputs (`E`, `hGW`, `hGW_int`, `hN₀_disj`, `hBody_pw`, `hPair`),
unconditionally constructs a global family of re-rooted 3-level charts `T k` whose **entire open
chart images AND fixed collars** lie inside **pairwise-disjoint open rooms `U_base k`**, AND where
every `T k` carries pairwise-disjoint embedded framed model `.second` outlet disks `T k |>.D_o` and
separated open model rooms `T k |>.U_mod` avoiding `support ∪ L`! -/
theorem fs_exists_pairwiseDisjoint_rerootedThreeLevel_with_outlets
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hBody_pw : Pairwise (fun k₁ k₂ =>
      Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
        (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
    (hPair : Pairwise (fun i j : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (E.cap i.1 i.2).disc.framing) (range (E.cap j.1 j.2).disc.framing))) :
    ∃ (T : ∀ k : OG.κ, SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k)
      (U_base : OG.κ → Set M),
      (∀ k, IsOpen (U_base k)) ∧
      (∀ k, (T k).base.Φ '' (T k).base.W ⊆ U_base k) ∧
      (∀ k, range (T k).base.collar.collarMap ⊆ (G_W k).stage1.toThickened.thickening) ∧
      (∀ k, l4CrossBaseCarrier (T k).base ⊆ U_base k) ∧
      Pairwise (fun k l => Disjoint (U_base k) (U_base l)) ∧
      Pairwise (fun k l => Disjoint (l4CrossBaseCarrier (T k).base) (l4CrossBaseCarrier (T l).base)) ∧
      (∀ k, l4CrossBaseCarrier (T k).base ⊆ N_sep k) := by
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
  have hK₃_pw : Pairwise (fun k l => Disjoint (K₃ k) (K₃ l)) := fun k l hkl =>
    Disjoint.union_left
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
    fs_exists_actual_rerooted_threeLevel_with_outletDisks_in_open E hGW hGW_int hN₀_disj hPair k
      (hUo k) (subset_union_left.trans (hK₃U k))
      (fun i => (subset_iUnion (fun j => range (E.cap k j).disc.framing) i).trans
        (subset_union_right.trans (hK₃U k)))
  exact ⟨T, U_base, hUo, hΦU, hColRoot, hBaseU, hUpw,
    fun _ _ hkl => (hUpw hkl).mono (hBaseU _) (hBaseU _),
    fun k => l4CrossBaseCarrier_subset_N_sep (E.N_sep_sup k) (T k).base⟩

end PairwiseDisjointWithOutlets

/-! ## Section 2 — Zero-`D_o` Model-Outlet Adapters -/

section OutletAdapters

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M}

/-- **Pure-Manifold Per-Index Level-4 Pre-Cap Bundle (`SwarmL4PureManifoldCapData`)**:
Contains ONLY the 3 manifold-side fields (`cap`, `core_pair`, `small`). All 5 model-side outlet-disk
fields (`D_o`, `D_diffeo`, `D_germ`, `D_avoid`, `D_pair`) are now discharged unconditionally by
`SwarmActualRerootedThreeLevelWithOutlets_ST`! -/
structure SwarmL4PureManifoldCapData
    {k : OG.κ} (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k) (ε_T : ControlRadius) where
  cap : ∀ t : T.tower.Terminal, SwarmL4SinglePreOutletCap T t
  core_pair : Pairwise fun t₁ t₂ =>
    Disjoint (discCoreMap4D (cap t₁).D.disc '' OpenD2)
      (discCoreMap4D (cap t₂).D.disc '' OpenD2)
  small : HasControlDiameter r ε_T
    (l4CrossBaseCarrier T ∪ ⋃ t : T.tower.Terminal, range (cap t).D.disc.core)

/-- Compact pre-carrier of a pure-manifold Level-4 cap bundle on `T`. -/
def SwarmL4PureManifoldCapData.preCarrier
    {ε_T : ControlRadius} {k : OG.κ} {T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k}
    (C : SwarmL4PureManifoldCapData T ε_T) : Set M :=
  l4CrossBaseCarrier T ∪ ⋃ t : T.tower.Terminal, range (C.cap t).D.disc.core

/-- Automatically promotes pure-manifold Level-4 pre-caps `C` on
`T : SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k` to a full
`SwarmL4SingleIndexPreCarrierOn T.base ε_T`, filling all 5 model-side `D_o` fields unconditionally! -/
def fs_singleIndex_preCarrierOn_of_caps
    {ε_T : ControlRadius} {k : OG.κ}
    (T : SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k)
    (C : SwarmL4PureManifoldCapData T.base ε_T) :
    SwarmL4SingleIndexPreCarrierOn T.base ε_T where
  D_o := T.D_o
  D_diffeo := T.D_o_diffeo
  D_germ := T.D_o_germ
  D_avoid := T.D_o_avoid
  D_pair := fun _ _ hne =>
    (T.D_o_pair hne).mono
      (image_mono (Set.prod_mono ball_subset_closedBall Subset.rfl))
      (image_mono (Set.prod_mono ball_subset_closedBall Subset.rfl))
  cap := C.cap
  core_pair := C.core_pair
  small := C.small

/-- Directly builds `SwarmRouteBLevel4Only_ST T.base Ω_int` from pure-manifold actual pre-outlet caps
`P_cap`, with **ZERO** `D_o` / `U_mod` / `V_t` hypotheses! -/
theorem fs_build_level4Only_of_preCaps
    {k : OG.κ} (T : SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k)
    {Ω_int : Set M} (hΩo : IsOpen Ω_int)
    (hChart_sub : T.base.Φ '' (T.base.tower.support ∪ T.base.L) ⊆ Ω_int)
    (P_cap : ∀ t : T.base.tower.Terminal, SwarmL4ActualPreOutletCap T.base Ω_int t)
    (hCorePair : Pairwise fun t₁ t₂ =>
      Disjoint (discCoreMap4D (P_cap t₁).D.disc '' OpenD2)
        (discCoreMap4D (P_cap t₂).D.disc '' OpenD2)) :
    ∃ F : SwarmRouteBLevel4Only_ST T.base Ω_int,
      F.toUniv.carrier ⊆ Ω_int ∪ range T.base.collar.collarMap :=
  l4Seam_build_level4Only_of_preCaps T.base hΩo hChart_sub T.D_o T.D_o_diffeo T.D_o_germ T.D_o_avoid
    (fun _ _ hne =>
      (T.D_o_pair hne).mono
        (image_mono (Set.prod_mono ball_subset_closedBall Subset.rfl))
        (image_mono (Set.prod_mono ball_subset_closedBall Subset.rfl)))
    P_cap hCorePair

end OutletAdapters

/-! ## Section 3 — Gap-1-Discharged Pure-Manifold Frontier #5 Reductions -/

section PureManifoldReductions

/-- **Maximally Tightened Single-Index Finite-2D-Obstacle Seam (`SwarmL4PureManifoldFinite2DSeam`)**:
With Gap 1 **100% unconditionally discharged**, hands the producer globally pairwise-disjoint
re-rooted 3-level charts `T k : SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k` (already
carrying `D_o` and `U_mod`!) plus ONLY a finite nearby index set `L_near` (`|shell l - shell k| ≤ 2`)
and a finite list `C_prev` of previously finalized smooth Level-4 pre-caps, asking **strictly** for
pure-manifold Level-4 cap data `SwarmL4PureManifoldCapData (T k).base ε_T` (ZERO `D_o`, ZERO `U_mod`,
ZERO `V_t`, ZERO `Ω`, ZERO `balanced = 0`, ZERO collar-germ isotopy, ZERO opaque `Z_prot`, ZERO spin
assumption on `M`)! -/
def SwarmL4PureManifoldFinite2DSeam : Prop :=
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
      (T : ∀ k : OG.κ, SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k)
      (_hBasePair : Pairwise fun k l =>
        Disjoint (l4CrossBaseCarrier (T k).base) (l4CrossBaseCarrier (T l).base))
      (_hBaseBand : ∀ k, l4CrossBaseCarrier (T k).base ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k))
      (k : OG.κ) (L_near : Finset OG.κ),
      k ∉ L_near →
      (∀ l ∈ L_near,
        l4CrossShell ε_T OG l ≤ l4CrossShell ε_T OG k + 2 ∧
        l4CrossShell ε_T OG k ≤ l4CrossShell ε_T OG l + 2) →
      ∀ (n_prev : ℕ) (l_prev : Fin n_prev → OG.κ)
        (t_prev : ∀ i : Fin n_prev, (T (l_prev i)).base.tower.Terminal)
        (C_prev : ∀ i : Fin n_prev, SwarmL4SinglePreOutletCap (T (l_prev i)).base (t_prev i)),
        (∀ i, l_prev i ∈ L_near) →
        (∀ i, range (C_prev i).D.disc.core ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG (l_prev i))) →
        (∀ i, Disjoint (range (C_prev i).D.disc.core) (l4CrossBaseCarrier (T k).base)) →
        (∀ i, ∀ l ∈ L_near, l ≠ l_prev i →
          Disjoint (range (C_prev i).D.disc.core) (l4CrossBaseCarrier (T l).base)) →
        Pairwise (fun i j =>
          Disjoint (discCoreMap4D (C_prev i).D.disc '' OpenD2)
            (discCoreMap4D (C_prev j).D.disc '' OpenD2)) →
        ∃ C : SwarmL4PureManifoldCapData (T k).base ε_T,
          (∀ t : (T k).base.tower.Terminal,
            range (C.cap t).D.disc.core ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k)) ∧
          (∀ t : (T k).base.tower.Terminal, ∀ l ∈ L_near,
            Disjoint (range (C.cap t).D.disc.core) (l4CrossBaseCarrier (T l).base)) ∧
          (∀ t : (T k).base.tower.Terminal, ∀ i : Fin n_prev,
            Disjoint (range (C.cap t).D.disc.core) (range (C_prev i).D.disc.core))

/-- Strict weakening check: AGY #40's `SwarmL4Finite2DObstacleSeam` immediately implies our
strictly weaker `SwarmL4PureManifoldFinite2DSeam` (forgetting the 5 model-side `D_o` fields). -/
theorem fs_pureManifoldFinite2D_of_finite2D
    (hFinite : SwarmL4Finite2DObstacleSeam) :
    SwarmL4PureManifoldFinite2DSeam := by
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW Q hNlf N_sep E hPair T hBasePair hBaseBand
    k L_near hkNotL hLb n_prev l_prev t_prev C_prev hlpL hCb hCk hCL hCpw
  obtain ⟨S, hBand, hBase, hPrev⟩ :=
    hFinite ε P OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other
      hBody_pw hCapBody_cross hInner_GW Q hNlf N_sep E hPair (fun m => (T m).base)
      hBasePair hBaseBand k L_near hkNotL hLb n_prev l_prev t_prev C_prev hlpL hCb hCk hCL hCpw
  exact ⟨⟨S.cap, S.core_pair, S.small⟩, hBand, hBase, hPrev⟩

/-- **FLAGSHIP FRONTIER #5 EXPORT (`fs_p1b_tower_v2_of_pureManifoldFinite2DSeam`)**:
Discharges the **LITERAL frozen Frontier #5 target `P1BSeparatedGeometricTowerAssemblyV3_v2`** from
the pure-manifold finite-2D-obstacle seam `SwarmL4PureManifoldFinite2DSeam`, supplying ALL model-side
outlet disks `D_o` and separated model rooms `U_mod` **unconditionally** via
`fs_exists_pairwiseDisjoint_rerootedThreeLevel_with_outlets`! -/
theorem fs_p1b_tower_v2_of_pureManifoldFinite2DSeam
    (hPure : SwarmL4PureManifoldFinite2DSeam) :
    P1BSeparatedGeometricTowerAssemblyV3_v2 := by
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW Q
    _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ hlf _
    _ _ _ _ _ _ _ _ N_sep E hPair _
  obtain ⟨T, _, _, _, _, _, _, hBasePair, _⟩ :=
    fs_exists_pairwiseDisjoint_rerootedThreeLevel_with_outlets E hGW_sub hGW_int hN₀_disj hBody_pw hPair
  have hδ_div20 : ∀ t, δ_out t ≤ sepBaseRadius ε_T t / 20 :=
    (l4Cross_controlRadius_shell_bounds ε).2.2.1
  have hBaseBand : ∀ k, l4CrossBaseCarrier (T k).base ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k) :=
    l4Cross_baseCarrier_subset_shellBand ε_T hδ_div20 hGW_sub E.N_sep_sup E.N_sep_small (fun m => (T m).base)
  obtain ⟨S, _, _, hPrePair⟩ :=
    l4SingleSeal_global_separation_of_finite2DObstacle ε_T hGW_sub hlf (fun m => (T m).base)
      hBaseBand hBasePair
      (fun k L_near hkL hLb n_prev l_prev t_prev C_prev hlpL hCb hCk hCL hCpw => by
        obtain ⟨C, hBand, hBase, hPrev⟩ :=
          hPure ε P OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other
            hBody_pw hCapBody_cross hInner_GW Q hlf N_sep E hPair T hBasePair hBaseBand
            k L_near hkL hLb n_prev l_prev t_prev C_prev hlpL hCb hCk hCL hCpw
        exact ⟨fs_singleIndex_preCarrierOn_of_caps (T k) C, hBand, hBase, hPrev⟩)
  exact l4Cross_seamRelative_rooms_and_assembly hGW_sub hlf S hPrePair

/-- **Frontier #4 + Pure-Manifold Finite-2D-Obstacle Seam → Literal Frozen `hP1B_v3`**! -/
theorem fs_hP1B_v3_of_pureManifoldFinite2DSeam
    (hSep : P1BHeight2CoreCapSeparationV3_v2)
    (hPure : SwarmL4PureManifoldFinite2DSeam) :
    hP1B_v3 :=
  hP1B_v3_of_separatedGeometricTowerAssembly_v2 hSep
    (fs_p1b_tower_v2_of_pureManifoldFinite2DSeam hPure)

/-- **Gap-1-Discharged Global Pure-Manifold Seam (`SwarmL4PureManifoldGlobalSeam`)**:
Tightening of `SwarmL4HeightRaiseStructuredSeam` supplying `T k` with built-in model outlet disks
`D_o` and open model rooms `U_mod` inside pairwise-disjoint `U_base k`, asking ONLY for globally
pairwise-disjoint `SwarmL4PureManifoldCapData (T k).base ε_T`. -/
def SwarmL4PureManifoldGlobalSeam : Prop :=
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
      (T : ∀ k : OG.κ, SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k)
      (U_base : OG.κ → Set M)
      (_hUbo : ∀ k, IsOpen (U_base k))
      (_hUb_pw : Pairwise fun k l => Disjoint (U_base k) (U_base l))
      (_hBase_sub : ∀ k, l4CrossBaseCarrier (T k).base ⊆ U_base k ∩ N_sep k),
      ∃ C : ∀ k : OG.κ, SwarmL4PureManifoldCapData (T k).base ε_T,
        Pairwise fun k l => Disjoint (C k).preCarrier (C l).preCarrier

/-- Global pure-manifold seam → literal frozen `P1BSeparatedGeometricTowerAssemblyV3_v2`! -/
theorem fs_p1b_tower_v2_of_pureManifoldGlobalSeam
    (hGlob : SwarmL4PureManifoldGlobalSeam) :
    P1BSeparatedGeometricTowerAssemblyV3_v2 := by
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW Q
    _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ hlf _
    _ _ _ _ _ _ _ _ N_sep E hPair _
  obtain ⟨T, U_base, hUbo, _, _, hBaseU, hUb_pw, _, hBaseN⟩ :=
    fs_exists_pairwiseDisjoint_rerootedThreeLevel_with_outlets E hGW_sub hGW_int hN₀_disj hBody_pw hPair
  obtain ⟨C, hCpw⟩ :=
    hGlob ε P OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
      hCapBody_cross hInner_GW Q hlf N_sep E hPair T U_base hUbo hUb_pw
      (fun k => subset_inter (hBaseU k) (hBaseN k))
  exact l4Cross_seamRelative_rooms_and_assembly hGW_sub hlf
    (fun k => SwarmL4SingleIndexPreCarrier.mk (T k).base (fs_singleIndex_preCarrierOn_of_caps (T k) (C k)))
    hCpw

end PureManifoldReductions

/-! ## Section 4 — Master Unconditional Gap-1 Seal Certificate -/

section UnconditionalCertificate

/-- **Master Unconditional Gap-1 Certificate (`fs_unconditional_gap1_certificate`)**:
Packages in one kernel-checked theorem:
1. Zero-isotopy multi-kink resolved Stage-3 model realization with embedded framed `.second` outlet
   disks inside `ball 0 (1/2) ×ˢ ball 0 (1/2)` (`fs_exists_multiKink_towerStage_with_outletDisks`),
2. Unconditional global pairwise-disjoint re-rooted 3-level manifold tower charts WITH built-in
   embedded framed model outlet disks `D_o` and separated open model rooms `U_mod`
   (`fs_exists_pairwiseDisjoint_rerootedThreeLevel_with_outlets`),
3. Arbitrarily many pairwise-disjoint smooth embedded corner tori on any `FramedSurface`
   (`fs_exists_cornerTori_family_on_surface`),
4. Unconditional odd/even Stage-3 parent normal-gauge cancellation (`l4Seam_stage3_parentGauge_oddTwist`),
5. Formal Gap-2 dual-meridian linking obstruction boundary
   (`l4SingleSeal_compactDualSphere_meridian_obstruction`). -/
theorem fs_unconditional_gap1_certificate :
    (∀ (k : ℕ) (σ : Fin k → Bool) {U : Set complexTwoSpace},
      IsOpen U → MapsTo (OAIBridge.multiKinkCore σ) (ball (0 : ℂ) 1) U →
      ∃ (stage : TowerStage .partiallyCapped) (D_o : stage.surface.sites.sites → ambientSelfMap),
        SameBoundaryGerm stage.surface.attachingBoundary.chart id ∧
        stage.interiorSupport ⊆ U ∧
        stage.surface.sites.sites.ncard = k ∧
        (∀ p, DiffeoOn (D_o p) (zeroSlice closedUnitDisk) ∧
          SameBoundaryGerm (D_o p) (stage.surface.outgoingBoundary (p, .second)).chart ∧
          Disjoint (D_o p '' zeroSlice (ball (0 : ℂ) 1)) stage.support ∧
          D_o p '' zeroSlice closedUnitDisk ⊆ ball (0 : ℂ) (1 / 2) ×ˢ ball (0 : ℂ) (1 / 2)) ∧
        Pairwise (fun p q =>
          Disjoint (D_o p '' zeroSlice closedUnitDisk) (D_o q '' zeroSlice closedUnitDisk))) ∧
    (∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
      {OG : TwoScaleProp16_1Output P δ_out η_fill}
      {N₀ N_sep : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
      {Q : P1BGeometricHandoffV3 OG N₀ G_W}
      (E : V3BalancedCoreCaps_v2 Q N_sep),
      (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) →
      (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k)) →
      (∀ k, Disjoint (N₀ k) OG.obstacleW) →
      Pairwise (fun k₁ k₂ =>
        Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
          (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) →
      Pairwise (fun i j : Σ k, Height2CapIndex (G_W k) =>
        Disjoint (range (E.cap i.1 i.2).disc.framing) (range (E.cap j.1 j.2).disc.framing)) →
      ∃ (T : ∀ k : OG.κ, SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k)
        (U_base : OG.κ → Set M),
        (∀ k, IsOpen (U_base k)) ∧
        (∀ k, l4CrossBaseCarrier (T k).base ⊆ U_base k ∩ N_sep k) ∧
        Pairwise (fun k l => Disjoint (U_base k) (U_base l)) ∧
        Pairwise (fun k l =>
          Disjoint (l4CrossBaseCarrier (T k).base) (l4CrossBaseCarrier (T l).base))) ∧
    (∀ (surf : FramedSurface) {p : ScaledDisk}, p ∈ surf.sites.sites → ∀ (N : ℕ)
      {V K_ext : Set complexTwoSpace}, IsOpen V → IsClosed K_ext → surf.image ⊆ V →
      (∀ j : Fin N, Disjoint K_ext
        (surf.chart '' ((fun u : unitCircle =>
          (surf.sites.torusInclusion p (u, circleParam (fsCornerParamFin N j)), (0 : ℂ))) '' univ))) →
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧
        let c : Fin N → twoTorus → complexTwoSpace :=
          fun j => surf.chart ∘ fsCornerTorus surf.sites p (circleParam (fsCornerParamFin N j)) r
        (∀ j, Injective (c j)) ∧
        Pairwise (fun i j => Disjoint (range (c i)) (range (c j))) ∧
        (∀ j, range (c j) ⊆ V) ∧
        (∀ j, Disjoint (range (c j)) (surf.image ∪ K_ext))) ∧
    (∀ (C : HandleSites) (A : ScaledDisk → unitCircle → ℂ →L[ℝ] ℂ),
      (∀ p ∈ C.sites, Continuous (A p)) →
      (∀ p ∈ C.sites, ∀ x, (A p x).IsInvertible) →
      (∀ p ∈ C.sites, ∀ x, detSign (A p x) = 1) →
      ∃ (h : C.ambientSurface → unitCircle),
        Continuous h ∧ (∀ v, SmoothAt h v) ∧
        (∀ p ∈ C.sites, HomotopicOn (fun x => A p x ∘L planeRotation
          (h (C.generatingCircle p .second x))) (fun _ => 1) Set.univ (isomorphismLocus ℂ ℂ))) ∧
    (let S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
     let p₀ : S2 := ⟨EuclideanSpace.single 0 (1 : ℝ),
       by rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp⟩
     let Q_dual : Set (S2 × ℂ) := Set.univ ×ˢ {(0 : ℂ)}
     let γ : unitCircle → S2 × ℂ := fun u => (p₀, u.val)
     ¬ ∃ D : C(ClosedD2, S2 × ℂ),
       Disjoint (range D) Q_dual ∧
       ∀ u : unitCircle,
         D (boundaryS1ToD2 (l4SingleSeal_unitCircleToBoundaryS1 u)) = γ u) := by
  refine ⟨?_, ?_, ?_, ?_, l4SingleSeal_compactDualSphere_meridian_obstruction.2.2.2.2⟩
  · intro _ σ _ hUo hUm
    exact fs_exists_multiKink_towerStage_with_outletDisks σ hUo hUm
  · intro M _ _ _ _ r δ_geom δ_out η_fill K ι P OG N₀ N_sep G_W Q E hGW hGWi hNd hBpw hPair
    obtain ⟨T, U_base, hUo, _, _, hBU, hUpw, hBDisj, hBN⟩ :=
      fs_exists_pairwiseDisjoint_rerootedThreeLevel_with_outlets E hGW hGWi hNd hBpw hPair
    exact ⟨T, U_base, hUo, fun k => subset_inter (hBU k) (hBN k), hUpw, hBDisj⟩
  · intro surf p hp N V K_ext hVo hKc hIV hDS
    obtain ⟨r, hr0, hr1, hinj, _, hpw, hV, hD, _⟩ :=
      fs_exists_cornerTori_family_on_surface surf hp N hVo hKc hIV hDS
    exact ⟨r, hr0, hr1, hinj, hpw, hV, hD⟩
  · intro C A hA hi hpos
    obtain ⟨h, hh, hsm, hhom, _, _, _, _⟩ :=
      l4Seam_stage3_parentGauge_oddTwist (M := Euc4) C A hA hi hpos
    exact ⟨h, hh, hsm, hhom⟩

end UnconditionalCertificate

#print axioms fs_exists_actual_rerooted_threeLevel_with_outletDisks_in_open
#print axioms fs_exists_pairwiseDisjoint_rerootedThreeLevel_with_outlets
#print axioms fs_singleIndex_preCarrierOn_of_caps
#print axioms fs_build_level4Only_of_preCaps
#print axioms fs_pureManifoldFinite2D_of_finite2D
#print axioms fs_p1b_tower_v2_of_pureManifoldFinite2DSeam
#print axioms fs_hP1B_v3_of_pureManifoldFinite2DSeam
#print axioms fs_p1b_tower_v2_of_pureManifoldGlobalSeam
#print axioms fs_unconditional_gap1_certificate

end Poincare4DModern.Core
