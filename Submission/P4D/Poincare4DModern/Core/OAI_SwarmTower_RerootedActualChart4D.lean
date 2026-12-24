import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_RimGuard4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual re-rooted local three-level chart with the full fixed-collar
product guard. The chart image is ambient open and entirely in the
allowed exterior. The collar itself is compact, not required to lie
in an ambient-open allowed room at the old outward seam. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped ContDiff Manifold

section Actual
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}

structure SwarmActualRerootedThreeLevel_ST (N₀ N_sep : OG.κ → Set M) (k : OG.κ) where
  tower : Tower
  admissible : tower.Admissible
  levels : tower.HasLevels [.uncapped,.uncapped,.partiallyCapped]
  W : Set complexTwoSpace
  Φ : complexTwoSpace → M
  chart : (Φ '' W) ≃ₜ W
  openW : IsOpen W
  openV : IsOpen (Φ '' W)
  chart_eq : ∀ z : W, Φ z.1 = (chart.symm z).1
  smooth : ContMDiffOn (𝓘(ℝ,complexTwoSpace)) (𝓘(ℝ,Euc4)) ∞ Φ W
  regular : ∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)
  injective : InjOn Φ W
  invSmooth : ∃ Ξ : M → complexTwoSpace, ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,complexTwoSpace)) ∞ Ξ (Φ '' W) ∧
    ∀ y : Φ '' W, Ξ y.1 = (chart y).1
  L : Set complexTwoSpace
  compactL : IsCompact L
  base_sub : tower.support ∪ L ⊆ W
  image_sub : Φ '' W ⊆ interior (N_sep k) ∩ OG.obstacleWExtᶜ
  innerBoundary : FramedDiskBoundary M OG.obstacleW
  collar : OuterWhitneyCollar4D innerBoundary (OG.b_W k)
  collar_sub : range collar.collarMap ⊆ N₀ k
  R : ℝ
  R_pos : 0 < R
  t₀ : ℝ
  t₀_lt : t₀ < 1/2
  product_eq : ∀ p : outerCollarAnnulus, t₀ ≤ ‖(p.1.1 : Euc2)‖ → ‖(p.1.1 : Euc2)‖ ≤ 1/2 →
    let z := tower.attachingBoundary.chart ((2 : ℝ) • oaiEuc2Iso p.1.1.1,R • oaiEuc2Iso p.1.2.1)
    z ∈ L ∧ Φ z = collar.collarMap p
  old_inner_far : (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
    collar.collarMap '' {p : outerCollarAnnulus | (3/4:ℝ) ≤ ‖(p.1.1:Euc2)‖ ∧ ‖(p.1.1:Euc2)‖ < 1 ∧ ‖(p.1.2:Euc2)‖ < 1}
  base_clear : Disjoint (Φ '' tower.interiorSupport) (collar.collarMap '' outerCollarClosedHalf)
  terminal_sub : ∀ j : tower.Terminal, Φ '' (tower.terminalBoundary j).support ⊆ interior (N_sep k) ∩ OG.obstacleWExtᶜ

private theorem outerPoint_not_seam {b₀ b₁ : FramedDiskBoundary M OG.obstacleW}
    (C : OuterWhitneyCollar4D b₀ b₁) (p : outerCollarAnnulus)
    (hp : 1/2 < ‖(p.1.1 : Euc2)‖) :
    C.collarMap p ∉ range b₀.map := by
  rintro ⟨q,hq⟩
  have he : C.collarMap (oaiSeamPoint q) = b₀.map q := C.seam_eq q
  have h := C.isEmbedding.injective (he.trans hq)
  have hn := congrArg (fun x : outerCollarAnnulus => ‖(x.1.1:Euc2)‖) h
  rw [oaiSeamPoint_norm q] at hn
  linarith

private lemma oldSeamPoint_of_half {b₀ : FramedDiskBoundary M OG.obstacleW}
    {L : Set M} {b₁ : FramedDiskBoundary M L}
    (C : OuterWhitneyCollar4D b₀ b₁) (p : outerCollarAnnulus)
    (hp : ‖(p.1.1:Euc2)‖ = 1/2) :
    C.collarMap p ∈ range b₀.map := by
  let u := (2:ℝ) • p.1.1.1
  have hu : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),hp]; norm_num
  let q : attachingRegion := ⟨(⟨u,mem_closedBall_zero_iff.mpr hu.le⟩,p.1.2),mem_sphere_zero_iff_norm.mpr hu⟩
  have he : oaiSeamPoint q = p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change (1/2:ℝ) • ((2:ℝ) • p.1.1.1) = p.1.1.1
      rw [smul_smul]; norm_num
    · rfl
  have hs : C.collarMap (oaiSeamPoint q) = b₀.map q := C.seam_eq q
  rw [he] at hs
  exact ⟨q,hs.symm⟩

set_option maxHeartbeats 0 in
theorem swarm_exists_actual_rerooted_threeLevel
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hPair : Pairwise (fun i j : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (E.cap i.1 i.2).disc.framing) (range (E.cap j.1 j.2).disc.framing)))
    (k : OG.κ) :
    Nonempty (SwarmActualRerootedThreeLevel_ST N₀ N_sep k) := by
  classical
  obtain ⟨δ,hδ,hδq,hPunc,b',C₀,hC₀,hCroot,hCN,hb',hFar₀⟩ :=
    swarm_fixedCollar_exists_root_exact Q hGW hN₀_disj k
  obtain ⟨S',hGenus,hCut,hA,hB⟩ := swarm_exists_rerooted_surface_stage Q k hδ hδq hPunc b' hb'
  have hSsub : S'.toThickened.thickening ⊆ (G_W k).stage1.toThickened.thickening :=
    hCut.symm ▸ swarm_rerooted_root_sub Q k (1/2-δ)
  obtain ⟨G',hStage,hBodySub,hBodyEq,e,hBoundary,hOldCapMap,hSector⟩ :=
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
    · exact disjoint_left.mp hRootClear ⟨h,hx.2⟩ hy
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact disjoint_left.mp (hUpper j .first) (image_subset_range _ _ hy) hj
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact disjoint_left.mp (hUpper j .second) (image_subset_range _ _ hy) hj
  have hOldB : Disjoint G'.toEmbeddedCappedGrope4D.bodyCarrier (range (OG.b_W k).map) := by
    rw [disjoint_left]
    rintro x hx ⟨p,rfl⟩
    let q : outerCollarAnnulus := ⟨p.1,by
      change (1/4:ℝ) ≤ ‖(p.1.1:Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩
    have hq : 1/2 < ‖(q.1.1:Euc2)‖ := by
      change 1/2 < ‖(p.1.1:Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num
    have he : C₀.collarMap q = (OG.b_W k).map p := C₀.outer_eq p
    rw [← he] at hx
    exact disjoint_left.mp hBodyClear ⟨hx,outerPoint_not_seam C₀ q hq⟩ ⟨q,hq.le,rfl⟩
  let Ω := interior (N_sep k) ∩ OG.obstacleWExtᶜ
  have hΩ : IsOpen Ω := isOpen_interior.inter OG.isClosed_obstacleWExt.isOpen_compl
  have hBodyΩ : G'.toEmbeddedCappedGrope4D.bodyCarrier ⊆ Ω := by
    intro x hx
    have hOld := (G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier (hBodySub hx)
    have hn : x ∈ N_sep k := E.N_sep_sup k (hGW k hOld)
    refine ⟨interior_mono (E.N_sep_sup k) (hGW_int k ⟨hOld,fun hb => disjoint_left.mp hOldB hx hb⟩),?_⟩
    rintro (hObs | hCol)
    · exact disjoint_left.mp (E.N_sep_disj k) hn hObs
    · obtain ⟨l,p,hp,rfl⟩ := mem_iUnion.mp hCol
      by_cases hkl : k = l
      · subst l
        have hge : 1/2 ≤ ‖(p.1.1:Euc2)‖ := hp
        rcases hge.eq_or_lt with he | hlt
        · exact disjoint_left.mp hOldB hx (oldSeamPoint_of_half (OG.outerCollar k) p he.symm)
        · exact disjoint_left.mp (E.N_sep_outer k k) hn ⟨p,hlt,rfl⟩
      · exact disjoint_left.mp (E.N_sep_other k l hkl) hn ⟨p,rfl⟩
  let Ωi := Ω \ range C₀.collarMap
  let : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1/4:ℝ) ≤ ‖(p.1:Euc2)‖}).isCompact)
  have hΩi : IsOpen Ωi := hΩ.sdiff (isCompact_range C₀.isEmbedding.continuous).isClosed
  let cap (i : Height2CapIndex G') := (E.cap k (e i)).retagBoundary
    (fun p => (congrArg (fun w : FramedDiskBoundary M OG.obstacleW => w.map p) (hBoundary i)).symm)
  have hFrame (i : Height2CapIndex G') :
      (cap i).disc.framing = (E.cap k (e i)).disc.framing := rfl
  have hMap (i : Height2CapIndex G') :
      discCoreMap4D (cap i).disc = discCoreMap4D (E.cap k (e i)).disc := rfl
  let E' : SwarmBalancedCapFamily G' P.orient Ω Ωi :=
    { cap := cap
      cap_sub := by
        intro i
        refine (swarm_cap_frame_sub_open_union_boundary (cap i).disc).trans (union_subset ?_ ?_)
        · rw [hFrame]; exact fun x hx => ⟨E.cap_open_int k _ hx,E.cap_open_ext k _ hx⟩
        · exact (height2CapBoundary_subset_body G' i).trans hBodyΩ
      cap_open_int := by
        intro i
        rw [hFrame]
        intro x hx
        exact ⟨⟨E.cap_open_int k _ hx,E.cap_open_ext k _ hx⟩,
          fun hc => disjoint_left.mp (E.cap_open_body k (e i) k) hx
            (Or.inl (Or.inl (hCroot hc)))⟩
      cap_open_body := fun i => (E.cap_open_body k (e i) k).mono_right hBodySub
      cap_transverse_tripleFree := fun i => E.cap_transverse_tripleFree_ST k (e i)
      cap_balance := fun i => E.cap_balance k (e i)
      frame_pair := by
        intro i j hij
        rw [hFrame,hFrame]
        exact hPair (show (⟨k,e i⟩ : Σ l, Height2CapIndex (G_W l)) ≠ ⟨k,e j⟩ from
          fun h => hij (e.injective (by simpa using h)))
      body_sub := hBodyΩ
      sector_int := by
        intro i
        rw [hSector]
        intro x hx
        refine ⟨swarm_capSector_sub_controlled_interior E hGW hGW_int k _ hx,?_⟩
        have hbranch := swarm_capSector_sub_branch (G_W k) (e i) false hx
        intro hc
        generalize he : e i = a at hbranch
        rcases a with ⟨a,l⟩
        cases a with
        | inl j => exact disjoint_left.mp (hUpper j .first) hc hbranch
        | inr j => exact disjoint_left.mp (hUpper j .second) hc hbranch }
  obtain ⟨B,t,R,T,W,Φ,φ,htq,ht,hR,hRle,ha,hl,hatt,hsub,hWo,hVo,hWL,hVΩ,hφ,hcd,hbij,hinv,hProd,hGerm,hInt3,hTerm⟩ :=
    swarm_exists_generic_actual_threeLevel E' hΩ hΩi
  have hProdB : ∀ u v : Euc2, t ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
      let z : complexTwoSpace := (oaiEuc2Iso u,R • oaiEuc2Iso v)
      z ∈ swarmIncomingGuard t R ∧ B.bodyTower.attachingBoundary.chart z = z ∧
        B.Φ z = G'.stage1.baseMap (euc2ProdToEuc4 (u,(2*R) • v)) := by
    intro u v hu hu1 hv
    obtain ⟨hz,hc,he⟩ := hProd u v hu hu1 hv
    refine ⟨hz,?_,?_⟩
    · rwa [hatt] at hc
    · exact ((hGerm _ (Or.inr hz)).eq_of_nhds).symm.trans he
  obtain ⟨t',R',ht'q,ht',hR',hR'le,hGuardSub,hRim,hProd'⟩ :=
    swarm_incoming_guard_shrink_rim B htq ht hR hProdB
  have hS'N : S'.toThickened.thickening ⊆ N₀ k := fun x hx =>
    hGW k ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier (Or.inl (Or.inl (hSsub hx))))
  have hR'1 : 2*R' ≤ 1 := by linarith [B.R_in_lt_quarter]
  obtain ⟨b'',C,hCN',hColProd,hFar,hHalves,hOut⟩ :=
    swarm_exists_fullGuard_fixedCollar S' C₀ hS'N hCN (hN₀_disj k) hRootClear ht'q ht' hR' hR'1
  let L := swarmIncomingGuard t' R'
  have hWL' : T.support ∪ L ⊆ W := (union_subset_union Subset.rfl hGuardSub).trans hWL
  have hInj : InjOn Φ W := by
    intro x hx y hy he
    have h := φ.symm.injective (show φ.symm ⟨x,hx⟩ = φ.symm ⟨y,hy⟩ from
      Subtype.ext ((hφ ⟨x,hx⟩).symm.trans (he.trans (hφ ⟨y,hy⟩))))
    exact congrArg Subtype.val h
  have hP (p : outerCollarAnnulus) (hp : t'/2 ≤ ‖(p.1.1:Euc2)‖) (hq : ‖(p.1.1:Euc2)‖ ≤ 1/2) :
      let z := T.attachingBoundary.chart ((2:ℝ) • oaiEuc2Iso p.1.1.1,R' • oaiEuc2Iso p.1.2.1)
      z ∈ L ∧ Φ z = C.collarMap p := by
    let u := (2:ℝ) • p.1.1.1
    have hu : t' ≤ ‖u‖ := by
      dsimp [u]; rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; linarith
    have hu1 : ‖u‖ ≤ 1 := by
      dsimp [u]; rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; linarith
    obtain ⟨hz,hchart,hEq⟩ := hProd' u p.1.2.1 hu hu1 (mem_closedBall_zero_iff.mp p.1.2.2)
    change (oaiEuc2Iso u,R' • oaiEuc2Iso p.1.2.1) ∈ L at hz
    have hchart' : T.attachingBoundary.chart (oaiEuc2Iso u,R' • oaiEuc2Iso p.1.2.1) =
        (oaiEuc2Iso u,R' • oaiEuc2Iso p.1.2.1) := hatt.symm ▸ hchart
    change T.attachingBoundary.chart ((2:ℝ) • oaiEuc2Iso p.1.1.1,R' • oaiEuc2Iso p.1.2.1) ∈ L ∧ _
    have hUmap : oaiEuc2Iso u = (2:ℝ) • oaiEuc2Iso p.1.1.1 := by
      dsimp [u]; exact oaiEuc2Iso.map_smul (2:ℝ) p.1.1.1
    rw [← hUmap,hchart']
    refine ⟨hz,?_⟩
    rw [(hGerm _ (Or.inr (hGuardSub hz))).eq_of_nhds,hEq,hStage, hColProd p hp hq]
  have hBaseClear : Disjoint (Φ '' T.interiorSupport) (C.collarMap '' outerCollarClosedHalf) := by
    rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨p,hp,he⟩
    have hxW := hWL' (Or.inl (T.nostrict hx))
    have hC₀mem : Φ x ∈ C₀.collarMap '' outerCollarClosedHalf :=
      hHalves ⟨p,hp,he⟩
    by_cases hxB : x ∈ B.bodyTower.interiorSupport
    · have hΦB := (hGerm x (Or.inl (B.bodyTower.nostrict hxB))).eq_of_nhds
      have hGB : Φ x ∈ G'.toEmbeddedCappedGrope4D.bodyCarrier :=
        hΦB.symm ▸ B.body_image_sub (mem_image_of_mem _ (B.bodyTower.nostrict hxB))
      have hbb : Φ x ∈ range b'.map := by
        by_contra hn
        exact disjoint_left.mp hBodyClear ⟨hGB,hn⟩ hC₀mem
      have hp1 : ‖(p.1.1:Euc2)‖ = 1/2 := by
        have hge : 1/2 ≤ ‖(p.1.1:Euc2)‖ := hp
        rcases hge.eq_or_lt with hh | hh
        · exact hh.symm
        · obtain ⟨q,hq,hEq⟩ := hOut p hh
          exact (outerPoint_not_seam C₀ q hq ((he.symm.trans hEq) ▸ hbb)).elim
      have hu : t'/2 ≤ ‖(p.1.1:Euc2)‖ := by rw [hp1]; linarith
      have hPval := hP p hu hp1.le
      let z : complexTwoSpace := ((2:ℝ) • oaiEuc2Iso p.1.1.1,R' • oaiEuc2Iso p.1.2.1)
      have hzNorm : ‖z.1‖ = 1 := by
        change ‖(2:ℝ) • oaiEuc2Iso p.1.1.1‖ = 1
        rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
          LinearIsometryEquiv.norm_map,hp1]; norm_num
      have hzEq : T.attachingBoundary.chart z = z := by
        have h := (hProd' ((2:ℝ) • p.1.1.1) p.1.2.1
          (by rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),hp1]; linarith)
          (by rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),hp1]; norm_num)
          (mem_closedBall_zero_iff.mp p.1.2.2)).2.1
        rw [hatt]
        rw [LinearIsometryEquiv.map_smul] at h
        exact h
      change T.attachingBoundary.chart z ∈ L ∧ Φ (T.attachingBoundary.chart z) = C.collarMap p at hPval
      rw [hzEq] at hPval
      have hzW := hWL' (Or.inr hPval.1)
      have hzx := hInj hzW hxW (hPval.2.trans he)
      exact hRim z hPval.1 hzNorm (hzx.symm ▸ hxB)
    · have hi := hInt3 (mem_image_of_mem _ ⟨hx,hxB⟩)
      exact hi.2 (image_subset_range _ _ hC₀mem)
  refine ⟨{
    tower := T, admissible := ha, levels := hl, W := W, Φ := Φ, chart := φ,
    openW := hWo, openV := hVo, chart_eq := hφ, smooth := hcd, regular := hbij,
    injective := hInj, invSmooth := hinv, L := L, compactL := swarmIncomingGuard_compact t' R',
    base_sub := hWL', image_sub := hVΩ, innerBoundary := b'', collar := C,
    collar_sub := hCN', R := R', R_pos := hR', t₀ := t'/2, t₀_lt := by linarith,
    product_eq := hP, old_inner_far := ?_, base_clear := hBaseClear,
    terminal_sub := fun j => (hTerm j).trans sdiff_subset }⟩
  intro x hx
  obtain ⟨p,hp,he⟩ := hFar₀ hx
  exact ⟨p,hp,(hFar p hp.1).trans he⟩

end Actual
#print axioms swarm_exists_actual_rerooted_threeLevel
end Poincare4DModern.Core
