import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_Level3ControlledGraft4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The actual cap family, recovered body, and compact scaled product guard
give a three-level chart at the original attaching circle without any
additional geometric separation premise. Terminal outlet control is
retained explicitly for the Level-4 filling engine. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped ContDiff Manifold
section ActualCap

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}

theorem swarm_actual_threeLevel_controlled_of_extended_core_separation
    (orient : SmoothOrientation4D M)
    {k : OG.κ} {U_body : Set M} (B : BodyStagesChart_ST (G_W k) U_body)
    (C : ∀ t : B.bodyTower.Terminal, SwarmStage3ExtendedCap_ST orient B t)
    (L : Set complexTwoSpace) (hLc : IsCompact L) (hLW : L ⊆ B.W)
    (hLmod : ∀ t, Disjoint (B.outletDisk t '' zeroSlice (ball (0 : ℂ) 1)) L)
    {Ω Ω_int : Set M} (hΩ : IsOpen Ω) (hΩint : IsOpen Ω_int)
    (hBΩ : B.Φ '' B.W ⊆ Ω)
    (hCore : ∀ t, range (C t).disc.core ⊆ Ω)
    (hInt : ∀ t u, ‖u‖ < 1 → (C t).disc.extMap (euc2ProdToEuc4 (u,0)) ∈ Ω_int)
    (hIntClear : ∀ t, Disjoint
      ((C t).disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2))))
      (B.Φ '' (B.bodyTower.support ∪ L)))
    (hIntPair : ∀ t s, t ≠ s → Disjoint
      (closure ((C t).disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2)))))
      ((C s).disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2))))) :
    ∃ (T₃ : Tower) (W : Set complexTwoSpace) (Φ : complexTwoSpace → M)
      (φ : (Φ '' W) ≃ₜ W),
      T₃.Admissible ∧ T₃.HasLevels [.uncapped,.uncapped,.partiallyCapped] ∧
      T₃.attachingBoundary = B.bodyTower.attachingBoundary ∧
      B.bodyTower.support ⊆ T₃.support ∧
      IsOpen W ∧ IsOpen (Φ '' W) ∧ T₃.support ∪ L ⊆ W ∧ Φ '' W ⊆ Ω ∧
      (∀ z : W, Φ z.1 = (φ.symm z).1) ∧
      ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W ∧
      (∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)) ∧
      (∃ Ξ : M → complexTwoSpace,
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Ξ (Φ '' W) ∧
        ∀ y : Φ '' W, Ξ y.1 = (φ y).1) ∧
      EqOn Φ B.Φ (B.bodyTower.support ∪ L) ∧
      (∀ x ∈ B.bodyTower.support ∪ L, Φ =ᶠ[𝓝 x] B.Φ) ∧
      Φ '' (T₃.interiorSupport \ B.bodyTower.interiorSupport) ⊆ Ω_int ∧
      (∀ j : T₃.Terminal, Φ '' (T₃.terminalBoundary j).support ⊆ Ω_int) := by
  classical
  let T := B.bodyTower.Terminal
  let K_base := B.bodyTower.support ∪ L
  have hKcompact : IsCompact K_base := B.bodyTower.compact_support.union hLc
  have hKsub : K_base ⊆ B.W := union_subset B.support_sub_W hLW
  let A_mod : T → Set complexTwoSpace := fun t => B.outletDisk t '' zeroSlice (ball (0 : ℂ) 1)
  have hA_mod_B : ∀ t, Disjoint (A_mod t) K_base := fun t =>
    disjoint_union_right.mpr ⟨B.outletDisk_disj_body t,hLmod t⟩
  have hA_mod_cl : ∀ t, closure (A_mod t) ⊆ B.outletDisk t '' zeroSlice closedUnitDisk := by
    intro t
    have hc : IsCompact (B.outletDisk t '' zeroSlice closedUnitDisk) :=
      (isCompact_closedUnitDisk.prod isCompact_singleton).image_of_continuousOn
        (B.outletDisk_diffeo t).cont
    exact closure_minimal (image_mono (prod_mono ball_subset_closedBall Subset.rfl)) hc.isClosed
  have hA_mod_AA : ∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (closure (A_mod t₁)) (A_mod t₂) := by
    intro t₁ t₂ hne
    refine (disjoint_left.mpr ?_).mono_left (hA_mod_cl t₁)
    rintro y ⟨⟨z,w⟩,⟨hz,hw⟩,rfl⟩ hy₂
    have hw0 : w = 0 := hw; subst hw0
    have hz_le : ‖z‖ ≤ 1 := mem_closedUnitDisk_iff.mp hz
    rcases hz_le.eq_or_lt with hz1 | hzlt
    · have hatt : (z,(0:ℂ)) ∈ attachingCircle := attachingCircle_iff.mpr ⟨hz1,rfl⟩
      have hmem : B.outletDisk t₁ (z,0) ∈ (B.bodyTower.terminalBoundary t₁).support := by
        rw [(B.outletDisk_germ t₁).eqOn_attachingCircle hatt]
        exact mem_image_of_mem _ hatt
      exact disjoint_left.mp (B.outletDisk_disj_body t₂) hy₂ (B.bodyTower.outlet_subset t₁ hmem)
    · exact disjoint_left.mp (B.outletDisk_pw_disjoint hne)
        (mem_image_of_mem _ (⟨mem_ball_zero_iff.mpr hzlt,rfl⟩ : (z,(0:ℂ)) ∈ zeroSlice (ball 0 1))) hy₂
  obtain ⟨Umod,hUmod,hUsub,hUavoid,hUpair⟩ :=
    exists_separated_open_nbhds_of_closure_disjoint_A8 hKcompact.isClosed A_mod hA_mod_B hA_mod_AA
  have hKMclosed : IsClosed (B.Φ '' K_base) :=
    (hKcompact.image_of_continuousOn (B.Φ_smooth.continuousOn.mono hKsub)).isClosed
  let A_M : T → Set M := fun t =>
    (C t).disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2)))
  obtain ⟨Vraw,hVraw,hVrawsub,hVrawavoid,hVrawpair⟩ :=
    exists_separated_open_nbhds_of_closure_disjoint_A8 hKMclosed A_M hIntClear hIntPair
  let Vt (t : T) := Vraw t ∩ Ω_int
  have hVopen : ∀ t, IsOpen (Vt t) := fun t => (hVraw t).inter hΩint
  have hVcore : ∀ t u, ‖u‖ < 1 → (C t).disc.extMap (euc2ProdToEuc4 (u,0)) ∈ Vt t :=
    fun t u hu => ⟨hVrawsub t ⟨_,⟨(u,0),⟨mem_ball_zero_iff.mpr hu,rfl⟩,rfl⟩,rfl⟩,hInt t u hu⟩
  have hVavoid : ∀ t, Disjoint (Vt t) (B.Φ '' K_base) :=
    fun t => (hVrawavoid t).mono_left inter_subset_left
  have hVpair : Pairwise fun t s => Disjoint (Vt t) (Vt s) :=
    fun _ _ hne => (hVrawpair hne).mono inter_subset_left inter_subset_left
  have hex (t : T) :
      Nonempty (SwarmLevel4StageChart (B.bodyTower.terminalBoundary t) B.Φ
        (B.outletDisk t) (Umod t) Ω (Vt t) 1 1) := by
    obtain ⟨stage,W,Φ,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,_⟩ :=
      kinkyDisc_oai_stage_in_outletDisk_open_A8 orient (C t).disc
        (fun u hu => (C t).regular (⟨u,hu⟩,⟨0,mem_closedBall_self zero_le_one⟩))
        (C t).dp_open (C t).transverse (C t).no_triple (C t).balance hΩ (hCore t)
        (hVopen t) (hVcore t) (B.bodyTower.terminalBoundary t) B.Φ (C t).germ
        (B.outletDisk t) (B.outletDisk_diffeo t) (B.outletDisk_germ t)
        zero_lt_one zero_lt_one (hUmod t) (hUsub t)
    exact ⟨⟨stage,W,Φ,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩⟩
  let S (t : T) := Classical.choice (hex t)
  obtain ⟨T₃,W,Φ,φ,ha,hl,hat,hsupp,hint,hWo,hVo,hWsub,hΩsub,hφ,hcd,hbij,hinv,hEq,hGerm,hStages,hTerm⟩ :=
    exists_swarm_level3_controlled_graft_chart_ST B.bodyTower B.bodyTower_admissible B.bodyTower_hasLevels
      B.openW B.Φ B.Φ_smooth B.Φ_bij B.injOn_Φ L hLc hKsub Ω hBΩ
      B.outletDisk Umod Vt hUmod hUavoid hUpair hVopen hVavoid hVpair
      (fun _ => 1) (fun _ => 1) S
  refine ⟨T₃,W,Φ,φ,ha,hl,hat,?_,hWo,hVo,hWsub,hΩsub,hφ,hcd,hbij,hinv,hEq,hGerm,?_,?_⟩
  · rw [hsupp]; exact subset_union_left
  · rintro _ ⟨x,hx,rfl⟩
    rw [hint] at hx
    obtain ⟨t,ht⟩ := mem_iUnion.mp (hx.1.resolve_left hx.2)
    rw [hStages t ((S t).stage.nostrict ht)]
    exact ((S t).interior_room (mem_image_of_mem _ ht)).2

  · intro j
    exact (hTerm j).trans (iUnion_subset fun t => inter_subset_right)

/-- Original-root actual three-level tower, with the scaled-width
incoming product guard and all terminal outlets controlled. This is
unconditional on body/guard and inter-cap separation. It is NOT the
re-rooted fixed-collar packet required by Route (b). -/
theorem swarm_exists_actual_threeLevel_original_root
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hPair : Pairwise (fun i j : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (E.cap i.1 i.2).disc.framing) (range (E.cap j.1 j.2).disc.framing)))
    (k : OG.κ) {Ω : Set M} (hΩ : IsOpen Ω) (hNΩ : N_sep k ⊆ Ω) :
    ∃ (B : BodyStagesChart_ST (G_W k) Ω) (t R : ℝ)
      (T₃ : Tower) (W : Set complexTwoSpace) (Φ : complexTwoSpace → M)
      (φ : (Φ '' W) ≃ₜ W),
      3/4 < t ∧ t < 1 ∧ 0 < R ∧ R ≤ B.R_in ∧
      T₃.Admissible ∧ T₃.HasLevels [.uncapped,.uncapped,.partiallyCapped] ∧
      T₃.attachingBoundary = B.bodyTower.attachingBoundary ∧
      B.bodyTower.support ⊆ T₃.support ∧
      IsOpen W ∧ IsOpen (Φ '' W) ∧ T₃.support ∪ swarmIncomingGuard t R ⊆ W ∧ Φ '' W ⊆ Ω ∧
      (∀ z : W, Φ z.1 = (φ.symm z).1) ∧
      ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W ∧
      (∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)) ∧
      (∃ Ξ : M → complexTwoSpace,
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Ξ (Φ '' W) ∧
        ∀ y : Φ '' W, Ξ y.1 = (φ y).1) ∧
      (∀ u v : Euc2, t ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        let z : complexTwoSpace := (oaiEuc2Iso u, R • oaiEuc2Iso v)
        z ∈ swarmIncomingGuard t R ∧ T₃.attachingBoundary.chart z = z ∧
          Φ z = (G_W k).stage1.baseMap (euc2ProdToEuc4 (u,(2*R) • v))) ∧
      (∀ x ∈ B.bodyTower.support ∪ swarmIncomingGuard t R, Φ =ᶠ[𝓝 x] B.Φ) ∧
      Φ '' (T₃.interiorSupport \ B.bodyTower.interiorSupport) ⊆ interior (N_sep k) ∩ OG.obstacleWExtᶜ ∧
      (∀ j : T₃.Terminal, Φ '' (T₃.terminalBoundary j).support ⊆ interior (N_sep k) ∩ OG.obstacleWExtᶜ) := by
  obtain ⟨B,hBodySector⟩ := exists_bodyStagesChart_sector_ST (G_W k) hΩ
    ((G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans
      ((hGW k).trans ((E.N_sep_sup k).trans hNΩ)))
  obtain ⟨t,R,htq,ht,hR,hRle,_,hLW,hLmod,hLroot,hProd⟩ := swarm_body_exists_incoming_guard B
  let L := swarmIncomingGuard t R
  obtain ⟨C,hCore,_,hClass,hPairCore⟩ := swarm_actual_stage3_signed_cap_family_separated E hGW hPair k B
  have hBΩ : B.Φ '' B.W ⊆ Ω := by
    rintro _ ⟨z,hz,rfl⟩
    exact B.V_sub_U (B.Φ_mapsTo_V hz)
  have hInt : ∀ j u, ‖u‖ < 1 → (C j).disc.extMap (euc2ProdToEuc4 (u,0)) ∈
      interior (N_sep k) ∩ OG.obstacleWExtᶜ := by
    intro j u hu
    rcases hClass j ⟨_,⟨(u,0),⟨mem_ball_zero_iff.mpr hu,rfl⟩,rfl⟩,rfl⟩ with h | h
    · exact ⟨E.cap_open_int k _ h,E.cap_open_ext k _ h⟩
    · exact swarm_capSector_sub_controlled_interior E hGW hGW_int k _ h
  have hLbody : B.Φ '' L ⊆ (G_W k).toEmbeddedCappedGrope4D.bodyCarrier :=
    hLroot.trans (subset_union_left.trans subset_union_left)
  have hClear : ∀ j, Disjoint
      ((C j).disc.extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2))))
      (B.Φ '' (B.bodyTower.support ∪ L)) := by
    intro j
    rw [image_union]
    apply Disjoint.mono_left (hClass j)
    apply disjoint_union_left.mpr
    refine ⟨(E.cap_open_body k _ k).mono_right (union_subset B.body_image_sub hLbody),?_⟩
    exact disjoint_union_right.mpr ⟨hBodySector _,(swarm_capSector_disjoint_stage1 (G_W k) _).mono_right hLroot⟩
  obtain ⟨T,W,Φ,φ,ha,hl,hatt,hsub,hWo,hVo,hWL,hVΩ,hφ,hcd,hbij,hinv,hEq,hGerm,hInt3,hTerm⟩ :=
    swarm_actual_threeLevel_controlled_of_extended_core_separation P.orient B C L
      (swarmIncomingGuard_compact t R) hLW hLmod hΩ (isOpen_interior.inter OG.isClosed_obstacleWExt.isOpen_compl)
      hBΩ (fun j => (hCore j).trans hNΩ) hInt hClear hPairCore
  refine ⟨B,t,R,T,W,Φ,φ,htq,ht,hR,hRle,ha,hl,hatt,hsub,hWo,hVo,hWL,hVΩ,hφ,hcd,hbij,hinv,?_,hGerm,hInt3,hTerm⟩
  intro u v hu hu1 hv
  obtain ⟨hz,hchart,hΦ⟩ := hProd u v hu hu1 hv
  refine ⟨hz,?_,?_⟩
  · rw [hatt]; exact hchart
  · rw [hEq (Or.inr hz)]; exact hΦ

#print axioms swarm_actual_threeLevel_controlled_of_extended_core_separation
#print axioms swarm_exists_actual_threeLevel_original_root
end ActualCap
end Poincare4DModern.Core
