import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Sub2L17_4Prep4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1A — **Full Unconditional BKKPR Lemma 17.4** (`Sub2 + Sub3` Combined Closure!)
(`OAI_SwarmP1BDirect_Step1_Sub2L17_4Close4D`)

Chains:
1. `step1A_sub2_l17_4_prepExact` (`Sub2L17_4Prep4D`, importing `Sub2aExtDual4D` & `SymPushOff_Grope4D`),
2. `step1_caps_align_transverse_to_SB_family` (`L17_4_BaseAlign4D`, Claude-gated `45,910`),
3. `step1_l17_4_tube_aligned_caps_off_bases` (`L17_4_BaseTubeCaps4D`, gated `48,072`, executing
   `step1_exterior_parallelCopies`, `step1_handle_build_matched_necks`, `step1_l17_4_singleCap_tube`),
4. `step1_thinNormal_disj_closed` + `step1_extendCap_to_thinNormal` + `SmoothModelGrope4D.replaceLeaves`
   (matching `Sub3L17_4Thin4D` `48,981` with exact hop budget `rA_sep = 8 * rA + 3 * rB + 5`,
   `rB1 = rB + 2 * rA + 1 ≤ rA_sep`, under `2 * rA_sep + 1 ≤ 25_000_000_000` via `Hop25B4D`)!

Exports:
- **`step1A_lemma17_4_uncond`**: **full unconditional BKKPR Lemma 17.4** separating all A-side caps
  from all B-side caps globally for any `(a + 1, 1)` `Step1ABipGropeFamily`!
  Together with `Step1A_Sub1_InitHeight2` (`Sub1Init4D`), `Step1A_Sub4_L17_5_RaiseBSide` (`25B`),
  0-hop `Sub5`, and `Step1A_Sub6_ShellSep9To7`, this closes `P1BDirectV2Step1Sub1_Raise2To7` (`1A`)
  and `P1BDirectV2Step1` (`Step 1`).
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

section Lemma17_4Close

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

private structure L17_4TubedExact {D : P1BDirectPreparedData ε P OG}
    {a : ℕ} {flipped : Bool} {rA rB : ℕ}
    (F : Step1AL17_4PreAlignExact D a flipped rA rB) where
  C_A4 : ∀ α : Σ h : Σ k : OG.κ, Fin (F.G_std k).stage.toThickened.genus,
    SmoothModelGrope4D.LeafIdx (F.G_kept h),
    SmoothCap4D (SmoothModelGrope4D.leafBdy (F.G_kept α.1) α.2)
  hCA4_sub : ∀ α, Set.range (C_A4 α).disc.framing ⊆ step1HopRoom D (8 * rA + 3 * rB + 5) α.1.1
  hCA4_core : ∀ α (h : Σ k : OG.κ, Fin (F.G_std k).stage.toThickened.genus),
    Disjoint (Set.range (C_A4 α).disc.framing) ((F.G_std h.1).childB h.2).stage.toThickened.coreSurface
  hCA4_basis : ∀ α (h : Σ k : OG.κ, Fin (F.G_std k).stage.toThickened.genus),
    Disjoint (Set.range (C_A4 α).disc.framing)
      (step1_surfaceBasisCoreSet ((F.G_std h.1).childB h.2).stage)
  hCA4_open_Z : ∀ α,
    Disjoint ((C_A4 α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (F.Z_forb ∪ ⋃ k : OG.κ, (F.G_std k).stage.toThickened.thickening)

private lemma l17_4_alignAndTube_exact {D : P1BDirectPreparedData ε P OG}
    {a : ℕ} {flipped : Bool} {rA rB : ℕ} (hle : rB ≤ rA)
    (F : Step1AL17_4PreAlignExact D a flipped rA rB) :
    Nonempty (L17_4TubedExact F) := by
  let H := Σ k : OG.κ, Fin (F.G_std k).stage.toThickened.genus
  let Z_stage : Set M := ⋃ k : OG.κ, (F.G_std k).stage.toThickened.thickening
  obtain ⟨Φ, C_A3, -, hΦ_fix, hCA3_diffeo, hCA3_rng, -, hCA3_basis, hCA3_base, hCA3_tr,
      hCA3_finHits, hCA3_injHits⟩ :=
    step1_caps_align_transverse_to_SB_family
      (fun (h : H) => ((F.G_std h.1).childB h.2).stage)
      F.O_SB F.Z_fix F.hOSB_open F.hOSB_th F.hOSB_pw F.hOSB_K F.hOSB_lf
      F.hZfix_cl F.hZfix_bSB F.hZfix_torInt F.hZfix_torCore
      F.C_A2 F.hCA2_finA F.hCA2_bdy_fix F.hCA2_hits_disj_Z F.hCA2_disj_t1
      F.hCA2_selfFin F.hCA2_pairFin
  have hΨ_fix (α : _) (S : Set M) (hS : ∀ h : H, S ⊆ F.Z_fix h) :
      ∀ (x : M), x ∈ S → ∀ (Ψ : SmoothDiffeo4D M),
        (∀ y, (∀ h, (Set.range (F.C_A2 α).disc.framing ∩ F.O_SB h).Nonempty → y ∉ F.O_SB h) → Ψ y = y) →
        (∀ h, (Set.range (F.C_A2 α).disc.framing ∩ F.O_SB h).Nonempty → ∀ y ∈ F.O_SB h, Ψ y = Φ h y) →
        Ψ x = x := by
    intro x hx Ψ hOut hIn
    by_cases hex : ∃ h, (Set.range (F.C_A2 α).disc.framing ∩ F.O_SB h).Nonempty ∧ x ∈ F.O_SB h
    · rcases hex with ⟨h, hhit, hxO⟩; rw [hIn h hhit x hxO, hΦ_fix h x (hS h hx)]
    · push Not at hex; exact hOut x hex
  have hHit_imp (α : _) (h : H) (h3 : (Set.range (C_A3 α).disc.framing ∩ F.O_SB h).Nonempty) :
      (Set.range (F.C_A2 α).disc.framing ∩ F.O_SB h).Nonempty := by
    rcases h3 with ⟨y, hy3, hyO⟩
    rcases hCA3_rng α hy3 with hy2 | hyU
    · exact ⟨y, hy2, hyO⟩
    · rcases mem_iUnion₂.mp hyU with ⟨h', hh', hyO'⟩
      by_cases heq : h' = h
      · exact heq ▸ hh'
      · exact False.elim (Set.disjoint_left.mp (F.hOSB_pw heq) hyO' hyO)
  obtain ⟨C_A4, hCA4_rng, -, hCA4_core, hCA4_basis, hCA4_open_Z⟩ :=
    step1_l17_4_tube_aligned_caps_off_bases
      F.G_std F.Λ_B F.hΛB0 (step1HopRoom D rA)
      (step1HopRoom_isOpen D rA) (step1HopRoom_disj_K D rA) F.body_pw
      F.ε_ext F.δ_B' F.b_ext F.T_ext F.D_ext F.Δ_ext
      F.hε0 F.hδB'32 F.hT_inter_D F.hD_inj F.hD_sub_W F.hD_disj_otherSB F.hD_disj_tor
      F.hD_eq F.hD_hits F.hΔ_sub_W F.hΔ_open_disj_D F.hΔ_disj_SB
      F.O_SB F.hOSB_open F.hOSB_th (fun h => (F.hOSB_sub_hop h).trans (step1HopRoom_mono D hle h.1))
      F.hOSB_pw F.hOSB_lf F.Z_forb Z_stage F.hZforb_cl F.hZstage_cl rfl
      F.hZforb_disj_core F.hD_disj_Z F.hΔ_disj_Z C_A3
      (fun α => (SmoothModelGrope4D.leafBdy_subset_bodyCarrier (F.G_kept α.1) α.2).trans (F.hZforb_Gk α.1))
      F.hCA2_bdy_disj_SB
      (fun α => by
        obtain ⟨Ψ, hOut, hIn, -, hFr, -⟩ := hCA3_diffeo α
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hz; rw [hFr p] at hz
        have hfix : Ψ ((F.C_A2 α).disc.framing p) = Ψ (Ψ ((F.C_A2 α).disc.framing p)) :=
          (hΨ_fix α (F.Z_forb ∪ Z_stage) (fun h => union_subset (F.hZfix_forb h)
            (iUnion_subset fun k => F.hZfix_stage h k)) _ hz Ψ hOut hIn).symm
        exact Set.disjoint_left.mp (F.hCA2_open_disj_Z α) ⟨p, hp, rfl⟩
          (Ψ.toHomeomorph.injective hfix ▸ hz))
      (fun α h => by
        obtain ⟨Ψ, hOut, hIn, -, hFr, -⟩ := hCA3_diffeo α
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hd; rw [hFr p] at hd
        have heq := Ψ.toHomeomorph.injective
          (hΨ_fix α _ (fun h₁ => F.hZfix_Dext h₁ h) _ hd Ψ hOut hIn).symm
        exact Set.disjoint_left.mp (F.hCA2_disj_Dext α h) ⟨p, rfl⟩ (heq ▸ hd))
      (fun α h => by
        obtain ⟨Ψ, hOut, hIn, -, hFr, -⟩ := hCA3_diffeo α
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hd; rw [hFr p] at hd
        have heq := Ψ.toHomeomorph.injective
          (hΨ_fix α _ (fun h₁ => F.hZfix_Δext h₁ h) _ hd Ψ hOut hIn).symm
        exact Set.disjoint_left.mp (F.hCA2_disj_Δext α h) ⟨p, rfl⟩ (heq ▸ hd))
      hCA3_basis hCA3_base hCA3_tr hCA3_finHits hCA3_injHits
      (fun α => (F.hCA2_finH α).subset fun h => hHit_imp α h)
      (fun h => (F.hCA2_finA h).subset fun α => hHit_imp α h)
  refine ⟨{ C_A4, hCA4_sub := fun α y hy => ?_, hCA4_core, hCA4_basis, hCA4_open_Z }⟩
  have hjump (h : H) (hh : (Set.range (F.C_A2 α).disc.framing ∩ F.O_SB h).Nonempty)
      (hyW : y ∈ step1HopRoom D rA h.1) : y ∈ step1HopRoom D (8 * rA + 3 * rB + 5) α.1.1 := by
    rcases hh with ⟨x, hx2, hxO⟩
    exact step1HopRoom_mono D (by omega) α.1.1
      (step1HopRoom_jump D (F.hCA2_sub α hx2) (F.hOSB_sub_hop h hxO) hyW)
  rcases hCA4_rng α hy with hy3 | hyU
  · rcases hCA3_rng α hy3 with hy2 | hyU3
    · exact step1HopRoom_mono D (by omega) α.1.1 (F.hCA2_sub α hy2)
    · rcases mem_iUnion₂.mp hyU3 with ⟨h, hh, hyO⟩
      exact hjump h hh ((F.hOSB_sub_hop h).trans (step1HopRoom_mono D hle h.1) hyO)
  · rcases mem_iUnion₂.mp hyU with ⟨h, hh3, hyW⟩
    exact hjump h (hHit_imp α h hh3) hyW

private structure L17_4ThinChildBOut {K' : Set M} {b_B : FramedDiskBoundary M K'}
    (G_B : SmoothModelGrope4D b_B 1) (A_cl Z_dual W_B Z_stage Z_Gk O_h : Set M) where
  G_thin : SmoothModelGrope4D b_B 1
  hBody_sub : SmoothModelGrope4D.bodyCarrier G_thin ⊆ G_B.stage.toThickened.thickening
  hBody_disj_A : Disjoint (SmoothModelGrope4D.bodyCarrier G_thin) A_cl
  hCaps_disj_A : Disjoint (SmoothModelGrope4D.capsCarrier G_thin) A_cl
  hCaps_sub_room : SmoothModelGrope4D.capsCarrier G_thin ⊆ W_B
  hCaps_disj_dual : Disjoint (SmoothModelGrope4D.capsCarrier G_thin) Z_dual
  hCaps_open_sub : SmoothModelGrope4D.openCapsCarrier G_thin ⊆
    SmoothModelGrope4D.capsCarrier G_B ∪ (O_h \ (Z_dual ∪ Z_stage ∪ Z_Gk))

omit [SecondCountableTopology M] in
private lemma l17_4_cap_range_sub {K' : Set M} {b : FramedDiskBoundary M K'} (C : SmoothCap4D b) :
    Set.range C.disc.framing ⊆
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪ Set.range b.map := by
  rintro _ ⟨p, rfl⟩
  by_cases hlt : ‖(p.1 : Euc2)‖ < 1
  · exact Or.inl ⟨p, mem_ball_zero_iff.mpr hlt, rfl⟩
  · have h1 : ‖(p.1 : Euc2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
    exact Or.inr ⟨⟨p, mem_sphere_zero_iff_norm.mpr h1⟩, (C.disc.agrees_boundary _).symm⟩

omit [SecondCountableTopology M] in
private lemma l17_4_thin_single_childB {K' : Set M} {b_B : FramedDiskBoundary M K'}
    (G_B : SmoothModelGrope4D b_B 1)
    {A_cl Z_dual W_B Z_stage Z_Gk O_h : Set M}
    (hAcl_cl : IsClosed A_cl) (hZdual_cl : IsClosed Z_dual)
    (hZstage_cl : IsClosed Z_stage) (hZGk_cl : IsClosed Z_Gk)
    (hOh_open : IsOpen O_h) (hOh_K : Disjoint O_h K')
    (hOh_sub_WB : O_h ⊆ W_B) (hSB_sub_Oh : G_B.stage.toThickened.thickening ⊆ O_h)
    (hGB_caps_WB : SmoothModelGrope4D.capsCarrier G_B ⊆ W_B)
    (hGB_disj_dual : Disjoint (SmoothModelGrope4D.carrier G_B) Z_dual)
    (hA_disj_core : Disjoint G_B.stage.toThickened.coreSurface A_cl)
    (hA_disj_bdy : Disjoint (Set.range b_B.map) A_cl)
    (hA_disj_basis : Disjoint A_cl (step1_surfaceBasisCoreSet G_B.stage))
    (hA_disj_Ccore : ∀ (l : Fin G_B.stage.toThickened.genus) (side : Bool),
      Disjoint (Set.range (if side then (G_B.childB l).disc.core else (G_B.childA l).disc.core)) A_cl)
    (hTor_disj_stage : ∀ l : Fin G_B.stage.toThickened.genus,
      Disjoint (G_B.stage.torusMap l '' modelPuncturedTorus4D) Z_stage)
    (hTor_disj_Gk : ∀ l : Fin G_B.stage.toThickened.genus,
      Disjoint (G_B.stage.torusMap l '' modelPuncturedTorus4D) Z_Gk) :
    Nonempty (L17_4ThinChildBOut G_B A_cl Z_dual W_B Z_stage Z_Gk O_h) := by
  classical
  let S_B := G_B.stage
  obtain ⟨δ_col, ρ_max, hδ0, hδ8, hρmax0, hρmax_half, hThinProp⟩ :=
    step1_thinNormal_disj_closed S_B A_cl hAcl_cl hA_disj_core hA_disj_bdy
  obtain ⟨hSthin_disj_A, h2ρ_disj_A⟩ := hThinProp ρ_max hρmax0 le_rfl
  have hρ_lt1 : ρ_max < 1 := by linarith only [hρmax_half]
  let S_thin : SmoothModelSurfaceStage4D b_B :=
    S_B.thinNormal ρ_max hρmax0 hρ_lt1.le
      (step1_collarFixedThinScalar δ_col ρ_max) (contDiff_step1_collarFixedThinScalar δ_col ρ_max)
      (fun u => (step1_collarFixedThinScalar_bounds hρ_lt1.le u).1)
      (fun u => (step1_collarFixedThinScalar_bounds hρ_lt1.le u).2)
      (step1_collarFixedThinScalar_bdy hδ0 (by linarith only [hδ8]))
      (step1_collarFixedThinScalar_seam S_B.genus_pos hδ0 hδ8)
  have hSthin_sub : S_thin.toThickened.thickening ⊆ S_B.toThickened.thickening :=
    S_B.thinNormal_thickening_subset ρ_max hρmax0 hρ_lt1.le _ _ _ _ _ _
  let V_clear : Set M := O_h \ (Z_dual ∪ Z_stage ∪ Z_Gk)
  have hVc_open : IsOpen V_clear := hOh_open.sdiff ((hZdual_cl.union hZstage_cl).union hZGk_cl)
  have hTor_sub_Vc (l : Fin S_B.toThickened.genus) : S_B.torusMap l '' modelPuncturedTorus4D ⊆ V_clear := by
    intro y hy
    have hySB : y ∈ S_B.toThickened.thickening := by
      rw [S_B.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨l, hy⟩)
    refine ⟨hSB_sub_Oh hySB, ?_⟩
    rintro ((hD | hSt) | hGk)
    · exact Set.disjoint_left.mp hGB_disj_dual
        (subset_union_left (by rw [step1_height1_bodyCarrier_eq_thickening]; exact hySB)) hD
    · exact Set.disjoint_left.mp (hTor_disj_stage l) hy hSt
    · exact Set.disjoint_left.mp (hTor_disj_Gk l) hy hGk
  have hExt_ex : ∀ (l : Fin S_B.toThickened.genus) (side : Bool),
      ∃ C_ext : SmoothCap4D (if side then S_thin.toThickened.basisB l else S_thin.toThickened.basisA l),
        Set.range C_ext.disc.framing ⊆
          (if side then Set.range (G_B.childB l).disc.framing else Set.range (G_B.childA l).disc.framing) ∪ V_clear ∧
        Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) S_thin.toThickened.thickening ∧
        Disjoint (Set.range C_ext.disc.framing) A_cl := by
    intro l side
    let C_old : SmoothCap4D (if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l) :=
      match side with | false => G_B.childA l | true => G_B.childB l
    have hCold_disj : Disjoint (C_old.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S_B.toThickened.thickening := by
      cases side
      · exact (G_B.child_openCaps_disj_body (Sum.inl l)).mono_right (subset_union_left.trans subset_union_left)
      · exact (G_B.child_openCaps_disj_body (Sum.inr l)).mono_right (subset_union_left.trans subset_union_left)
    obtain ⟨C_ext, hRng, hOpen, hDisjA⟩ :=
      step1_extendCap_to_thinNormal S_B l side hδ0 hδ8 hρmax0 hρmax_half C_old hCold_disj
        A_cl hAcl_cl (by have h := hA_disj_Ccore l side; cases side <;> exact h) (h2ρ_disj_A l)
        (hA_disj_basis.symm.mono_left (step1_thinCollarCore_subset_surfaceBasisCoreSet S_B l side hρmax0 hρ_lt1.le))
        V_clear hVc_open (hTor_sub_Vc l) (hOh_K.mono_left sdiff_subset)
    refine ⟨C_ext, fun y hy => ?_, hOpen, hDisjA⟩
    rcases hRng hy with (hC | hCol) | hV
    · left; cases side <;> exact hC
    · right; rcases hCol with ⟨_, ⟨z, ⟨hlo, hhi, hw⟩, rfl⟩, rfl⟩
      exact hTor_sub_Vc l ⟨_, thinCollarModel4D_mem_torus hρmax0 hρ_lt1 side hlo hhi hw, rfl⟩
    · exact Or.inr hV
  choose C_ext hExt_rng hExt_open hExt_disjA using hExt_ex
  let G_thin : SmoothModelGrope4D b_B 1 :=
    { stage := S_thin
      childA := fun l => C_ext l false
      childB := fun l => C_ext l true
      childA_inter_stage := fun l => Set.inter_eq_left.mpr (S_thin.toThickened.basisA_subset l)
      childB_inter_stage := fun l => Set.inter_eq_left.mpr (S_thin.toThickened.basisB_subset l)
      child_body_pw := S_thin.toThickened.basis_pairwiseDisjoint
      child_openCaps_disj_body := fun x => by
        have hBeq : S_thin.toThickened.thickening ∪
            (⋃ l : Fin S_B.toThickened.genus, Set.range (S_thin.toThickened.basisA l).map) ∪
            (⋃ l : Fin S_B.toThickened.genus, Set.range (S_thin.toThickened.basisB l).map) =
            S_thin.toThickened.thickening :=
          Subset.antisymm (union_subset (union_subset Subset.rfl
            (iUnion_subset fun l => S_thin.toThickened.basisA_subset l))
            (iUnion_subset fun l => S_thin.toThickened.basisB_subset l))
            (subset_union_left.trans subset_union_left)
        change Disjoint _ (S_thin.toThickened.thickening ∪
          (⋃ l : Fin S_B.toThickened.genus, Set.range (S_thin.toThickened.basisA l).map) ∪
          (⋃ l : Fin S_B.toThickened.genus, Set.range (S_thin.toThickened.basisB l).map))
        rw [hBeq]
        cases x with | inl l => exact hExt_open l false | inr l => exact hExt_open l true }
  have hBody_eq := step1_height1_bodyCarrier_eq_thickening G_thin
  have hCaps_sub_union : SmoothModelGrope4D.capsCarrier G_thin ⊆ SmoothModelGrope4D.capsCarrier G_B ∪ V_clear := by
    rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨l, hl⟩
      exact (hExt_rng l false hl).elim (fun hC => Or.inl (Or.inl (mem_iUnion.mpr ⟨l, hC⟩))) Or.inr
    · rcases mem_iUnion.mp hB with ⟨l, hl⟩
      exact (hExt_rng l true hl).elim (fun hC => Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hC⟩))) Or.inr
  exact ⟨{
    G_thin := G_thin
    hBody_sub := hBody_eq ▸ hSthin_sub
    hBody_disj_A := hBody_eq ▸ hSthin_disj_A
    hCaps_disj_A := Disjoint.union_left
      (disjoint_iUnion_left.mpr fun l => hExt_disjA l false)
      (disjoint_iUnion_left.mpr fun l => hExt_disjA l true)
    hCaps_sub_room := hCaps_sub_union.trans (union_subset hGB_caps_WB (sdiff_subset.trans hOh_sub_WB))
    hCaps_disj_dual := Disjoint.mono_left hCaps_sub_union (Disjoint.union_left
      (hGB_disj_dual.mono_left subset_union_right)
      (Set.disjoint_left.mpr fun _ hy hD => hy.2 (Or.inl (Or.inl hD))))
    hCaps_open_sub := fun _ hy => hCaps_sub_union (by
      rcases hy with hA | hB
      · rcases mem_iUnion.mp hA with ⟨l, p, -, rfl⟩; exact Or.inl (mem_iUnion.mpr ⟨l, p, rfl⟩)
      · rcases mem_iUnion.mp hB with ⟨l, p, -, rfl⟩; exact Or.inr (mem_iUnion.mpr ⟨l, p, rfl⟩)) }⟩

/-- **FULL UNCONDITIONAL BKKPR LEMMA 17.4 (`step1A_lemma17_4_uncond`)**:
discharges the combined `Sub2 + Align/Tube + Sub3` cap-separation stage of `P1BDirectV2Step1Sub1_Raise2To7`
for ANY height `a + 1`, ANY `flipped : Bool`, and ANY hop budgets `rB ≤ rA` satisfying
`2 * (8 * rA + 3 * rB + 5) + 1 ≤ 25_000_000_000`!
Notice `rB + 2 * rA + 1 ≤ 8 * rA + 3 * rB + 5`, feeding directly into `Sub4` (BKKPR Lemma 17.5). -/
theorem step1A_lemma17_4_uncond
    {D : P1BDirectPreparedData ε P OG}
    {a : ℕ} {flipped : Bool} {rA rB : ℕ}
    (hle : rB ≤ rA)
    (hbd : 2 * (8 * rA + 3 * rB + 5) + 1 ≤ 25_000_000_000)
    (F_in : Step1ABipGropeFamily D (a + 1) 1 flipped rA rB) :
    Nonempty (Step1ASepAsymFamily D a flipped (8 * rA + 3 * rB + 5) (rB + 2 * rA + 1)) := by
  classical
  obtain ⟨F⟩ := step1A_sub2_l17_4_prepExact hle hbd F_in
  obtain ⟨tub⟩ := l17_4_alignAndTube_exact hle F
  let H := Σ k : OG.κ, Fin (F.G_std k).stage.toThickened.genus
  let A_idx := Σ h : H, SmoothModelGrope4D.LeafIdx (F.G_kept h)
  let rA' : ℕ := 8 * rA + 3 * rB + 5
  let rB1 : ℕ := rB + 2 * rA + 1
  let Z_stage : Set M := ⋃ k : OG.κ, (F.G_std k).stage.toThickened.thickening
  let Z_dual : Set M := step1DualUnion D
  let Z_Gk : Set M := ⋃ h : H, SmoothModelGrope4D.bodyCarrier (F.G_kept h)
  let A_cl : Set M := ⋃ α : A_idx, Set.range (tub.C_A4 α).disc.framing
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace StandardHandle := inferInstance
  have hZdual_cl : IsClosed Z_dual := step1A_sub2_isClosed_dualUnion D
  have hLF_rA' : LocallyFinite (step1HopRoom D rA') := step1HopRoom_locallyFinite_25B D hbd
  have hLF_rA : LocallyFinite (step1HopRoom D rA) := step1HopRoom_locallyFinite_25B D (by omega)
  have hZGk_cl : IsClosed Z_Gk := by
    have heq : Z_Gk = ⋃ k : OG.κ, ⋃ j : Fin (F.G_std k).stage.toThickened.genus,
        SmoothModelGrope4D.bodyCarrier (F.G_kept ⟨k, j⟩) := by ext y; simp [Z_Gk, H]
    rw [heq]
    exact (hLF_rA.subset fun k => iUnion_subset fun j => F.hGk_sub_hop ⟨k, j⟩).isClosed_iUnion
      fun k => (isCompact_iUnion fun j => SmoothModelGrope4D.isCompact_bodyCarrier (F.G_kept ⟨k, j⟩)).isClosed
  have hAcl_cl : IsClosed A_cl := by
    have heq : A_cl = ⋃ k : OG.κ, ⋃ j : Fin (F.G_std k).stage.toThickened.genus,
        ⋃ ℓ : SmoothModelGrope4D.LeafIdx (F.G_kept ⟨k, j⟩),
          Set.range (tub.C_A4 ⟨⟨k, j⟩, ℓ⟩).disc.framing := by ext y; simp [A_cl, A_idx, H]
    rw [heq]
    refine (hLF_rA'.subset fun k => iUnion_subset fun j => iUnion_subset fun ℓ =>
      tub.hCA4_sub ⟨⟨k, j⟩, ℓ⟩).isClosed_iUnion fun k => (isCompact_iUnion fun j => ?_).isClosed
    have : Finite (SmoothModelGrope4D.LeafIdx (F.G_kept ⟨k, j⟩)) := SmoothModelGrope4D.finite_leafIdx _
    exact isCompact_iUnion fun ℓ => isCompact_range (tub.C_A4 ⟨⟨k, j⟩, ℓ⟩).disc.framing.continuous
  have hDisj_SB_childA (h₁ h₂ : H) :
      Disjoint ((F.G_std h₁.1).childB h₁.2).stage.toThickened.thickening
        (SmoothModelGrope4D.bodyCarrier ((F.G_std h₂.1).childA h₂.2)) := by
    by_cases hk : h₁.1 = h₂.1
    · rcases h₁ with ⟨k₁, j₁⟩; rcases h₂ with ⟨k₂, j₂⟩; dsimp only at hk; subst hk
      have hpw : Disjoint (SmoothModelGrope4D.bodyCarrier ((F.G_std k₁).childB j₁))
          (SmoothModelGrope4D.bodyCarrier ((F.G_std k₁).childA j₂)) :=
        (F.G_std k₁).child_body_pw (show (Sum.inr j₁ : Fin _ ⊕ Fin _) ≠ Sum.inl j₂ from Sum.inr_ne_inl)
      rwa [step1_height1_bodyCarrier_eq_thickening] at hpw
    · exact (F.body_pw hk).mono
        (fun _ hx => subset_union_right (mem_iUnion.mpr ⟨h₁.2, by rw [step1_height1_bodyCarrier_eq_thickening]; exact hx⟩))
        (fun _ hx => subset_union_left (subset_union_right (mem_iUnion.mpr ⟨h₂.2, hx⟩)))
  have hThinB_ex : ∀ h : H,
      Nonempty (L17_4ThinChildBOut ((F.G_std h.1).childB h.2) A_cl Z_dual
        (step1HopRoom D rB1 h.1) Z_stage Z_Gk (F.O_SB h)) := fun h =>
    l17_4_thin_single_childB ((F.G_std h.1).childB h.2) hAcl_cl hZdual_cl F.hZstage_cl hZGk_cl
      (F.hOSB_open h) (F.hOSB_K h)
      ((F.hOSB_sub_hop h).trans (step1HopRoom_mono D (by omega) h.1))
      (F.hOSB_th h) (subset_union_right.trans (F.hChildB_sub_hop h)) (F.hDual_B h).symm
      (disjoint_iUnion_right.mpr fun α => (tub.hCA4_core α h).symm)
      (disjoint_iUnion_right.mpr fun α => Set.disjoint_left.mpr fun y hyB hyC =>
        (l17_4_cap_range_sub (tub.C_A4 α) hyC).elim
          (fun hyO => Set.disjoint_left.mp (tub.hCA4_open_Z α) hyO
            (Or.inr (mem_iUnion.mpr ⟨h.1, (F.G_std h.1).stage.toThickened.basisB_subset h.2 hyB⟩)))
          (fun hyBd => Set.disjoint_left.mp (F.hCA2_bdy_disj_SB α h) hyBd
            (((F.G_std h.1).childB h.2).stage.toThickened.bdry_subset hyB)))
      (disjoint_iUnion_left.mpr fun α => tub.hCA4_basis α h)
      (fun l side => disjoint_iUnion_right.mpr fun α => Set.disjoint_left.mpr fun y hyCore hyC => by
        rcases l17_4_cap_range_sub (tub.C_A4 α) hyC with hyO | hyBd
        · refine Set.disjoint_left.mp (tub.hCA4_open_Z α) hyO (Or.inl (F.hZforb_CBcore h l ?_))
          cases side
          · exact Or.inl hyCore
          · exact Or.inr hyCore
        · have hyA : y ∈ SmoothModelGrope4D.bodyCarrier ((F.G_std α.1.1).childA α.1.2) :=
            F.hGk_body_sub α.1 (SmoothModelGrope4D.leafBdy_subset_bodyCarrier (F.G_kept α.1) α.2 hyBd)
          have hyB_body : y ∈ (F.G_std α.1.1).bodyCarrier :=
            subset_union_left (subset_union_right (mem_iUnion.mpr ⟨α.1.2, hyA⟩))
          cases side
          · have hyFr := (((F.G_std h.1).childB h.2).childA l).disc.range_core_subset hyCore
            rcases l17_4_cap_range_sub (((F.G_std h.1).childB h.2).childA l) hyFr with hO | hB
            · exact Set.disjoint_left.mp (F.hOpenCapsB h.1 α.1.1)
                (mem_iUnion.mpr ⟨h.2, Or.inl (mem_iUnion.mpr ⟨l, hO⟩)⟩) hyB_body
            · exact Set.disjoint_left.mp (hDisj_SB_childA h α.1)
                (((F.G_std h.1).childB h.2).stage.toThickened.basisA_subset l hB) hyA
          · have hyFr := (((F.G_std h.1).childB h.2).childB l).disc.range_core_subset hyCore
            rcases l17_4_cap_range_sub (((F.G_std h.1).childB h.2).childB l) hyFr with hO | hB
            · exact Set.disjoint_left.mp (F.hOpenCapsB h.1 α.1.1)
                (mem_iUnion.mpr ⟨h.2, Or.inr (mem_iUnion.mpr ⟨l, hO⟩)⟩) hyB_body
            · exact Set.disjoint_left.mp (hDisj_SB_childA h α.1)
                (((F.G_std h.1).childB h.2).stage.toThickened.basisB_subset l hB) hyA)
      (fun l => disjoint_iUnion_right.mpr fun k₂ => Set.disjoint_left.mpr fun y hyT hyS => by
        have hySB : y ∈ ((F.G_std h.1).childB h.2).stage.toThickened.thickening := by
          rw [((F.G_std h.1).childB h.2).stage.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨l, hyT⟩)
        by_cases hk : h.1 = k₂
        · subst hk
          have hm : y ∈ SmoothModelGrope4D.bodyCarrier ((F.G_std h.1).childB h.2) ∩
              (F.G_std h.1).stage.toThickened.thickening :=
            ⟨by rw [step1_height1_bodyCarrier_eq_thickening]; exact hySB, hyS⟩
          rw [(F.G_std h.1).childB_inter_stage h.2] at hm
          exact Set.disjoint_left.mp (torusMap_disjoint_bdy ((F.G_std h.1).childB h.2).stage l) hyT hm
        · exact Set.disjoint_left.mp (F.body_pw hk)
            (subset_union_right (mem_iUnion.mpr ⟨h.2, by rw [step1_height1_bodyCarrier_eq_thickening]; exact hySB⟩))
            (subset_union_left (subset_union_left hyS)))
      (fun l => disjoint_iUnion_right.mpr fun h₂ =>
        (hDisj_SB_childA h h₂).mono
          (fun _ hy => by rw [((F.G_std h.1).childB h.2).stage.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨l, hy⟩))
          (F.hGk_body_sub h₂))
  obtain ⟨ThinB⟩ : Nonempty (∀ h : H,
      L17_4ThinChildBOut ((F.G_std h.1).childB h.2) A_cl Z_dual
        (step1HopRoom D rB1 h.1) Z_stage Z_Gk (F.O_SB h)) :=
    ⟨fun h => Classical.choice (hThinB_ex h)⟩
  let repA (h : H) := (F.G_kept h).replaceLeaves (fun ℓ => tub.C_A4 ⟨h, ℓ⟩)
    (fun ℓ => (tub.hCA4_open_Z ⟨h, ℓ⟩).mono_right ((F.hZforb_Gk h).trans subset_union_left))
  have hRepBody (h : H) :
      SmoothModelGrope4D.bodyCarrier (repA h).1 ⊆
        SmoothModelGrope4D.bodyCarrier ((F.G_std h.1).childA h.2) := by
    rw [(repA h).2.1]; exact F.hGk_body_sub h
  have hThinBody (h : H) :
      SmoothModelGrope4D.bodyCarrier (ThinB h).G_thin ⊆
        SmoothModelGrope4D.bodyCarrier ((F.G_std h.1).childB h.2) :=
    (ThinB h).hBody_sub.trans (le_of_eq (step1_height1_bodyCarrier_eq_thickening _).symm)
  have hBody_sub_std (k : OG.κ) :
      ((F.G_std k).stage.toThickened.thickening ∪
        (⋃ j, SmoothModelGrope4D.bodyCarrier (repA ⟨k, j⟩).1) ∪
        (⋃ j, SmoothModelGrope4D.bodyCarrier (ThinB ⟨k, j⟩).G_thin)) ⊆ (F.G_std k).bodyCarrier :=
    union_subset (union_subset (subset_union_left.trans subset_union_left)
      (iUnion_subset fun j _ hx => subset_union_left (subset_union_right (mem_iUnion.mpr ⟨j, hRepBody ⟨k, j⟩ hx⟩))))
      (iUnion_subset fun j _ hx => subset_union_right (mem_iUnion.mpr ⟨j, hThinBody ⟨k, j⟩ hx⟩))
  have hOpenA_disj_new (k₁ k₂ : OG.κ) (j : Fin (F.G_std k₁).stage.toThickened.genus) :
      Disjoint (SmoothModelGrope4D.openCapsCarrier (repA ⟨k₁, j⟩).1)
        ((F.G_std k₂).stage.toThickened.thickening ∪
          (⋃ j₂, SmoothModelGrope4D.bodyCarrier (repA ⟨k₂, j₂⟩).1) ∪
          (⋃ j₂, SmoothModelGrope4D.bodyCarrier (ThinB ⟨k₂, j₂⟩).G_thin)) := by
    rw [(repA ⟨k₁, j⟩).2.2.2]
    refine disjoint_iUnion_left.mpr fun ℓ => Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
    · exact (tub.hCA4_open_Z ⟨⟨k₁, j⟩, ℓ⟩).mono_right (fun _ hx => Or.inr (mem_iUnion.mpr ⟨k₂, hx⟩))
    · exact disjoint_iUnion_right.mpr fun j₂ =>
        (tub.hCA4_open_Z ⟨⟨k₁, j⟩, ℓ⟩).mono_right
          (((repA ⟨k₂, j₂⟩).2.1 ▸ F.hZforb_Gk ⟨k₂, j₂⟩).trans subset_union_left)
    · exact disjoint_iUnion_right.mpr fun j₂ =>
        ((ThinB ⟨k₂, j₂⟩).hBody_disj_A.symm).mono_left
          ((image_subset_range _ _).trans (subset_iUnion_of_subset ⟨⟨k₁, j⟩, ℓ⟩ Subset.rfl))
  have hOpenB_disj_new (k₁ k₂ : OG.κ) (j : Fin (F.G_std k₁).stage.toThickened.genus) :
      Disjoint (SmoothModelGrope4D.openCapsCarrier (ThinB ⟨k₁, j⟩).G_thin)
        ((F.G_std k₂).stage.toThickened.thickening ∪
          (⋃ j₂, SmoothModelGrope4D.bodyCarrier (repA ⟨k₂, j₂⟩).1) ∪
          (⋃ j₂, SmoothModelGrope4D.bodyCarrier (ThinB ⟨k₂, j₂⟩).G_thin)) := by
    refine Set.disjoint_left.mpr fun y hyO hyB => ?_
    by_cases hOwn : y ∈ SmoothModelGrope4D.bodyCarrier (ThinB ⟨k₁, j⟩).G_thin
    · rcases hyO with hA | hB
      · rcases mem_iUnion.mp hA with ⟨l, hl⟩
        exact Set.disjoint_left.mp ((ThinB ⟨k₁, j⟩).G_thin.child_openCaps_disj_body (Sum.inl l)) hl hOwn
      · rcases mem_iUnion.mp hB with ⟨l, hl⟩
        exact Set.disjoint_left.mp ((ThinB ⟨k₁, j⟩).G_thin.child_openCaps_disj_body (Sum.inr l)) hl hOwn
    · rcases (ThinB ⟨k₁, j⟩).hCaps_open_sub hyO with hyOld | ⟨hyOh, hyNot⟩
      · have hOld_split : y ∈ (F.G_std k₁).openCapsBCarrier ∨
            y ∈ ⋃ l, ((F.G_std k₁).childB j).stage.torusMap l '' modelPuncturedTorus4D := by
          rcases hyOld with hA | hB
          · rcases mem_iUnion.mp hA with ⟨l, hl⟩
            exact (l17_4_cap_range_sub (((F.G_std k₁).childB j).childA l) hl).elim
              (fun hO => Or.inl (mem_iUnion.mpr ⟨j, Or.inl (mem_iUnion.mpr ⟨l, hO⟩)⟩))
              (fun hBd => Or.inr (mem_iUnion.mpr ⟨l, (((F.G_std k₁).childB j).stage.basisA_subset_bdry l hBd).1⟩))
          · rcases mem_iUnion.mp hB with ⟨l, hl⟩
            exact (l17_4_cap_range_sub (((F.G_std k₁).childB j).childB l) hl).elim
              (fun hO => Or.inl (mem_iUnion.mpr ⟨j, Or.inr (mem_iUnion.mpr ⟨l, hO⟩)⟩))
              (fun hBd => Or.inr (mem_iUnion.mpr ⟨l, (((F.G_std k₁).childB j).stage.basisB_subset_bdry l hBd).1⟩))
        rcases hOld_split with hOp | hTor
        · exact Set.disjoint_left.mp (F.hOpenCapsB k₁ k₂) hOp (hBody_sub_std k₂ hyB)
        · rcases mem_iUnion.mp hTor with ⟨l, hl⟩
          have hySB1 : y ∈ ((F.G_std k₁).childB j).stage.toThickened.thickening := by
            rw [((F.G_std k₁).childB j).stage.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨l, hl⟩)
          rcases hyB with (hS | hA) | hB
          · by_cases hk : k₁ = k₂
            · subst hk
              have hm : y ∈ SmoothModelGrope4D.bodyCarrier ((F.G_std k₁).childB j) ∩
                  (F.G_std k₁).stage.toThickened.thickening :=
                ⟨by rw [step1_height1_bodyCarrier_eq_thickening]; exact hySB1, hS⟩
              rw [(F.G_std k₁).childB_inter_stage j] at hm
              exact Set.disjoint_left.mp (torusMap_disjoint_bdy ((F.G_std k₁).childB j).stage l) hl hm
            · exact Set.disjoint_left.mp (F.body_pw hk)
                (subset_union_right (mem_iUnion.mpr ⟨j, by rw [step1_height1_bodyCarrier_eq_thickening]; exact hySB1⟩))
                (subset_union_left (subset_union_left hS))
          · rcases mem_iUnion.mp hA with ⟨j₂, hj₂⟩
            exact Set.disjoint_left.mp (hDisj_SB_childA ⟨k₁, j⟩ ⟨k₂, j₂⟩) hySB1 (hRepBody ⟨k₂, j₂⟩ hj₂)
          · rcases mem_iUnion.mp hB with ⟨j₂, hj₂⟩
            have hne : (⟨k₁, j⟩ : H) ≠ ⟨k₂, j₂⟩ := fun heq => by cases heq; exact hOwn hj₂
            exact Set.disjoint_left.mp (F.hOSB_pw hne) (F.hOSB_th ⟨k₁, j⟩ hySB1)
              (F.hOSB_th ⟨k₂, j₂⟩ ((ThinB ⟨k₂, j₂⟩).hBody_sub hj₂))
      · rcases hyB with (hS | hA) | hB
        · exact hyNot (Or.inl (Or.inr (mem_iUnion.mpr ⟨k₂, hS⟩)))
        · rcases mem_iUnion.mp hA with ⟨j₂, hj₂⟩
          rw [(repA ⟨k₂, j₂⟩).2.1] at hj₂
          exact hyNot (Or.inr (mem_iUnion.mpr ⟨⟨k₂, j₂⟩, hj₂⟩))
        · rcases mem_iUnion.mp hB with ⟨j₂, hj₂⟩
          have hne : (⟨k₁, j⟩ : H) ≠ ⟨k₂, j₂⟩ := fun heq => by cases heq; exact hOwn hj₂
          exact Set.disjoint_left.mp (F.hOSB_pw hne) hyOh
            (F.hOSB_th ⟨k₂, j₂⟩ ((ThinB ⟨k₂, j₂⟩).hBody_sub hj₂))
  let G' (k : OG.κ) : SmoothModelAsymGrope4D (OG.b_W k) (a + 1) 1 :=
    { stage := (F.G_std k).stage
      childA := fun j => (repA ⟨k, j⟩).1
      childB := fun j => (ThinB ⟨k, j⟩).G_thin
      childA_inter_stage := fun j => Subset.antisymm
        ((inter_subset_inter_left _ (hRepBody ⟨k, j⟩)).trans ((F.G_std k).childA_inter_stage j).le)
        (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier _) ((F.G_std k).stage.toThickened.basisA_subset j))
      childB_inter_stage := fun j => Subset.antisymm
        ((inter_subset_inter_left _ (hThinBody ⟨k, j⟩)).trans ((F.G_std k).childB_inter_stage j).le)
        (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier _) ((F.G_std k).stage.toThickened.basisB_subset j))
      child_body_pw := fun x y hxy => by
        have h0 := (F.G_std k).child_body_pw hxy
        cases x <;> cases y <;> simp only [Sum.elim_inl, Sum.elim_inr] at h0 ⊢
        · exact h0.mono (hRepBody ⟨k, _⟩) (hRepBody ⟨k, _⟩)
        · exact h0.mono (hRepBody ⟨k, _⟩) (hThinBody ⟨k, _⟩)
        · exact h0.mono (hThinBody ⟨k, _⟩) (hRepBody ⟨k, _⟩)
        · exact h0.mono (hThinBody ⟨k, _⟩) (hThinBody ⟨k, _⟩)
      child_openCaps_disj_body := fun x => by
        cases x with
        | inl j => exact hOpenA_disj_new k k j
        | inr j => exact hOpenB_disj_new k k j }
  refine ⟨{
    G := G'
    stage_eq := F.stage_eq
    body_pw := fun k₁ k₂ hne => (F.body_pw hne).mono (hBody_sub_std k₁) (hBody_sub_std k₂)
    openCaps_disj_body := fun k₁ k₂ => Disjoint.union_left
      (disjoint_iUnion_left.mpr fun j => hOpenA_disj_new k₁ k₂ j)
      (disjoint_iUnion_left.mpr fun j => hOpenB_disj_new k₁ k₂ j)
    dual_higherA_clear := fun k j => Disjoint.union_right
      (by
        change Disjoint (step1DualUnion D) (SmoothModelGrope4D.bodyCarrier (repA ⟨k, j⟩).1)
        rw [(repA ⟨k, j⟩).2.1]; exact F.hDual_Gk ⟨k, j⟩)
      (by
        change Disjoint (step1DualUnion D) (SmoothModelGrope4D.capsCarrier (repA ⟨k, j⟩).1)
        rw [(repA ⟨k, j⟩).2.2.1]
        refine disjoint_iUnion_right.mpr fun ℓ => Set.disjoint_left.mpr fun y hyD hyC =>
          (l17_4_cap_range_sub (tub.C_A4 ⟨⟨k, j⟩, ℓ⟩) hyC).elim
            (fun hO => Set.disjoint_left.mp (tub.hCA4_open_Z ⟨⟨k, j⟩, ℓ⟩) hO (Or.inl (F.hZforb_dual hyD)))
            (fun hBd => Set.disjoint_left.mp (F.hDual_Gk ⟨k, j⟩) hyD
              (SmoothModelGrope4D.leafBdy_subset_bodyCarrier (F.G_kept ⟨k, j⟩) ℓ hBd)))
    dual_higherB_clear := fun k j => Disjoint.union_right
      ((F.hDual_B ⟨k, j⟩).mono_right ((hThinBody ⟨k, j⟩).trans subset_union_left))
      (ThinB ⟨k, j⟩).hCaps_disj_dual.symm
    childA_sub := fun k j => union_subset
      (by
        change SmoothModelGrope4D.bodyCarrier (repA ⟨k, j⟩).1 ⊆ _
        rw [(repA ⟨k, j⟩).2.1]; exact (F.hGk_sub_hop ⟨k, j⟩).trans (step1HopRoom_mono D (by omega) k))
      (by
        change SmoothModelGrope4D.capsCarrier (repA ⟨k, j⟩).1 ⊆ _
        rw [(repA ⟨k, j⟩).2.2.1]; exact iUnion_subset fun ℓ => tub.hCA4_sub ⟨⟨k, j⟩, ℓ⟩)
    childB_sub := fun k j => union_subset
      ((hThinBody ⟨k, j⟩).trans (subset_union_left.trans (F.hChildB_sub_hop ⟨k, j⟩)))
      (ThinB ⟨k, j⟩).hCaps_sub_room
    capsA_disj_capsB := fun k₁ k₂ =>
      disjoint_iUnion_left.mpr fun j₁ => disjoint_iUnion_right.mpr fun j₂ => by
        change Disjoint (SmoothModelGrope4D.capsCarrier (repA ⟨k₁, j₁⟩).1)
          (SmoothModelGrope4D.capsCarrier (ThinB ⟨k₂, j₂⟩).G_thin)
        rw [(repA ⟨k₁, j₁⟩).2.2.1]
        exact (ThinB ⟨k₂, j₂⟩).hCaps_disj_A.symm.mono_left
          (iUnion_subset fun ℓ => subset_iUnion_of_subset ⟨⟨k₁, j₁⟩, ℓ⟩ Subset.rfl) }⟩

end Lemma17_4Close

#print axioms step1A_lemma17_4_uncond

end Poincare4DModern.Core
