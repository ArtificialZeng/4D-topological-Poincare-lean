import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Depth1ExtFam4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_SymPushOff_Grope4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_CapPushOff4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_L17_4_BaseAlign4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_L17_4_BaseTubeCaps4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_ThinCollar4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Prop. 18.1 Engine 02A: Local Single-Grope BKKPR Lemma 17.4
(`OAI_SwarmP1BDirect_Step3_UniEng_P181_02A_LocalL1744D`)

Proves **`p1bStep3_uniEng_local_lemma17_4`**:
Given ANY single asymmetric grope `G : SmoothModelAsymGrope4D b (a + 1) 1` inside an open set
`U_open` (`IsOpen U_open`, `Disjoint U_open K`, `G.bodyCarrier \ Set.range b.map ⊆ U_open`,
`G.openCapsACarrier ∪ G.openCapsBCarrier ⊆ U_open`), runs the complete BKKPR Lemma 17.4 pipeline
strictly inside `U_open` (ZERO hop expansion, ZERO `P1BDirectPreparedData` dependency!):
1. `step1_standardize_asymGrope_family` (`κ := Unit`, `W := fun _ => U_open`),
2. `step1_prepare_exterior_family` (`Z_avoid := ∅`) → `(G_kept, T_ext, D_ext)`,
3. `step1_multiGrope_contract_and_pushOff` contracting `T_ext → Δ_ext` while pushing all A-caps
   and B-caps off `Δ_ext`,
4. `step1_countable_tripleFree_caps` + `step1_countable_push_A_off_B` + `step1_countable_tripleFree_caps`,
5. `step1_caps_align_transverse_to_SB_family` + `step1_l17_4_tube_aligned_caps_off_bases`,
6. `step1_thinNormal_disj_closed` + `step1_extendCap_to_thinNormal` + `SmoothModelGrope4D.replaceLeaves`,
returning a separated `G' : SmoothModelAsymGrope4D b (a + 1) 1` with:
- `G'.stage = G.stage`,
- `G'.bodyCarrier \ Set.range b.map ⊆ U_open`,
- `G'.openCapsACarrier ∪ G'.openCapsBCarrier ⊆ U_open`,
- `Disjoint G'.capsACarrier G'.capsBCarrier`!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

section LocalLemma174

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma uniEng_cap_range_sub {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) :
    Set.range C.disc.framing ⊆
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪ Set.range b.map := by
  rintro _ ⟨p, rfl⟩
  by_cases hlt : ‖(p.1 : Euc2)‖ < 1
  · exact Or.inl ⟨p, mem_ball_zero_iff.mpr hlt, rfl⟩
  · have h1 : ‖(p.1 : Euc2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
    exact Or.inr ⟨⟨p, mem_sphere_zero_iff_norm.mpr h1⟩, (C.disc.agrees_boundary _).symm⟩

private lemma uniEng_modelPuncturedTorusCore_sub_coreSurface
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (l : Fin S.toThickened.genus) :
    S.torusMap l '' modelPuncturedTorusCore ⊆ S.toThickened.coreSurface := by
  intro y hy
  rw [S.coreSurface_eq]
  exact Or.inr (mem_iUnion.mpr ⟨l, hy⟩)

private lemma uniEng_modelPuncturedTorus4DInt_sub_torus
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (l : Fin S.toThickened.genus) :
    S.torusMap l '' modelPuncturedTorus4DInt ⊆ S.torusMap l '' modelPuncturedTorus4D := by
  rintro _ ⟨w, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpt, _⟩, rfl⟩, rfl⟩
  exact ⟨torusThickMap θ.1 φ.1 v.1, ⟨((θ, φ), v), ⟨show (1 / 16 : ℝ) ≤ _ from le_of_lt hpt, trivial⟩, rfl⟩, rfl⟩

private lemma uniEng_cast_collarA {K : Set M} {b : FramedDiskBoundary M K} {a c : ℕ}
    {G₁ : SmoothModelAsymGrope4D b (a + 1) c} {S₀ : SmoothModelSurfaceStage4D b}
    (hS : G₁.stage = S₀) (j : Fin G₁.stage.toThickened.genus) (z w : Euc4)
    (h : (G₁.childA (hS.symm ▸ (Equiv.cast (congrArg (fun S => Fin S.toThickened.genus) hS) j))).stage.baseMap z =
      S₀.torusMap (Equiv.cast (congrArg (fun S => Fin S.toThickened.genus) hS) j) w) :
    (G₁.childA j).stage.baseMap z = G₁.stage.torusMap j w := by
  cases hS; exact h

private lemma uniEng_cast_collarB {K : Set M} {b : FramedDiskBoundary M K} {a c : ℕ}
    {G₁ : SmoothModelAsymGrope4D b a (c + 1)} {S₀ : SmoothModelSurfaceStage4D b}
    (hS : G₁.stage = S₀) (j : Fin G₁.stage.toThickened.genus) (z w : Euc4)
    (h : (G₁.childB (hS.symm ▸ (Equiv.cast (congrArg (fun S => Fin S.toThickened.genus) hS) j))).stage.baseMap z =
      S₀.torusMap (Equiv.cast (congrArg (fun S => Fin S.toThickened.genus) hS) j) w) :
    (G₁.childB j).stage.baseMap z = G₁.stage.torusMap j w := by
  cases hS; exact h

private lemma uniEng_modelPuncturedTorus4D_sub_thickening
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (l : Fin S.toThickened.genus) :
    S.torusMap l '' modelPuncturedTorus4D ⊆ S.toThickened.thickening := by
  intro y hy; rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨l, hy⟩)

/-- Local helper: normal-thins a single Stage-2 height-1 child `G_B` avoiding closed `A_cl`
and extends its caps across the thin collar inside `O_h \ (Z_stage ∪ Z_Gk)`. -/
private theorem uniEng_local_thin_childB {K : Set M} {b_B : FramedDiskBoundary M K}
    (G_B : SmoothModelGrope4D b_B 1)
    {A_cl Z_stage Z_Gk O_h U_open : Set M}
    (hAcl_cl : IsClosed A_cl) (hZstage_cl : IsClosed Z_stage) (hZGk_cl : IsClosed Z_Gk)
    (hOh_open : IsOpen O_h) (hOh_K : Disjoint O_h K)
    (hOh_sub_U : O_h ⊆ U_open) (hSB_sub_Oh : G_B.stage.toThickened.thickening ⊆ O_h)
    (hGB_caps_U : SmoothModelGrope4D.capsCarrier G_B ⊆ U_open)
    (hA_disj_core : Disjoint G_B.stage.toThickened.coreSurface A_cl)
    (hA_disj_bdy : Disjoint (Set.range b_B.map) A_cl)
    (hA_disj_basis : Disjoint A_cl (step1_surfaceBasisCoreSet G_B.stage))
    (hA_disj_Ccore : ∀ (l : Fin G_B.stage.toThickened.genus) (side : Bool),
      Disjoint (Set.range (if side then (G_B.childB l).disc.core else (G_B.childA l).disc.core)) A_cl)
    (hTor_disj_stage : ∀ l : Fin G_B.stage.toThickened.genus,
      Disjoint (G_B.stage.torusMap l '' modelPuncturedTorus4D) Z_stage)
    (hTor_disj_Gk : ∀ l : Fin G_B.stage.toThickened.genus,
      Disjoint (G_B.stage.torusMap l '' modelPuncturedTorus4D) Z_Gk) :
    ∃ G_thin : SmoothModelGrope4D b_B 1,
      SmoothModelGrope4D.bodyCarrier G_thin ⊆ G_B.stage.toThickened.thickening ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier G_thin) A_cl ∧
      Disjoint (SmoothModelGrope4D.capsCarrier G_thin) A_cl ∧
      SmoothModelGrope4D.capsCarrier G_thin ⊆ U_open ∧
      SmoothModelGrope4D.openCapsCarrier G_thin ⊆
        SmoothModelGrope4D.capsCarrier G_B ∪ (O_h \ (Z_stage ∪ Z_Gk)) := by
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
  let V_clear : Set M := O_h \ (Z_stage ∪ Z_Gk)
  have hVc_open : IsOpen V_clear := hOh_open.sdiff (hZstage_cl.union hZGk_cl)
  have hTor_sub_Vc (l : Fin S_B.toThickened.genus) : S_B.torusMap l '' modelPuncturedTorus4D ⊆ V_clear := by
    intro y hy
    refine ⟨hSB_sub_Oh (uniEng_modelPuncturedTorus4D_sub_thickening S_B l hy), ?_⟩
    rintro (hSt | hGk)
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
  refine ⟨G_thin, hBody_eq ▸ hSthin_sub, hBody_eq ▸ hSthin_disj_A,
    Disjoint.union_left
      (disjoint_iUnion_left.mpr fun l => hExt_disjA l false)
      (disjoint_iUnion_left.mpr fun l => hExt_disjA l true),
    hCaps_sub_union.trans (union_subset hGB_caps_U (sdiff_subset.trans hOh_sub_U)), ?_⟩
  intro y hy
  exact hCaps_sub_union (by
    rcases hy with hA | hB
    · rcases mem_iUnion.mp hA with ⟨l, p, -, rfl⟩; exact Or.inl (mem_iUnion.mpr ⟨l, p, rfl⟩)
    · rcases mem_iUnion.mp hB with ⟨l, p, -, rfl⟩; exact Or.inr (mem_iUnion.mpr ⟨l, p, rfl⟩))

set_option maxHeartbeats 3200000 in
/-- **Local Single-Grope BKKPR Lemma 17.4 (`p1bStep3_uniEng_local_lemma17_4`)**:
Separates A-side top caps from B-side top caps of ANY single `G : SmoothModelAsymGrope4D b (a + 1) 1`
strictly inside open `U_open` (zero hop expansion, preserving `G.stage` identically)! -/
theorem p1bStep3_uniEng_local_lemma17_4
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (G : SmoothModelAsymGrope4D b (a + 1) 1)
    (U_open : Set M) (hU_open : IsOpen U_open) (hU_K : Disjoint U_open K)
    (hBody_U : G.bodyCarrier \ Set.range b.map ⊆ U_open)
    (hCaps_U : G.openCapsACarrier ∪ G.openCapsBCarrier ⊆ U_open) :
    ∃ G' : SmoothModelAsymGrope4D b (a + 1) 1,
      G'.stage = G.stage ∧
      G'.bodyCarrier \ Set.range b.map ⊆ U_open ∧
      G'.openCapsACarrier ∪ G'.openCapsBCarrier ⊆ U_open ∧
      Disjoint G'.capsACarrier G'.capsBCarrier := by
  classical
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace StandardHandle := inferInstance
  let : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  -- Step 1: Standardize outer collars of `G` via `step1_standardize_asymGrope_family` (`κ := Unit`).
  have hOpen_disj_self : Disjoint (G.openCapsACarrier ∪ G.openCapsBCarrier) G.bodyCarrier :=
    Disjoint.union_left
      (disjoint_iUnion_left.mpr fun j => G.child_openCaps_disj_body (Sum.inl j))
      (disjoint_iUnion_left.mpr fun j => G.child_openCaps_disj_body (Sum.inr j))
  obtain ⟨G_std_u, hStage_u, δ_A0, Λ_A0, δ_B0, Λ_B0, hA_bds0, hB_bds0, hGA_col0, hSB_col0,
      hBody_std, _, _, hOpenA_std, hOpenB_std, hBody_pw_std, hOpen_disj_std⟩ :=
    step1_standardize_asymGrope_family (κ := Unit) (b := fun _ => b) (G := fun _ => G)
      (W := fun _ => U_open) (fun _ => hU_open) (fun _ => hU_K)
      (fun _ => hBody_U) (fun _ => hCaps_U)
      (fun u₁ u₂ hne => absurd (Subsingleton.elim u₁ u₂) hne)
      (fun _ _ => hOpen_disj_self)
      (locallyFinite_of_finite _)
  let G_s : SmoothModelAsymGrope4D b (a + 1) 1 := G_std_u ()
  have hStage_eq : G_s.stage = G.stage := hStage_u ()
  let g := G_s.stage.toThickened.genus
  let castJ : Fin g ≃ Fin G.stage.toThickened.genus :=
    Equiv.cast (congrArg (fun S : SmoothModelSurfaceStage4D b => Fin S.toThickened.genus) hStage_eq)
  let δ_A : Unit → Fin g → ℝ := fun _ j => δ_A0 () (castJ j)
  let Λ_A : Unit → Fin g → ℝ := fun _ j => Λ_A0 () (castJ j)
  let δ_B : Unit → Fin g → ℝ := fun _ j => δ_B0 () (castJ j)
  let Λ_B : Unit → Fin g → ℝ := fun _ j => Λ_B0 () (castJ j)
  have hGA_col : ∀ (u : Unit) (j : Fin g) (p : StandardHandle), 1 - δ_A u j / 4 ≤ ‖(p.1 : Euc2)‖ →
      ((G_std_u u).childA j).stage.baseMap (handleToEuc4 p) =
        (G_std_u u).stage.torusMap j (extBasisModel4D false (collarLinMap (Λ_A u j) (handleToEuc4 p))) := by
    intro u j p hp
    cases u
    exact uniEng_cast_collarA hStage_eq j _ _ (hGA_col0 () (castJ j) p hp)
  have hSB_col : ∀ (u : Unit) (j : Fin g) (p : StandardHandle), 1 - δ_B u j / 4 ≤ ‖(p.1 : Euc2)‖ →
      ((G_std_u u).childB j).stage.baseMap (handleToEuc4 p) =
        (G_std_u u).stage.torusMap j (extBasisModel4D true (collarLinMap (Λ_B u j) (handleToEuc4 p))) := by
    intro u j p hp
    cases u
    exact uniEng_cast_collarB hStage_eq j _ _ (hSB_col0 () (castJ j) p hp)
  -- Step 2: Build pairwise-disjoint exterior `(G_kept, T_ext, D_ext)` via `step1_prepare_exterior_family`.
  obtain ⟨ε_ext, δ_B', b_ext, G_kept, T_ext, D_ext, hExtBds, hGk_sub, hText_sub, hText_pw,
      hText_disj_Gk, hText_disj_stage, hText_disj_SB, hText_inter_D, hText_disj_otherD,
      hD_props, hD_pw, hD_disj_Gk, hD_disj_stage, hD_disj_otherSB, hD_disj_tor,
      hD_disj_caps, hText_disj_open, hD_eq, hD_hits⟩ :=
    step1_prepare_exterior_family (κ := Unit) (b := fun _ => b) G_std_u
      δ_A Λ_A δ_B Λ_B (fun _ j => hA_bds0 () (castJ j)) (fun _ j => hB_bds0 () (castJ j))
      hGA_col hSB_col (fun _ => U_open) ∅ (fun _ => hU_open) (fun _ => hU_K)
      (fun _ => disjoint_empty _) isClosed_empty hBody_std
      (fun _ => by rw [hOpenA_std (), hOpenB_std ()]; exact hCaps_U)
      hBody_pw_std hOpen_disj_std (locallyFinite_of_finite _)
  let H := Σ u : Unit, Fin (G_std_u u).stage.toThickened.genus
  have : Finite H := inferInstance
  let S_B (h : H) : SmoothModelSurfaceStage4D ((G_std_u h.1).stage.toThickened.basisB h.2) :=
    ((G_std_u h.1).childB h.2).stage
  have hSB_body_eq (h : H) : SmoothModelGrope4D.bodyCarrier ((G_std_u h.1).childB h.2) =
      (S_B h).toThickened.thickening :=
    step1_height1_bodyCarrier_eq_thickening ((G_std_u h.1).childB h.2)
  have hGk_body_sub_childA (h : H) :
      SmoothModelGrope4D.bodyCarrier (G_kept h) ⊆ SmoothModelGrope4D.bodyCarrier ((G_std_u h.1).childA h.2) :=
    (hGk_sub h).1
  have hGk_pw : Pairwise fun h₁ h₂ : H =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_kept h₁)) (SmoothModelGrope4D.bodyCarrier (G_kept h₂)) := by
    rintro ⟨⟨⟩, j₁⟩ ⟨⟨⟩, j₂⟩ hne
    have hj : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
    exact ((G_std_u ()).child_body_pw (show (Sum.inl j₁ : Fin _ ⊕ Fin _) ≠ Sum.inl j₂ from fun h => hj (Sum.inl.inj h))).mono
      (hGk_body_sub_childA ⟨(), j₁⟩) (hGk_body_sub_childA ⟨(), j₂⟩)
  have hSB_pw : Pairwise fun h₁ h₂ : H =>
      Disjoint (S_B h₁).toThickened.thickening (S_B h₂).toThickened.thickening := by
    rintro ⟨⟨⟩, j₁⟩ ⟨⟨⟩, j₂⟩ hne
    have hj : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
    have h0 := (G_std_u ()).child_body_pw (show (Sum.inr j₁ : Fin _ ⊕ Fin _) ≠ Sum.inr j₂ from fun h => hj (Sum.inr.inj h))
    exact h0.mono (le_of_eq (hSB_body_eq ⟨(), j₁⟩).symm) (le_of_eq (hSB_body_eq ⟨(), j₂⟩).symm)
  have hGk_disj_SB (h₁ h₂ : H) :
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_kept h₁)) (S_B h₂).toThickened.thickening := by
    rcases h₁ with ⟨⟨⟩, j₁⟩; rcases h₂ with ⟨⟨⟩, j₂⟩
    have h0 := (G_std_u ()).child_body_pw (show (Sum.inl j₁ : Fin _ ⊕ Fin _) ≠ Sum.inr j₂ from Sum.inl_ne_inr)
    exact h0.mono (hGk_body_sub_childA ⟨(), j₁⟩) (le_of_eq (hSB_body_eq ⟨(), j₂⟩).symm)
  have hGk_sub_U (h : H) : SmoothModelGrope4D.bodyCarrier (G_kept h) ⊆ U_open := by
    intro y hy
    have hchild : y ∈ SmoothModelGrope4D.bodyCarrier ((G_std_u h.1).childA h.2) := hGk_body_sub_childA h hy
    refine hBody_std h.1 ⟨Or.inl (Or.inr (mem_iUnion.mpr ⟨h.2, hchild⟩)), fun hb => ?_⟩
    have hm : y ∈ SmoothModelGrope4D.bodyCarrier ((G_std_u h.1).childA h.2) ∩ (G_std_u h.1).stage.toThickened.thickening :=
      ⟨hchild, (G_std_u h.1).stage.toThickened.bdry_subset hb⟩
    rw [(G_std_u h.1).childA_inter_stage h.2] at hm
    exact Set.disjoint_left.mp (torusMap_disjoint_bdy (G_std_u h.1).stage h.2)
      (((G_std_u h.1).stage.basisA_subset_bdry h.2 hm).1) hb
  have hSB_sub_U (h : H) : (S_B h).toThickened.thickening ⊆ U_open := by
    intro y hy
    have hchild : y ∈ SmoothModelGrope4D.bodyCarrier ((G_std_u h.1).childB h.2) := by
      rw [hSB_body_eq h]; exact hy
    refine hBody_std h.1 ⟨Or.inr (mem_iUnion.mpr ⟨h.2, hchild⟩), fun hb => ?_⟩
    have hm : y ∈ SmoothModelGrope4D.bodyCarrier ((G_std_u h.1).childB h.2) ∩ (G_std_u h.1).stage.toThickened.thickening :=
      ⟨hchild, (G_std_u h.1).stage.toThickened.bdry_subset hb⟩
    rw [(G_std_u h.1).childB_inter_stage h.2] at hm
    exact Set.disjoint_left.mp (torusMap_disjoint_bdy (G_std_u h.1).stage h.2)
      (((G_std_u h.1).stage.basisB_subset_bdry h.2 hm).1) hb
  -- Step 3: Contract all `T_ext h → Δ_ext h` while pushing all A-leaf caps and B-caps off `Δ_ext`!
  let A_idx := Σ h : H, SmoothModelGrope4D.LeafIdx (G_kept h)
  let B_idx := Σ h : H, Fin (S_B h).toThickened.genus × Bool
  have : Finite A_idx := by
    have (h : H) : Finite (SmoothModelGrope4D.LeafIdx (G_kept h)) := SmoothModelGrope4D.finite_leafIdx (G_kept h)
    exact inferInstance
  have : Finite B_idx := inferInstance
  let b_A (α : A_idx) : FramedDiskBoundary M K := SmoothModelGrope4D.leafBdy (G_kept α.1) α.2
  let C_A0 (α : A_idx) : SmoothCap4D (b_A α) := SmoothModelGrope4D.leafCap (G_kept α.1) α.2
  let b_B (β : B_idx) : FramedDiskBoundary M K :=
    if β.2.2 then (S_B β.1).toThickened.basisB β.2.1 else (S_B β.1).toThickened.basisA β.2.1
  let C_B0 (β : B_idx) : SmoothCap4D (b_B β) :=
    match β with
    | ⟨h, l, false⟩ => ((G_std_u h.1).childB h.2).childA l
    | ⟨h, l, true⟩ => ((G_std_u h.1).childB h.2).childB l
  have hbA_sub_Gk (α : A_idx) : Set.range (b_A α).map ⊆ SmoothModelGrope4D.bodyCarrier (G_kept α.1) :=
    SmoothModelGrope4D.leafBdy_subset_bodyCarrier (G_kept α.1) α.2
  have hbB_sub_SB (β : B_idx) : Set.range (b_B β).map ⊆ (S_B β.1).toThickened.thickening := by
    rcases β with ⟨h, l, side⟩; cases side
    · exact (S_B h).toThickened.basisA_subset l
    · exact (S_B h).toThickened.basisB_subset l
  have hbA_pw : Pairwise fun α₁ α₂ : A_idx => Disjoint (Set.range (b_A α₁).map) (Set.range (b_A α₂).map) := by
    rintro ⟨h₁, ℓ₁⟩ ⟨h₂, ℓ₂⟩ hne
    by_cases hh : h₁ = h₂
    · subst hh
      exact SmoothModelGrope4D.leafBdy_pairwiseDisjoint (G_kept h₁) (fun h => hne (by subst h; rfl))
    · exact (hGk_pw hh).mono (hbA_sub_Gk _) (hbA_sub_Gk _)
  have hbB_pw : Pairwise fun β₁ β₂ : B_idx => Disjoint (Set.range (b_B β₁).map) (Set.range (b_B β₂).map) := by
    rintro ⟨h₁, l₁, s₁⟩ ⟨h₂, l₂, s₂⟩ hne
    by_cases hh : h₁ = h₂
    · subst hh
      let toSum : Fin (S_B h₁).toThickened.genus × Bool →
          Fin (S_B h₁).toThickened.genus ⊕ Fin (S_B h₁).toThickened.genus :=
        fun p => if p.2 then Sum.inr p.1 else Sum.inl p.1
      have hneS : toSum (l₁, s₁) ≠ toSum (l₂, s₂) := fun heq => hne (by
        cases s₁ <;> cases s₂ <;> simp [toSum] at heq <;> subst heq <;> rfl)
      have h0 := (S_B h₁).toThickened.basis_pairwiseDisjoint hneS
      cases s₁ <;> cases s₂ <;> simpa [b_B, toSum] using h0
    · exact (hSB_pw hh).mono (hbB_sub_SB _) (hbB_sub_SB _)
  have hbAB_pw : Pairwise fun i j : A_idx ⊕ B_idx =>
      Disjoint (Set.range (Sum.elim b_A b_B i).map) (Set.range (Sum.elim b_A b_B j).map) := by
    rintro (α₁ | β₁) (α₂ | β₂) hne
    · exact hbA_pw (fun h => hne (congrArg Sum.inl h))
    · exact (hGk_disj_SB α₁.1 β₂.1).mono (hbA_sub_Gk α₁) (hbB_sub_SB β₂)
    · exact (hGk_disj_SB α₂.1 β₁.1).symm.mono (hbB_sub_SB β₁) (hbA_sub_Gk α₂)
    · exact hbB_pw (fun h => hne (congrArg Sum.inr h))
  let Z_stage : Set M := G_s.stage.toThickened.thickening
  let Z_Gk : Set M := ⋃ h : H, SmoothModelGrope4D.bodyCarrier (G_kept h)
  let Z_SB : Set M := ⋃ h : H, (S_B h).toThickened.thickening
  let Z_Dext : Set M := ⋃ h : H, Set.range (D_ext h).disc.framing
  let Z_avoid_T : Set M := Z_stage ∪ Z_Gk ∪ Z_SB ∪ Z_Dext
  have hZstage_cl : IsClosed Z_stage := G_s.stage.toThickened.isCompact_thickening.isClosed
  have hZGk_cl : IsClosed Z_Gk := isClosed_iUnion_of_finite fun h => (SmoothModelGrope4D.isCompact_bodyCarrier (G_kept h)).isClosed
  have hZSB_cl : IsClosed Z_SB := isClosed_iUnion_of_finite fun h => (S_B h).toThickened.isCompact_thickening.isClosed
  have hZDext_cl : IsClosed Z_Dext := isClosed_iUnion_of_finite fun h => (isCompact_range (D_ext h).disc.framing.continuous).isClosed
  have hZavoidT_cl : IsClosed Z_avoid_T := ((hZstage_cl.union hZGk_cl).union hZSB_cl).union hZDext_cl
  let Z_Text : Set M := ⋃ h : H, SmoothModelGrope4D.bodyCarrier (T_ext h)
  have hZText_cl : IsClosed Z_Text := isClosed_iUnion_of_finite fun h => (SmoothModelGrope4D.isCompact_bodyCarrier (T_ext h)).isClosed
  have hCA0_open_sub (α : A_idx) :
      (C_A0 α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ G_s.openCapsACarrier := by
    have h1 : (C_A0 α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        SmoothModelGrope4D.openCapsCarrier (G_kept α.1) := by
      rw [SmoothModelGrope4D.openCapsCarrier_eq_iUnion_leafCap (G_kept α.1)]
      exact subset_iUnion (fun ℓ => ((G_kept α.1).leafCap ℓ).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) α.2
    exact (h1.trans (hGk_sub α.1).2.2).trans (by
      rcases α with ⟨⟨⟨⟩, j⟩, ℓ⟩
      exact subset_iUnion (fun l => SmoothModelGrope4D.openCapsCarrier (G_s.childA l)) j)
  have hCB0_open_sub (β : B_idx) :
      (C_B0 β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ G_s.openCapsBCarrier := by
    rcases β with ⟨⟨⟨⟩, j⟩, l, side⟩
    refine Subset.trans ?_ (subset_iUnion (fun j' => SmoothModelGrope4D.openCapsCarrier (G_s.childB j')) j)
    cases side
    · exact (subset_iUnion (fun l' => ((G_s.childB j).childA l').disc.framing '' _) l).trans subset_union_left
    · exact (subset_iUnion (fun l' => ((G_s.childB j).childB l').disc.framing '' _) l).trans subset_union_right
  have hOpen_disj_ZavoidT : Disjoint (G_s.openCapsACarrier ∪ G_s.openCapsBCarrier) (Z_avoid_T ∪ Z_Text) := by
    have hOpen_sub_caps : G_s.openCapsACarrier ∪ G_s.openCapsBCarrier ⊆ G_s.capsACarrier ∪ G_s.capsBCarrier :=
      union_subset_union
        (iUnion_mono fun j => step1_grope_openCaps_sub_caps (G_s.childA j))
        (iUnion_mono fun j => step1_grope_openCaps_sub_caps (G_s.childB j))
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_) ?_) ?_
    · exact (hOpen_disj_std () ()).mono_right (subset_union_left.trans subset_union_left)
    · exact disjoint_iUnion_right.mpr fun h =>
        (hOpen_disj_std () ()).mono_right ((hGk_body_sub_childA h).trans
          ((subset_iUnion (fun j => SmoothModelGrope4D.bodyCarrier (G_s.childA j)) h.2).trans
            (subset_union_right.trans subset_union_left)))
    · exact disjoint_iUnion_right.mpr fun h =>
        (hOpen_disj_std () ()).mono_right ((le_of_eq (hSB_body_eq h).symm).trans
          ((subset_iUnion (fun j => SmoothModelGrope4D.bodyCarrier (G_s.childB j)) h.2).trans subset_union_right))
    · exact disjoint_iUnion_right.mpr fun h => (hD_disj_caps h ()).symm.mono_left hOpen_sub_caps
    · exact disjoint_iUnion_right.mpr fun h => (hText_disj_open h ()).symm
  let W_G (h : H) : Set M := U_open \ Z_avoid_T
  let V_D (_ : A_idx ⊕ B_idx) : Set M := U_open \ (Z_avoid_T ∪ Z_Text)
  have hBdyD_sub_ZavoidT (i : A_idx ⊕ B_idx) : Set.range (Sum.elim b_A b_B i).map ⊆ Z_avoid_T := by
    rcases i with α | β
    · exact (hbA_sub_Gk α).trans ((subset_iUnion (fun h => SmoothModelGrope4D.bodyCarrier (G_kept h)) α.1).trans
        (subset_union_right.trans (subset_union_left.trans subset_union_left)))
    · exact (hbB_sub_SB β).trans ((subset_iUnion (fun h => (S_B h).toThickened.thickening) β.1).trans
        (subset_union_right.trans subset_union_left))
  obtain ⟨Δ_ext, D1, hΔ_open, hΔ_rng, -, hD1_open, -, -, hD1_disj_Δ⟩ :=
    step1_multiGrope_contract_and_pushOff orient (K := K) a hZavoidT_cl
      T_ext W_G (fun _ => hU_open.sdiff hZavoidT_cl)
      (fun h y ⟨hyT, hynb⟩ => ⟨(hText_sub h).1 hyT, fun hZ => by
        rcases hZ with ((hSt | hGk) | hSB) | hD
        · exact Set.disjoint_left.mp (hText_disj_stage h ()) hyT hSt
        · rcases mem_iUnion.mp hGk with ⟨h', hh'⟩
          exact Set.disjoint_left.mp (hText_disj_Gk h h') hyT hh'
        · rcases mem_iUnion.mp hSB with ⟨h', hh'⟩
          exact Set.disjoint_left.mp (hText_disj_SB h h') hyT hh'
        · rcases mem_iUnion.mp hD with ⟨h', hh'⟩
          by_cases heq : h = h'
          · subst heq; exact hynb ((hText_inter_D h).subset ⟨hyT, hh'⟩)
          · exact Set.disjoint_left.mp (hText_disj_otherD h h' heq) hyT hh'⟩)
      (fun h y hy => ⟨(hOpenA_std () ▸ hCaps_U) (Or.inl (mem_iUnion.mpr ⟨h.2, (hText_sub h).2.2.1 hy⟩)),
        Set.disjoint_left.mp (hOpen_disj_ZavoidT.mono_right subset_union_left)
          (Or.inl (mem_iUnion.mpr ⟨h.2, (hText_sub h).2.2.1 hy⟩))⟩)
      (fun _ => hU_K.mono_left sdiff_subset)
      (fun _ => disjoint_sdiff_left)
      hText_pw
      (fun h₁ h₂ => (hText_disj_open h₂ ()).symm.mono_left (fun y hy => Or.inl (mem_iUnion.mpr ⟨h₁.2, (hText_sub h₁).2.2.1 hy⟩)))
      (step1_sumCap C_A0 C_B0) V_D
      (fun _ => hU_open.sdiff (hZavoidT_cl.union hZText_cl))
      (fun i y hy => by
        have hmem : y ∈ G_s.openCapsACarrier ∪ G_s.openCapsBCarrier := by
          cases i with
          | inl α => exact Or.inl (hCA0_open_sub α hy)
          | inr β => exact Or.inr (hCB0_open_sub β hy)
        exact ⟨by rw [hOpenA_std (), hOpenB_std ()] at hmem; exact hCaps_U hmem,
          Set.disjoint_left.mp hOpen_disj_ZavoidT hmem⟩)
      (fun _ => hU_K.mono_left sdiff_subset)
      (fun _ => disjoint_sdiff_left.mono_right subset_union_left)
      (fun _ h => disjoint_sdiff_left.mono_right ((subset_iUnion (fun h' => SmoothModelGrope4D.bodyCarrier (T_ext h')) h).trans subset_union_right))
      (fun _ i => disjoint_sdiff_left.mono_right (hBdyD_sub_ZavoidT i))
      (fun _ i => disjoint_sdiff_left.mono_right ((hBdyD_sub_ZavoidT i).trans subset_union_left))
      hbAB_pw
      (fun i h => by
        rcases i with α | β
        · exact (hText_disj_Gk h α.1).symm.mono_left (hbA_sub_Gk α)
        · exact (hText_disj_SB h β.1).symm.mono_left (hbB_sub_SB β))
      (locallyFinite_of_finite _) (locallyFinite_of_finite _) (fun _ => Set.toFinite _)
  have hΔ_sub_U (h : H) : Set.range (Δ_ext h).disc.framing ⊆ U_open :=
    (hΔ_rng h).trans (union_subset (hText_sub h).1 sdiff_subset)
  have hΔ_open_disj_ZavoidT (h : H) :
      Disjoint ((Δ_ext h).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z_avoid_T :=
    disjoint_sdiff_left.mono_left (hΔ_open h)
  have hbext_sub_Dext (h : H) : Set.range (b_ext h).map ⊆ Set.range (D_ext h).disc.framing :=
    (hText_inter_D h) ▸ inter_subset_right
  have hΔ_disj_stage (h : H) : Disjoint (Set.range (Δ_ext h).disc.framing) Z_stage :=
    Disjoint.mono_left (uniEng_cap_range_sub (Δ_ext h)) (Disjoint.union_left
      ((hΔ_open_disj_ZavoidT h).mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      ((hD_disj_stage h ()).mono_left (hbext_sub_Dext h)))
  have hΔ_disj_Gk (h₁ h₂ : H) :
      Disjoint (Set.range (Δ_ext h₁).disc.framing) (SmoothModelGrope4D.bodyCarrier (G_kept h₂)) :=
    Disjoint.mono_left (uniEng_cap_range_sub (Δ_ext h₁)) (Disjoint.union_left
      ((hΔ_open_disj_ZavoidT h₁).mono_right ((subset_iUnion (fun h => SmoothModelGrope4D.bodyCarrier (G_kept h)) h₂).trans
        (subset_union_right.trans (subset_union_left.trans subset_union_left))))
      ((hD_disj_Gk h₁ h₂).mono_left (hbext_sub_Dext h₁)))
  have hΔ_disj_SB (h₁ h₂ : H) :
      Disjoint (Set.range (Δ_ext h₁).disc.framing) (S_B h₂).toThickened.thickening :=
    Disjoint.mono_left (uniEng_cap_range_sub (Δ_ext h₁)) (Disjoint.union_left
      ((hΔ_open_disj_ZavoidT h₁).mono_right ((subset_iUnion (fun h => (S_B h).toThickened.thickening) h₂).trans
        (subset_union_right.trans subset_union_left)))
      (by
        by_cases heq : h₁ = h₂
        · subst heq
          exact (hText_disj_SB h₁ h₁).mono_left ((hText_inter_D h₁) ▸ inter_subset_left)
        · exact (hD_disj_otherSB h₁ h₂ heq).mono_left (hbext_sub_Dext h₁)))
  -- Step 4: Make `D1` globally triple-free inside `V_tf := U_open \ (Z_avoid_T ∪ Z_Δext)`.
  let Z_Δext : Set M := ⋃ h : H, Set.range (Δ_ext h).disc.framing
  have hZΔext_cl : IsClosed Z_Δext := isClosed_iUnion_of_finite fun h => (isCompact_range (Δ_ext h).disc.framing.continuous).isClosed
  let V_tf : Set M := U_open \ (Z_avoid_T ∪ Z_Δext)
  have hVtf_open : IsOpen V_tf := hU_open.sdiff (hZavoidT_cl.union hZΔext_cl)
  have hD1_sub_Vtf (i : A_idx ⊕ B_idx) :
      (D1 i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_tf := by
    intro y hy
    have h1 := hD1_open i hy
    have hUZ : y ∈ U_open \ Z_avoid_T := by
      rcases h1 with hV | hU
      · exact ⟨hV.1, fun hz => hV.2 (Or.inl hz)⟩
      · rcases mem_iUnion₂.mp hU with ⟨_, _, hW⟩; exact hW
    refine ⟨hUZ.1, fun hz => hz.elim hUZ.2 fun hΔ => ?_⟩
    rcases mem_iUnion.mp hΔ with ⟨h, hh⟩
    exact Set.disjoint_left.mp (hD1_disj_Δ i h) (image_subset_range _ _ hy) hh
  obtain ⟨D1t, hD1t_open, -, -, hD1t_sFin, -, hD1t_pFin, hD1t_nt⟩ :=
    step1_countable_tripleFree_caps orient (Sum.elim b_A b_B) D1 (fun _ => V_tf)
      (fun _ => hVtf_open) hD1_sub_Vtf (fun _ => hU_K.mono_left sdiff_subset)
      (fun _ j => disjoint_sdiff_left.mono_right ((hBdyD_sub_ZavoidT j).trans subset_union_left)) hbAB_pw
  let C_A1t (α : A_idx) : SmoothCap4D (b_A α) := D1t (Sum.inl α)
  let C_B1t (β : B_idx) : SmoothCap4D (b_B β) := D1t (Sum.inr β)
  -- Step 5: Push `C_A1t` off `C_B1t` via `step1_countable_push_A_off_B`, keeping `Z_push` clear!
  let Z_push : Set M := Z_stage ∪ Z_Dext ∪ Z_Δext
  have hZpush_cl : IsClosed Z_push := (hZstage_cl.union hZDext_cl).union hZΔext_cl
  let V_pushA (_ : A_idx) : Set M := U_open \ Z_push
  let V_pushB (_ : B_idx) : Set M := U_open \ (Z_push ∪ Z_Gk)
  have hD1t_rng_sub_A (α : A_idx) : Set.range (C_A1t α).disc.framing ⊆ U_open \ Z_push := by
    refine (uniEng_cap_range_sub (C_A1t α)).trans (union_subset ?_ ?_)
    · intro y hy; have h := hD1t_open (Sum.inl α) hy
      exact ⟨h.1, fun hz => h.2 (by rcases hz with (hSt | hD) | hΔ; exact Or.inl (Or.inl (Or.inl (Or.inl hSt))); exact Or.inl (Or.inr hD); exact Or.inr hΔ)⟩
    · intro y hy; have hG := hbA_sub_Gk α hy
      refine ⟨hGk_sub_U α.1 hG, ?_⟩
      rintro ((hSt | hD) | hΔ)
      · have hchild := hGk_body_sub_childA α.1 hG
        have hm : y ∈ SmoothModelGrope4D.bodyCarrier ((G_std_u α.1.1).childA α.1.2) ∩ Z_stage := ⟨hchild, hSt⟩
        have hb0 : y ∈ Set.range ((G_std_u α.1.1).stage.toThickened.basisA α.1.2).map :=
          ((G_std_u α.1.1).childA_inter_stage α.1.2).subset hm
        have hleaf : y ∈ SmoothModelGrope4D.capsCarrier (G_kept α.1) := by
          rw [SmoothModelGrope4D.capsCarrier_eq_iUnion_leafCap (G_kept α.1)]
          exact mem_iUnion.mpr ⟨α.2, by rcases hy with ⟨p, rfl⟩; exact ⟨p.1, (C_A0 α).disc.agrees_boundary p⟩⟩
        exact Set.disjoint_left.mp (step1_grope_caps_disj_outerBdy (G_kept α.1)) hleaf hb0
      · rcases mem_iUnion.mp hD with ⟨h, hh⟩; exact Set.disjoint_left.mp (hD_disj_Gk h α.1) hh hG
      · rcases mem_iUnion.mp hΔ with ⟨h, hh⟩; exact Set.disjoint_left.mp (hΔ_disj_Gk h α.1) hh hG
  have hD1t_rng_sub_B (β : B_idx) : Set.range (C_B1t β).disc.framing ⊆ U_open \ (Z_push ∪ Z_Gk) := by
    refine (uniEng_cap_range_sub (C_B1t β)).trans (union_subset ?_ ?_)
    · intro y hy; have h := hD1t_open (Sum.inr β) hy
      exact ⟨h.1, fun hz => h.2 (by rcases hz with ((hSt | hD) | hΔ) | hGk; exact Or.inl (Or.inl (Or.inl (Or.inl hSt))); exact Or.inl (Or.inr hD); exact Or.inr hΔ; exact Or.inl (Or.inl (Or.inl (Or.inr hGk))))⟩
    · intro y hy; have hS := hbB_sub_SB β hy
      refine ⟨hSB_sub_U β.1 hS, ?_⟩
      rintro (((hSt | hD) | hΔ) | hGk)
      · have hm : y ∈ SmoothModelGrope4D.bodyCarrier ((G_std_u β.1.1).childB β.1.2) ∩ Z_stage :=
          ⟨hSB_body_eq β.1 ▸ hS, hSt⟩
        have hb0 := ((G_std_u β.1.1).childB_inter_stage β.1.2).subset hm
        have htor : y ∈ (S_B β.1).torusMap β.2.1 '' modelPuncturedTorus4D := by
          rcases β with ⟨h, l, side⟩; cases side
          · exact ((S_B h).basisA_subset_bdry l hy).1
          · exact ((S_B h).basisB_subset_bdry l hy).1
        exact Set.disjoint_left.mp (torusMap_disjoint_bdy (S_B β.1) β.2.1) htor hb0
      · rcases mem_iUnion.mp hD with ⟨h, hh⟩
        by_cases heq : h = β.1
        · subst heq
          have htor : y ∈ (S_B β.1).torusMap β.2.1 '' modelPuncturedTorus4D := by
            rcases β with ⟨h0, l, side⟩; cases side
            · exact ((S_B h0).basisA_subset_bdry l hy).1
            · exact ((S_B h0).basisB_subset_bdry l hy).1
          exact Set.disjoint_left.mp (hD_disj_tor β.1 β.2.1) hh htor
        · exact Set.disjoint_left.mp (hD_disj_otherSB h β.1 heq) hh hS
      · rcases mem_iUnion.mp hΔ with ⟨h, hh⟩; exact Set.disjoint_left.mp (hΔ_disj_SB h β.1) hh hS
      · rcases mem_iUnion.mp hGk with ⟨h, hh⟩; exact Set.disjoint_left.mp (hGk_disj_SB h β.1) hh hS
  have hSum_eq : step1_sumCap C_A1t C_B1t = D1t := by funext i; cases i <;> rfl
  obtain ⟨C_A2_raw, hCA2r_disj_CB, -, -, hCA2r_open, hCA2r_disj_Zp, -⟩ :=
    step1_countable_push_A_off_B b_A b_B C_A1t C_B1t V_pushA V_pushB Z_push
      (fun _ => hU_open.sdiff hZpush_cl) (fun _ => hU_open.sdiff (hZpush_cl.union hZGk_cl))
      hD1t_rng_sub_A hD1t_rng_sub_B (locallyFinite_of_finite _) (locallyFinite_of_finite _)
      (fun _ => hU_K.mono_left sdiff_subset) (fun _ => hU_K.mono_left sdiff_subset)
      (fun _ => disjoint_sdiff_left) (fun _ => disjoint_sdiff_left.mono_right subset_union_left)
      (fun i j hne => by
        rw [hSum_eq]
        exact Disjoint.mono_left (uniEng_cap_range_sub (D1t i)) (Disjoint.union_left
          (disjoint_sdiff_left.mono (hD1t_open i) ((hBdyD_sub_ZavoidT j).trans subset_union_left)) (hbAB_pw hne)))
      (fun i => by rw [hSum_eq]; exact hD1t_sFin i)
      (fun i j hne => by rw [hSum_eq]; exact hD1t_pFin i j hne)
      (fun i j k x y z h1 h2 h3 => by rw [hSum_eq]; exact hD1t_nt i j k x y z h1 h2 h3)
  -- Step 6: Make `C_A2_raw` triple-free (giving `selfFin`, `pairFin`) inside `V_tf2` avoiding `Z_push ∪ Z_forb`!
  let Z_CBcore : Set M := ⋃ β : B_idx, Set.range (C_B1t β).disc.core
  have hZCBcore_cl : IsClosed Z_CBcore := isClosed_iUnion_of_finite fun β => (isCompact_range (C_B1t β).disc.core.continuous).isClosed
  let Z_forb : Set M := Z_Gk ∪ Z_CBcore
  have hZforb_cl : IsClosed Z_forb := hZGk_cl.union hZCBcore_cl
  let V_tf2 : Set M := U_open \ (Z_push ∪ Z_forb)
  have hVtf2_open : IsOpen V_tf2 := hU_open.sdiff (hZpush_cl.union hZforb_cl)
  have hCA2r_open_Vtf2 (α : A_idx) :
      (C_A2_raw α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_tf2 := by
    intro y hy
    have hmem := hCA2r_open α hy
    have hU_and_Gk : y ∈ U_open ∧ y ∉ Z_Gk := by
      rcases hmem with h1 | h2
      · have h := hD1t_open (Sum.inl α) h1
        exact ⟨h.1, fun hGk => h.2 (Or.inl (Or.inl (Or.inl (Or.inr hGk))))⟩
      · rcases mem_iUnion₂.mp h2 with ⟨_, _, hV⟩
        exact ⟨hV.1, fun hGk => hV.2 (Or.inr hGk)⟩
    refine ⟨hU_and_Gk.1, fun hbad => ?_⟩
    rcases hbad with hZp | (hGk | hCB)
    · exact Set.disjoint_left.mp (hCA2r_disj_Zp α) (image_subset_range _ _ hy) hZp
    · exact hU_and_Gk.2 hGk
    · rcases mem_iUnion.mp hCB with ⟨β, hβ⟩
      exact Set.disjoint_left.mp (hCA2r_disj_CB α β) (image_subset_range _ _ hy) hβ
  obtain ⟨C_A2, hCA2_open, -, -, hCA2_sFin, -, hCA2_pFin, -⟩ :=
    step1_countable_tripleFree_caps orient b_A C_A2_raw (fun _ => V_tf2)
      (fun _ => hVtf2_open) hCA2r_open_Vtf2 (fun _ => hU_K.mono_left sdiff_subset)
      (fun _ α' => disjoint_sdiff_left.mono_right ((hbA_sub_Gk α').trans
        ((subset_iUnion (fun h => SmoothModelGrope4D.bodyCarrier (G_kept h)) α'.1).trans
          (subset_union_left.trans subset_union_right)))) hbA_pw
  -- Step 7: Build pairwise-disjoint `O_SB h ⊆ U_open`, align `C_A2` transverse to `S_B`, and tube!
  obtain ⟨O_SB, hOSB_open, hOSB_th, hOSB_U, hOSB_pw⟩ :=
    step1_locallyFinite_disjoint_open_nbhds
      (fun h : H => (S_B h).toThickened.thickening) (fun _ => U_open)
      (fun h => (S_B h).toThickened.isCompact_thickening) (fun _ => hU_open)
      hSB_sub_U hSB_pw (locallyFinite_of_finite _)
  let Z_fix : Set M := Z_forb ∪ Z_push
  have hZfix_cl : IsClosed Z_fix := hZforb_cl.union hZpush_cl
  have hZCBcore_disj_core (h : H) : Disjoint Z_CBcore (S_B h).toThickened.coreSurface := by
    refine disjoint_iUnion_left.mpr fun β => Disjoint.mono_left
      ((C_B1t β).disc.range_core_subset.trans (uniEng_cap_range_sub (C_B1t β))) (Disjoint.union_left ?_ ?_)
    · exact (disjoint_sdiff_left.mono_left (hD1t_open (Sum.inr β))).mono_right
        (((S_B h).toThickened.coreSurface_subset.trans
          (subset_iUnion (fun h' => (S_B h').toThickened.thickening) h)).trans
          (subset_union_right.trans (subset_union_left.trans subset_union_left)))
    · by_cases heq : β.1 = h
      · subst heq; exact (step1_surface_basis_disj_torusInt_and_core (S_B β.1) β.2.1 β.2.2).2
      · exact (hSB_pw heq).mono (hbB_sub_SB β) (S_B h).toThickened.coreSurface_subset
  have hZforb_disj_core (h : H) : Disjoint Z_forb (S_B h).toThickened.coreSurface :=
    Disjoint.union_left (disjoint_iUnion_left.mpr fun h' => (hGk_disj_SB h' h).mono_right (S_B h).toThickened.coreSurface_subset)
      (hZCBcore_disj_core h)
  have hZfix_torInt (h : H) (l : Fin (S_B h).toThickened.genus) :
      Disjoint Z_fix ((S_B h).torusMap l '' modelPuncturedTorus4DInt) := by
    have hsub_tor := uniEng_modelPuncturedTorus4DInt_sub_torus (S_B h) l
    have hsub_th := hsub_tor.trans (uniEng_modelPuncturedTorus4D_sub_thickening (S_B h) l)
    refine Disjoint.union_left (Disjoint.union_left ?_ ?_) (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_)
    · exact disjoint_iUnion_left.mpr fun h' => (hGk_disj_SB h' h).mono_right hsub_th
    · refine disjoint_iUnion_left.mpr fun β => Disjoint.mono_left
        ((C_B1t β).disc.range_core_subset.trans (uniEng_cap_range_sub (C_B1t β))) (Disjoint.union_left ?_ ?_)
      · exact (disjoint_sdiff_left.mono_left (hD1t_open (Sum.inr β))).mono_right
          ((hsub_th.trans (subset_iUnion (fun h' => (S_B h').toThickened.thickening) h)).trans
            (subset_union_right.trans (subset_union_left.trans subset_union_left)))
      · by_cases heq : β.1 = h
        · subst heq
          exact (step1_surface_basis_disj_torusInt_and_core (S_B β.1) β.2.1 β.2.2).1.mono_right
            (subset_iUnion (fun l' => (S_B β.1).torusMap l' '' modelPuncturedTorus4DInt) l)
        · exact (hSB_pw heq).mono (hbB_sub_SB β) hsub_th
    · rw [Set.disjoint_left]; intro y hySt hyT
      have hm : y ∈ SmoothModelGrope4D.bodyCarrier ((G_std_u h.1).childB h.2) ∩ Z_stage :=
        ⟨hSB_body_eq h ▸ hsub_th hyT, hySt⟩
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy (S_B h) l) (hsub_tor hyT)
        (((G_std_u h.1).childB_inter_stage h.2).subset hm)
    · refine disjoint_iUnion_left.mpr fun h' => ?_
      by_cases heq : h' = h
      · subst heq; exact (hD_disj_tor h' l).mono_right hsub_tor
      · exact (hD_disj_otherSB h' h heq).mono_right hsub_th
    · exact disjoint_iUnion_left.mpr fun h' => (hΔ_disj_SB h' h).mono_right hsub_th
  have hZfix_torCore (h : H) (l : Fin (S_B h).toThickened.genus) :
      Disjoint ((S_B h).torusMap l '' modelPuncturedTorusCore) Z_fix := by
    have hsub_core := uniEng_modelPuncturedTorusCore_sub_coreSurface (S_B h) l
    have hsub_tor : (S_B h).torusMap l '' modelPuncturedTorusCore ⊆ (S_B h).torusMap l '' modelPuncturedTorus4D := by
      rintro _ ⟨w, ⟨⟨θ, φ⟩, hpt, rfl⟩, rfl⟩
      exact ⟨torusThickMap θ.1 φ.1 0, ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hpt, trivial⟩, rfl⟩, rfl⟩
    have hsub_th := hsub_tor.trans (uniEng_modelPuncturedTorus4D_sub_thickening (S_B h) l)
    refine Disjoint.union_right (hZforb_disj_core h |>.symm.mono_left hsub_core)
      (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_)
    · rw [Set.disjoint_left]; intro y hyT hySt
      have hm : y ∈ SmoothModelGrope4D.bodyCarrier ((G_std_u h.1).childB h.2) ∩ Z_stage :=
        ⟨hSB_body_eq h ▸ hsub_th hyT, hySt⟩
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy (S_B h) l) (hsub_tor hyT)
        (((G_std_u h.1).childB_inter_stage h.2).subset hm)
    · refine disjoint_iUnion_right.mpr fun h' => ?_
      by_cases heq : h' = h
      · subst heq; exact (hD_disj_tor h' l).symm.mono_left hsub_tor
      · exact (hD_disj_otherSB h' h heq).symm.mono_left hsub_th
    · exact disjoint_iUnion_right.mpr fun h' => (hΔ_disj_SB h' h).symm.mono_left hsub_th
  have hCA2_rng_disj_Zpush (α : A_idx) : Disjoint (Set.range (C_A2 α).disc.framing) Z_push :=
    Disjoint.mono_left (uniEng_cap_range_sub (C_A2 α)) (Disjoint.union_left
      (disjoint_sdiff_left.mono (hCA2_open α) subset_union_left)
      (Set.disjoint_left.mpr fun y hy hZp => (hD1t_rng_sub_A α (by
        rcases hy with ⟨p, rfl⟩; exact ⟨p.1, (C_A1t α).disc.agrees_boundary p⟩)).2 hZp))
  have hCA2_rng_disj_CBcore (α : A_idx) : Disjoint (Set.range (C_A2 α).disc.framing) Z_CBcore :=
    Disjoint.mono_left (uniEng_cap_range_sub (C_A2 α)) (Disjoint.union_left
      (disjoint_sdiff_left.mono (hCA2_open α) (subset_union_right.trans subset_union_right))
      (disjoint_iUnion_right.mpr fun β => Set.disjoint_left.mpr fun y hy hCB =>
        (hD1t_rng_sub_B β ((C_B1t β).disc.range_core_subset hCB)).2
          (Or.inr (mem_iUnion.mpr ⟨α.1, hbA_sub_Gk α hy⟩))))
  obtain ⟨Φ_al, C_A3, -, hΦal_fix, hCA3_dif, hCA3_rng, -, hCA3_basis, hCA3_base, hCA3_tr, hCA3_finHits, hCA3_injHits⟩ :=
    step1_caps_align_transverse_to_SB_family S_B O_SB (fun _ => Z_fix)
      hOSB_open hOSB_th hOSB_pw (fun h => hU_K.mono_left (hOSB_U h)) (locallyFinite_of_finite _)
      (fun _ => hZfix_cl)
      (fun h => ((G_std_u h.1).stage.toThickened.basisB_subset h.2).trans
        (subset_union_left.trans (subset_union_left.trans subset_union_right)))
      hZfix_torInt hZfix_torCore C_A2 (fun _ => Set.toFinite _)
      (fun α _ => (hbA_sub_Gk α).trans ((subset_iUnion (fun h => SmoothModelGrope4D.bodyCarrier (G_kept h)) α.1).trans
        (subset_union_left.trans (subset_union_left.trans subset_union_left))))
      (fun α h => by
        rw [Set.disjoint_left]; rintro y ⟨hyC, hyCore⟩ hZf
        rcases hZf with (hGk | hCB) | hZp
        · rcases mem_iUnion.mp hGk with ⟨h', hh'⟩
          exact Set.disjoint_left.mp (hGk_disj_SB h' h) hh' ((S_B h).toThickened.coreSurface_subset hyCore)
        · exact Set.disjoint_left.mp (hCA2_rng_disj_CBcore α) ((C_A2 α).disc.range_core_subset hyC) hCB
        · exact Set.disjoint_left.mp (hCA2_rng_disj_Zpush α) ((C_A2 α).disc.range_core_subset hyC) hZp)
      (fun α h l side => (hCA2_rng_disj_CBcore α).mono (C_A2 α).disc.range_core_subset
        ((step1_basisCore_t1_subset_capCore (S_B h) l side (C_B1t ⟨h, l, side⟩)).trans
          (subset_iUnion (fun β : B_idx => Set.range (C_B1t β).disc.core) ⟨h, l, side⟩)))
      hCA2_sFin hCA2_pFin
  have hΨ_fix (α : A_idx) (x : M) (hx : x ∈ Z_fix) (Ψ : SmoothDiffeo4D M)
      (hOut : ∀ y, (∀ h, (Set.range (C_A2 α).disc.framing ∩ O_SB h).Nonempty → y ∉ O_SB h) → Ψ y = y)
      (hIn : ∀ h, (Set.range (C_A2 α).disc.framing ∩ O_SB h).Nonempty → ∀ y ∈ O_SB h, Ψ y = Φ_al h y) :
      Ψ x = x := by
    by_cases hex : ∃ h, (Set.range (C_A2 α).disc.framing ∩ O_SB h).Nonempty ∧ x ∈ O_SB h
    · rcases hex with ⟨h, hh, hxO⟩; rw [hIn h hh x hxO, hΦal_fix h x hx]
    · push Not at hex; exact hOut x hex
  have hZstage_eq : Z_stage = ⋃ u : Unit, (G_std_u u).stage.toThickened.thickening := by
    ext y; simp only [Z_stage, G_s, mem_iUnion]
    exact ⟨fun h => ⟨(), h⟩, fun ⟨⟨⟩, h⟩ => h⟩
  obtain ⟨C_A4, hCA4_rng, -, hCA4_core, hCA4_basis, hCA4_open_Z⟩ :=
    step1_l17_4_tube_aligned_caps_off_bases G_std_u Λ_B (fun _ j => (hB_bds0 () (castJ j)).2.2.1)
      (fun _ => U_open) (fun _ => hU_open) (fun _ => hU_K) hBody_pw_std
      ε_ext δ_B' b_ext T_ext D_ext Δ_ext
      (fun h => (hExtBds h).1) (fun h => (hExtBds h).2.2.2)
      hText_inter_D (fun h => (hD_props h).1) (fun h => (hD_props h).2.1)
      hD_disj_otherSB hD_disj_tor hD_eq hD_hits
      hΔ_sub_U
      (fun h => (hΔ_open_disj_ZavoidT h).mono_right ((subset_iUnion (fun h' => Set.range (D_ext h').disc.framing) h).trans subset_union_right))
      hΔ_disj_SB O_SB hOSB_open hOSB_th hOSB_U hOSB_pw (locallyFinite_of_finite _)
      Z_forb Z_stage hZforb_cl hZstage_cl hZstage_eq hZforb_disj_core
      (fun h => Disjoint.union_right
        (Disjoint.union_right (disjoint_iUnion_right.mpr fun h' => hD_disj_Gk h h')
          (disjoint_iUnion_right.mpr fun β => Set.disjoint_left.mpr fun y hyD hyCB =>
            (hD1t_rng_sub_B β ((C_B1t β).disc.range_core_subset hyCB)).2
              (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨h, hyD⟩))))))
        (hD_disj_stage h ()))
      (fun h => Disjoint.union_right
        (Disjoint.union_right (disjoint_iUnion_right.mpr fun h' => hΔ_disj_Gk h h')
          (disjoint_iUnion_right.mpr fun β => Set.disjoint_left.mpr fun y hyΔ hyCB =>
            (hD1t_rng_sub_B β ((C_B1t β).disc.range_core_subset hyCB)).2
              (Or.inl (Or.inr (mem_iUnion.mpr ⟨h, hyΔ⟩)))))
        (hΔ_disj_stage h))
      C_A3
      (fun α => (hbA_sub_Gk α).trans ((subset_iUnion (fun h => SmoothModelGrope4D.bodyCarrier (G_kept h)) α.1).trans subset_union_left))
      (fun α h => (hGk_disj_SB α.1 h).mono_left (hbA_sub_Gk α))
      (fun α => by
        obtain ⟨Ψ, hOut, hIn, -, hFr, -⟩ := hCA3_dif α
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hz; rw [hFr p] at hz
        have hfix : Ψ ((C_A2 α).disc.framing p) = Ψ (Ψ ((C_A2 α).disc.framing p)) :=
          (hΨ_fix α _ (hz.elim Or.inl fun hSt => Or.inr (Or.inl (Or.inl hSt))) Ψ hOut hIn).symm
        have hmem : (C_A2 α).disc.framing p ∈ Z_forb ∪ Z_stage :=
          (Ψ.toHomeomorph.injective hfix).symm ▸ hz
        exact (hCA2_open α ⟨p, hp, rfl⟩).2 (hmem.elim Or.inr fun hSt => Or.inl (Or.inl (Or.inl hSt))))
      (fun α h => by
        obtain ⟨Ψ, hOut, hIn, -, hFr, -⟩ := hCA3_dif α
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hd; rw [hFr p] at hd
        have heq := Ψ.toHomeomorph.injective
          (hΨ_fix α _ (Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨h, hd⟩)))) Ψ hOut hIn).symm
        exact Set.disjoint_left.mp (hCA2_rng_disj_Zpush α) ⟨p, rfl⟩ (Or.inl (Or.inr (mem_iUnion.mpr ⟨h, heq ▸ hd⟩))))
      (fun α h => by
        obtain ⟨Ψ, hOut, hIn, -, hFr, -⟩ := hCA3_dif α
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hd; rw [hFr p] at hd
        have heq := Ψ.toHomeomorph.injective
          (hΨ_fix α _ (Or.inr (Or.inr (mem_iUnion.mpr ⟨h, hd⟩))) Ψ hOut hIn).symm
        exact Set.disjoint_left.mp (hCA2_rng_disj_Zpush α) ⟨p, rfl⟩ (Or.inr (mem_iUnion.mpr ⟨h, heq ▸ hd⟩)))
      hCA3_basis hCA3_base hCA3_tr hCA3_finHits hCA3_injHits
      (fun _ => Set.toFinite _) (fun _ => Set.toFinite _)
  -- Step 8: Thin every `S_B h` off `A_cl := ⋃ α, range (C_A4 α).disc.framing`, replace leaves of `G_kept h`!
  let A_cl : Set M := ⋃ α : A_idx, Set.range (C_A4 α).disc.framing
  have hAcl_cl : IsClosed A_cl := isClosed_iUnion_of_finite fun α => (isCompact_range (C_A4 α).disc.framing.continuous).isClosed
  have hCA2_rng_U (α : A_idx) : Set.range (C_A2 α).disc.framing ⊆ U_open :=
    (uniEng_cap_range_sub (C_A2 α)).trans (union_subset ((hCA2_open α).trans sdiff_subset)
      ((hbA_sub_Gk α).trans (hGk_sub_U α.1)))
  have hCA4_rng_U (α : A_idx) : Set.range (C_A4 α).disc.framing ⊆ U_open :=
    (hCA4_rng α).trans (union_subset
      ((hCA3_rng α).trans (union_subset (hCA2_rng_U α) (iUnion₂_subset fun h _ => hOSB_U h)))
      (iUnion₂_subset fun _ _ => Subset.rfl))
  have hAcl_disj_Zstage : Disjoint A_cl Z_stage := by
    refine disjoint_iUnion_left.mpr fun α => Disjoint.mono_left (uniEng_cap_range_sub (C_A4 α)) (Disjoint.union_left
      ((hCA4_open_Z α).mono_right subset_union_right)
      (Set.disjoint_left.mpr fun y hy hSt => (hD1t_rng_sub_A α (by
        rcases hy with ⟨p, rfl⟩; exact ⟨p.1, (C_A1t α).disc.agrees_boundary p⟩)).2 (Or.inl (Or.inl hSt))))
  have hAcl_disj_CBcore : Disjoint A_cl Z_CBcore := by
    refine disjoint_iUnion_left.mpr fun α => Disjoint.mono_left (uniEng_cap_range_sub (C_A4 α)) (Disjoint.union_left
      ((hCA4_open_Z α).mono_right (subset_union_right.trans subset_union_left))
      (disjoint_iUnion_right.mpr fun β => Set.disjoint_left.mpr fun y hy hCB =>
        (hD1t_rng_sub_B β ((C_B1t β).disc.range_core_subset hCB)).2
          (Or.inr (mem_iUnion.mpr ⟨α.1, hbA_sub_Gk α hy⟩))))
  let G_B_pre (h : H) : SmoothModelGrope4D ((G_std_u h.1).stage.toThickened.basisB h.2) 1 :=
    { stage := S_B h
      childA := fun l => C_B1t ⟨h, l, false⟩
      childB := fun l => C_B1t ⟨h, l, true⟩
      childA_inter_stage := fun l => Set.inter_eq_left.mpr ((S_B h).toThickened.basisA_subset l)
      childB_inter_stage := fun l => Set.inter_eq_left.mpr ((S_B h).toThickened.basisB_subset l)
      child_body_pw := (S_B h).toThickened.basis_pairwiseDisjoint
      child_openCaps_disj_body := fun x => by
        have hBeq : (S_B h).toThickened.thickening ∪
            (⋃ l : Fin (S_B h).toThickened.genus, Set.range ((S_B h).toThickened.basisA l).map) ∪
            (⋃ l : Fin (S_B h).toThickened.genus, Set.range ((S_B h).toThickened.basisB l).map) =
            (S_B h).toThickened.thickening :=
          Subset.antisymm (union_subset (union_subset Subset.rfl
            (iUnion_subset fun l => (S_B h).toThickened.basisA_subset l))
            (iUnion_subset fun l => (S_B h).toThickened.basisB_subset l))
            (subset_union_left.trans subset_union_left)
        change Disjoint _ ((S_B h).toThickened.thickening ∪
          (⋃ l : Fin (S_B h).toThickened.genus, Set.range ((S_B h).toThickened.basisA l).map) ∪
          (⋃ l : Fin (S_B h).toThickened.genus, Set.range ((S_B h).toThickened.basisB l).map))
        rw [hBeq]
        cases x with
        | inl l =>
          exact (disjoint_sdiff_left.mono_left (hD1t_open (Sum.inr ⟨h, l, false⟩))).mono_right
            ((subset_iUnion (fun h' => (S_B h').toThickened.thickening) h).trans
              (subset_union_right.trans (subset_union_left.trans subset_union_left)))
        | inr l =>
          exact (disjoint_sdiff_left.mono_left (hD1t_open (Sum.inr ⟨h, l, true⟩))).mono_right
            ((subset_iUnion (fun h' => (S_B h').toThickened.thickening) h).trans
              (subset_union_right.trans (subset_union_left.trans subset_union_left))) }
  have hThinB_ex : ∀ h : H, ∃ G_thin : SmoothModelGrope4D ((G_std_u h.1).stage.toThickened.basisB h.2) 1,
      SmoothModelGrope4D.bodyCarrier G_thin ⊆ (S_B h).toThickened.thickening ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier G_thin) A_cl ∧
      Disjoint (SmoothModelGrope4D.capsCarrier G_thin) A_cl ∧
      SmoothModelGrope4D.capsCarrier G_thin ⊆ U_open ∧
      SmoothModelGrope4D.openCapsCarrier G_thin ⊆
        SmoothModelGrope4D.capsCarrier (G_B_pre h) ∪ (O_SB h \ (Z_stage ∪ Z_Gk)) := fun h =>
    uniEng_local_thin_childB (G_B_pre h) hAcl_cl hZstage_cl hZGk_cl (hOSB_open h)
      (hU_K.mono_left (hOSB_U h)) (hOSB_U h) (hOSB_th h)
      (union_subset (iUnion_subset fun l => (hD1t_rng_sub_B ⟨h, l, false⟩).trans sdiff_subset)
        (iUnion_subset fun l => (hD1t_rng_sub_B ⟨h, l, true⟩).trans sdiff_subset))
      (disjoint_iUnion_right.mpr fun α => (hCA4_core α h).symm)
      (hAcl_disj_Zstage.symm.mono_left ((G_std_u h.1).stage.toThickened.basisB_subset h.2))
      (disjoint_iUnion_left.mpr fun α => hCA4_basis α h)
      (fun l side => by
        cases side
        · exact hAcl_disj_CBcore.symm.mono_left (subset_iUnion (fun β : B_idx => Set.range (C_B1t β).disc.core) ⟨h, l, false⟩)
        · exact hAcl_disj_CBcore.symm.mono_left (subset_iUnion (fun β : B_idx => Set.range (C_B1t β).disc.core) ⟨h, l, true⟩))
      (fun l => by
        rw [Set.disjoint_left]; intro y hyT hySt
        have hm : y ∈ SmoothModelGrope4D.bodyCarrier ((G_std_u h.1).childB h.2) ∩ Z_stage :=
          ⟨hSB_body_eq h ▸ uniEng_modelPuncturedTorus4D_sub_thickening (S_B h) l hyT, hySt⟩
        exact Set.disjoint_left.mp (torusMap_disjoint_bdy (S_B h) l) hyT
          (((G_std_u h.1).childB_inter_stage h.2).subset hm))
      (fun l => disjoint_iUnion_right.mpr fun h' =>
        (hGk_disj_SB h' h).symm.mono_left (uniEng_modelPuncturedTorus4D_sub_thickening (S_B h) l))
  choose G_B_new hGBn_body hGBn_bodyA hGBn_capsA hGBn_capsU hGBn_open using hThinB_ex
  let G_A_new_sub (h : H) :=
    SmoothModelGrope4D.replaceLeaves (G_kept h) (fun ℓ => C_A4 ⟨h, ℓ⟩)
      (fun ℓ => (hCA4_open_Z ⟨h, ℓ⟩).mono_right
        ((subset_iUnion (fun h' => SmoothModelGrope4D.bodyCarrier (G_kept h')) h).trans
          (subset_union_left.trans subset_union_left)))
  let G_A_new (h : H) : SmoothModelGrope4D ((G_std_u h.1).stage.toThickened.basisA h.2) (a + 1) :=
    (G_A_new_sub h).1
  have hGAn_body (h : H) : SmoothModelGrope4D.bodyCarrier (G_A_new h) = SmoothModelGrope4D.bodyCarrier (G_kept h) :=
    (G_A_new_sub h).2.1
  have hGAn_caps (h : H) : SmoothModelGrope4D.capsCarrier (G_A_new h) =
      ⋃ ℓ : SmoothModelGrope4D.LeafIdx (G_kept h), Set.range (C_A4 ⟨h, ℓ⟩).disc.framing :=
    (G_A_new_sub h).2.2.1
  have hGAn_open (h : H) : SmoothModelGrope4D.openCapsCarrier (G_A_new h) =
      ⋃ ℓ : SmoothModelGrope4D.LeafIdx (G_kept h), (C_A4 ⟨h, ℓ⟩).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
    (G_A_new_sub h).2.2.2
  have hG_new_body_sub_old :
      Z_stage ∪ (⋃ j : Fin g, SmoothModelGrope4D.bodyCarrier (G_A_new ⟨(), j⟩)) ∪
        (⋃ j : Fin g, SmoothModelGrope4D.bodyCarrier (G_B_new ⟨(), j⟩)) ⊆ G_s.bodyCarrier := by
    refine union_subset (union_subset (subset_union_left.trans subset_union_left)
      ((iUnion_mono fun j => (le_of_eq (hGAn_body ⟨(), j⟩)).trans (hGk_body_sub_childA ⟨(), j⟩)).trans
        (subset_union_right.trans subset_union_left)))
      ((iUnion_mono fun j => (hGBn_body ⟨(), j⟩).trans (le_of_eq (hSB_body_eq ⟨(), j⟩).symm)).trans subset_union_right)
  let G'_s : SmoothModelAsymGrope4D b (a + 1) 1 :=
    { stage := G_s.stage
      childA := fun j => G_A_new ⟨(), j⟩
      childB := fun j => G_B_new ⟨(), j⟩
      childA_inter_stage := fun j => by
        change SmoothModelGrope4D.bodyCarrier (G_A_new ⟨(), j⟩) ∩ _ = _
        rw [hGAn_body ⟨(), j⟩]
        exact Subset.antisymm
          ((inter_subset_inter_left _ (hGk_body_sub_childA ⟨(), j⟩)).trans (G_s.childA_inter_stage j).subset)
          (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G_kept ⟨(), j⟩)) (G_s.stage.toThickened.basisA_subset j))
      childB_inter_stage := fun j =>
        Subset.antisymm
          ((inter_subset_inter_left _ ((hGBn_body ⟨(), j⟩).trans (le_of_eq (hSB_body_eq ⟨(), j⟩).symm))).trans
            (G_s.childB_inter_stage j).subset)
          (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G_B_new ⟨(), j⟩)) (G_s.stage.toThickened.basisB_subset j))
      child_body_pw := by
        rintro (j₁ | j₁) (j₂ | j₂) hne <;> dsimp only [Sum.elim]
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G_A_new ⟨(), j₁⟩)) (SmoothModelGrope4D.bodyCarrier (G_A_new ⟨(), j₂⟩))
          rw [hGAn_body, hGAn_body]; exact hGk_pw (fun h => hne (by cases h; rfl))
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G_A_new ⟨(), j₁⟩)) (SmoothModelGrope4D.bodyCarrier (G_B_new ⟨(), j₂⟩))
          rw [hGAn_body]; exact (hGk_disj_SB ⟨(), j₁⟩ ⟨(), j₂⟩).mono_right (hGBn_body ⟨(), j₂⟩)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G_B_new ⟨(), j₁⟩)) (SmoothModelGrope4D.bodyCarrier (G_A_new ⟨(), j₂⟩))
          rw [hGAn_body]; exact (hGk_disj_SB ⟨(), j₂⟩ ⟨(), j₁⟩).symm.mono_left (hGBn_body ⟨(), j₁⟩)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (G_B_new ⟨(), j₁⟩)) (SmoothModelGrope4D.bodyCarrier (G_B_new ⟨(), j₂⟩))
          exact (hSB_pw (fun h => hne (by cases h; rfl))).mono (hGBn_body ⟨(), j₁⟩) (hGBn_body ⟨(), j₂⟩)
      child_openCaps_disj_body := by
        rintro (j | j)
        · change Disjoint (SmoothModelGrope4D.openCapsCarrier (G_A_new ⟨(), j⟩))
            (Z_stage ∪ (⋃ j' : Fin g, SmoothModelGrope4D.bodyCarrier (G_A_new ⟨(), j'⟩)) ∪
              (⋃ j' : Fin g, SmoothModelGrope4D.bodyCarrier (G_B_new ⟨(), j'⟩)))
          rw [hGAn_open ⟨(), j⟩]
          refine disjoint_iUnion_left.mpr fun ℓ => Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
          · exact (hCA4_open_Z ⟨⟨(), j⟩, ℓ⟩).mono_right subset_union_right
          · exact disjoint_iUnion_right.mpr fun j' => by
              rw [hGAn_body ⟨(), j'⟩]
              exact (hCA4_open_Z ⟨⟨(), j⟩, ℓ⟩).mono_right
                ((subset_iUnion (fun h' => SmoothModelGrope4D.bodyCarrier (G_kept h')) ⟨(), j'⟩).trans
                  (subset_union_left.trans subset_union_left))
          · exact disjoint_iUnion_right.mpr fun j' =>
              (hGBn_bodyA ⟨(), j'⟩).symm.mono_left ((image_subset_range _ _).trans
                (subset_iUnion (fun α : A_idx => Set.range (C_A4 α).disc.framing) ⟨⟨(), j⟩, ℓ⟩))
        · change Disjoint (SmoothModelGrope4D.openCapsCarrier (G_B_new ⟨(), j⟩))
            (Z_stage ∪ (⋃ j' : Fin g, SmoothModelGrope4D.bodyCarrier (G_A_new ⟨(), j'⟩)) ∪
              (⋃ j' : Fin g, SmoothModelGrope4D.bodyCarrier (G_B_new ⟨(), j'⟩)))
          refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
          · refine Disjoint.mono_left (hGBn_open ⟨(), j⟩) (Disjoint.union_left ?_ (disjoint_sdiff_left.mono_right subset_union_left))
            refine Disjoint.union_left (disjoint_iUnion_left.mpr fun l => ?_) (disjoint_iUnion_left.mpr fun l => ?_)
            · exact Set.disjoint_left.mpr fun y hy hSt => (hD1t_rng_sub_B ⟨⟨(), j⟩, l, false⟩ hy).2 (Or.inl (Or.inl (Or.inl hSt)))
            · exact Set.disjoint_left.mpr fun y hy hSt => (hD1t_rng_sub_B ⟨⟨(), j⟩, l, true⟩ hy).2 (Or.inl (Or.inl (Or.inl hSt)))
          · refine disjoint_iUnion_right.mpr fun j' => by
              rw [hGAn_body ⟨(), j'⟩]
              refine Disjoint.mono_left (hGBn_open ⟨(), j⟩) (Disjoint.union_left ?_
                (disjoint_sdiff_left.mono_right ((subset_iUnion (fun h' => SmoothModelGrope4D.bodyCarrier (G_kept h')) ⟨(), j'⟩).trans subset_union_right)))
              refine Disjoint.union_left (disjoint_iUnion_left.mpr fun l => ?_) (disjoint_iUnion_left.mpr fun l => ?_)
              · exact Set.disjoint_left.mpr fun y hy hGk => (hD1t_rng_sub_B ⟨⟨(), j⟩, l, false⟩ hy).2 (Or.inr (mem_iUnion.mpr ⟨⟨(), j'⟩, hGk⟩))
              · exact Set.disjoint_left.mpr fun y hy hGk => (hD1t_rng_sub_B ⟨⟨(), j⟩, l, true⟩ hy).2 (Or.inr (mem_iUnion.mpr ⟨⟨(), j'⟩, hGk⟩))
          · refine disjoint_iUnion_right.mpr fun j' => ?_
            by_cases hjj : j = j'
            · subst hjj; exact step1_grope_openCaps_disj_body (G_B_new ⟨(), j⟩)
            · refine Disjoint.mono_left (hGBn_open ⟨(), j⟩) (Disjoint.union_left ?_
                ((hOSB_pw (show (⟨(), j⟩ : H) ≠ ⟨(), j'⟩ from fun h => hjj (by cases h; rfl))).mono sdiff_subset
                  ((hGBn_body ⟨(), j'⟩).trans (hOSB_th ⟨(), j'⟩))))
              refine Disjoint.union_left (disjoint_iUnion_left.mpr fun l => ?_) (disjoint_iUnion_left.mpr fun l => ?_)
              · exact Disjoint.mono_left (uniEng_cap_range_sub (C_B1t ⟨⟨(), j⟩, l, false⟩)) (Disjoint.union_left
                  ((disjoint_sdiff_left.mono_left (hD1t_open (Sum.inr ⟨⟨(), j⟩, l, false⟩))).mono_right
                    (((hGBn_body ⟨(), j'⟩).trans (subset_iUnion (fun h' => (S_B h').toThickened.thickening) ⟨(), j'⟩)).trans
                      (subset_union_right.trans (subset_union_left.trans subset_union_left))))
                  ((hSB_pw (show (⟨(), j⟩ : H) ≠ ⟨(), j'⟩ from fun h => hjj (by cases h; rfl))).mono
                    (hbB_sub_SB ⟨⟨(), j⟩, l, false⟩) (hGBn_body ⟨(), j'⟩)))
              · exact Disjoint.mono_left (uniEng_cap_range_sub (C_B1t ⟨⟨(), j⟩, l, true⟩)) (Disjoint.union_left
                  ((disjoint_sdiff_left.mono_left (hD1t_open (Sum.inr ⟨⟨(), j⟩, l, true⟩))).mono_right
                    (((hGBn_body ⟨(), j'⟩).trans (subset_iUnion (fun h' => (S_B h').toThickened.thickening) ⟨(), j'⟩)).trans
                      (subset_union_right.trans (subset_union_left.trans subset_union_left))))
                  ((hSB_pw (show (⟨(), j⟩ : H) ≠ ⟨(), j'⟩ from fun h => hjj (by cases h; rfl))).mono
                    (hbB_sub_SB ⟨⟨(), j⟩, l, true⟩) (hGBn_body ⟨(), j'⟩))) }
  refine ⟨G'_s, hStage_eq, (sdiff_subset_sdiff_left hG_new_body_sub_old).trans (hBody_std ()), ?_, ?_⟩
  · refine union_subset (iUnion_subset fun j => ?_) (iUnion_subset fun j => ?_)
    · change SmoothModelGrope4D.openCapsCarrier (G_A_new ⟨(), j⟩) ⊆ U_open
      rw [hGAn_open ⟨(), j⟩]
      exact iUnion_subset fun ℓ => (image_subset_range _ _).trans (hCA4_rng_U ⟨⟨(), j⟩, ℓ⟩)
    · change SmoothModelGrope4D.openCapsCarrier (G_B_new ⟨(), j⟩) ⊆ U_open
      exact (step1_grope_openCaps_sub_caps (G_B_new ⟨(), j⟩)).trans (hGBn_capsU ⟨(), j⟩)
  · refine disjoint_iUnion_left.mpr fun j₁ => disjoint_iUnion_right.mpr fun j₂ => ?_
    change Disjoint (SmoothModelGrope4D.capsCarrier (G_A_new ⟨(), j₁⟩)) (SmoothModelGrope4D.capsCarrier (G_B_new ⟨(), j₂⟩))
    rw [hGAn_caps ⟨(), j₁⟩]
    exact (hGBn_capsA ⟨(), j₂⟩).symm.mono_left
      (iUnion_subset fun ℓ => subset_iUnion (fun α : A_idx => Set.range (C_A4 α).disc.framing) ⟨⟨(), j₁⟩, ℓ⟩)

end LocalLemma174

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniEng_local_lemma17_4
