import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Sub1Reduction4D

/-!
# Pillar 1B Direct Step 1A — Sublemma 1A.3: Lemma 17.4 `S_B` Normal Thinning & Assembly
(`OAI_SwarmP1BDirect_Step1_Sub3L17_4Thin4D`)

Proves `step1A_l17_4_thinSB_and_assemble`: given `F : Step1AL17_4PreAlign D a flipped rA rB`
together with `hOpenCapsB : ∀ k₁ k₂, Disjoint (F.G_std k₁).openCapsBCarrier (F.G_std k₂).bodyCarrier`
and `tub : Step1AL17_4Tubed F` (the actual `C_A4` family returned by `step1A_alignAndTube_of_preAlign`),
runs:
1. `step1_thinNormal_disj_closed` (`ThinCollar4D`) to shrink every `S_B h` to `S_thin h` disjoint from
   the closed union `A_cl := ⋃ α, Set.range (tub.C_A4 α).disc.framing`;
2. `step1_extendCap_to_thinNormal` (`ThinCollar4D`) + `step1_thinCollarCore_subset_surfaceBasisCoreSet`
   (`TorusPush4D`) to extend every B-cap of `S_B h` onto `S_thin h` completely disjoint from `A_cl`
   and avoiding `step1DualUnion D`, `Z_stage`, and every `G_kept h₂.bodyCarrier`;
3. `SmoothModelGrope4D.replaceLeaves` (`Depth1Prep4D`) to replace all leaf caps of `F.G_kept h` by
   `tub.C_A4`;
assembling `Step1ASepAsymFamily D a flipped (4 * rA + 3 * rB + 3) rB`!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

section Sub3ThinAndAssemble

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

/-- `step1DualUnion D = ⋃ k, range (D.Q.dual k).framing` is closed (`D.hNlf` + `D.Q.dual_sub`). -/
private lemma sub3_isClosed_dualUnion (D : P1BDirectPreparedData ε P OG) :
    IsClosed (step1DualUnion D) := by
  let : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact (D.hNlf.subset fun k => (D.Q.dual_sub k).trans interior_subset).isClosed_iUnion
    fun k => (isCompact_range (D.Q.dual k).framing.continuous).isClosed

/-- Per-handle output bundle for thinning `S_B` and extending all its `A`/`B` caps off `A_cl`. -/
private structure Step1ThinChildBOut {K' : Set M} {b_B : FramedDiskBoundary M K'}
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
/-- Helper: every point of `range C.disc.framing` lies in `C.disc.framing '' OpenD2 ∪ range b.map`. -/
private lemma sub3_cap_range_subset_open_union_bdy {K' : Set M} {b : FramedDiskBoundary M K'}
    (C : SmoothCap4D b) :
    Set.range C.disc.framing ⊆
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪ Set.range b.map := by
  rintro _ ⟨p, rfl⟩
  by_cases hlt : ‖(p.1 : Euc2)‖ < 1
  · exact Or.inl ⟨p, mem_ball_zero_iff.mpr hlt, rfl⟩
  · have h1 : ‖(p.1 : Euc2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
    let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
    exact Or.inr ⟨pa, (C.disc.agrees_boundary pa).symm⟩

omit [SecondCountableTopology M] in
/-- Single-handle thinning of a height-1 child `G_B` and extension of all its caps off `A_cl`. -/
private lemma step1A_thin_single_childB {K' : Set M} {b_B : FramedDiskBoundary M K'}
    (G_B : SmoothModelGrope4D b_B 1)
    {A_cl Z_dual W_B Z_stage Z_Gk O_h : Set M}
    (hAcl_cl : IsClosed A_cl) (hZdual_cl : IsClosed Z_dual)
    (hZstage_cl : IsClosed Z_stage) (hZGk_cl : IsClosed Z_Gk)
    (hOh_open : IsOpen O_h) (hOh_K : Disjoint O_h K')
    (hOh_sub_WB : O_h ⊆ W_B)
    (hSB_sub_Oh : G_B.stage.toThickened.thickening ⊆ O_h)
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
    Nonempty (Step1ThinChildBOut G_B A_cl Z_dual W_B Z_stage Z_Gk O_h) := by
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
  have hTor_sub_Vc (l : Fin S_B.toThickened.genus) :
      S_B.torusMap l '' modelPuncturedTorus4D ⊆ V_clear := by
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
          (if side then Set.range (G_B.childB l).disc.framing else Set.range (G_B.childA l).disc.framing) ∪
            V_clear ∧
        Disjoint (C_ext.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          S_thin.toThickened.thickening ∧
        Disjoint (Set.range C_ext.disc.framing) A_cl := by
    intro l side
    let C_old : SmoothCap4D (if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l) :=
      match side with | false => G_B.childA l | true => G_B.childB l
    have hCold_disj : Disjoint (C_old.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S_B.toThickened.thickening := by
      cases side
      · exact (G_B.child_openCaps_disj_body (Sum.inl l)).mono_right
          (subset_union_left.trans subset_union_left)
      · exact (G_B.child_openCaps_disj_body (Sum.inr l)).mono_right
          (subset_union_left.trans subset_union_left)
    have hCold_core : Disjoint (Set.range C_old.disc.core) A_cl := by
      have h := hA_disj_Ccore l side; cases side <;> exact h
    obtain ⟨C_ext, hRng, hOpen, hDisjA⟩ :=
      step1_extendCap_to_thinNormal S_B l side hδ0 hδ8 hρmax0 hρmax_half C_old hCold_disj
        A_cl hAcl_cl hCold_core (h2ρ_disj_A l)
        (hA_disj_basis.symm.mono_left (step1_thinCollarCore_subset_surfaceBasisCoreSet S_B l side hρmax0 hρ_lt1.le))
        V_clear hVc_open (hTor_sub_Vc l) (hOh_K.mono_left sdiff_subset)
    refine ⟨C_ext, fun y hy => ?_, hOpen, hDisjA⟩
    rcases hRng hy with (hC | hCol) | hV
    · left; cases side <;> exact hC
    · right
      rcases hCol with ⟨_, ⟨z, ⟨hlo, hhi, hw⟩, rfl⟩, rfl⟩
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
        cases x with
        | inl l => exact hExt_open l false
        | inr l => exact hExt_open l true }
  have hBody_eq : SmoothModelGrope4D.bodyCarrier G_thin = S_thin.toThickened.thickening :=
    step1_height1_bodyCarrier_eq_thickening G_thin
  have hCaps_sub_union : SmoothModelGrope4D.capsCarrier G_thin ⊆
      SmoothModelGrope4D.capsCarrier G_B ∪ V_clear := by
    rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨l, hl⟩
      rcases hExt_rng l false hl with hC | hV
      · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨l, hC⟩))
      · exact Or.inr hV
    · rcases mem_iUnion.mp hB with ⟨l, hl⟩
      rcases hExt_rng l true hl with hC | hV
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hC⟩))
      · exact Or.inr hV
  have hOpen_sub_caps : SmoothModelGrope4D.openCapsCarrier G_thin ⊆
      SmoothModelGrope4D.capsCarrier G_thin := by
    rintro y (hA | hB)
    · rcases mem_iUnion.mp hA with ⟨l, p, -, rfl⟩
      exact Or.inl (mem_iUnion.mpr ⟨l, p, rfl⟩)
    · rcases mem_iUnion.mp hB with ⟨l, p, -, rfl⟩
      exact Or.inr (mem_iUnion.mpr ⟨l, p, rfl⟩)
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
    hCaps_open_sub := hOpen_sub_caps.trans hCaps_sub_union }⟩

/-- **Unconditional Lemma 17.4 Post-Tubing Thinning & Assembly (`step1A_l17_4_thinSB_and_assemble`)**:
given `F : Step1AL17_4PreAlign D a flipped rA rB` with foreign open-B-cap clearance `hOpenCapsB`
and `tub : Step1AL17_4Tubed F` (from `step1A_alignAndTube_of_preAlign`), produces
`Step1ASepAsymFamily D a flipped (4 * rA + 3 * rB + 3) rB`! -/
theorem step1A_l17_4_thinSB_and_assemble
    {D : P1BDirectPreparedData ε P OG}
    {a : ℕ} {flipped : Bool} {rA rB : ℕ}
    (_hle : rB ≤ rA)
    (hbd : 2 * (4 * rA + 3 * rB + 3) + 1 ≤ 6_400_000_000)
    (F : Step1AL17_4PreAlign D a flipped rA rB)
    (hOpenCapsB : ∀ k₁ k₂ : OG.κ, Disjoint (F.G_std k₁).openCapsBCarrier (F.G_std k₂).bodyCarrier)
    (tub : Step1AL17_4Tubed F) :
    Nonempty (Step1ASepAsymFamily D a flipped (4 * rA + 3 * rB + 3) rB) := by
  classical
  let H := Σ k : OG.κ, Fin (F.G_std k).stage.toThickened.genus
  let A_idx := Σ h : H, SmoothModelGrope4D.LeafIdx (F.G_kept h)
  let rA' : ℕ := 4 * rA + 3 * rB + 3
  let Z_stage : Set M := ⋃ k : OG.κ, (F.G_std k).stage.toThickened.thickening
  let Z_dual : Set M := step1DualUnion D
  let Z_Gk : Set M := ⋃ h : H, SmoothModelGrope4D.bodyCarrier (F.G_kept h)
  let A_cl : Set M := ⋃ α : A_idx, Set.range (tub.C_A4 α).disc.framing
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace StandardHandle := inferInstance
  have hZdual_cl : IsClosed Z_dual := sub3_isClosed_dualUnion D
  have hLF_rA' : LocallyFinite (step1HopRoom D rA') := step1HopRoom_locallyFinite D hbd
  have hLF_rA : LocallyFinite (step1HopRoom D rA) :=
    step1HopRoom_locallyFinite D (by omega)
  have hZGk_cl : IsClosed Z_Gk := by
    have heq : Z_Gk = ⋃ k : OG.κ, ⋃ j : Fin (F.G_std k).stage.toThickened.genus,
        SmoothModelGrope4D.bodyCarrier (F.G_kept ⟨k, j⟩) := by
      ext y; simp [Z_Gk, H]
    rw [heq]
    exact (hLF_rA.subset fun k => iUnion_subset fun j => F.hGk_sub_hop ⟨k, j⟩).isClosed_iUnion
      fun k => (isCompact_iUnion fun j => SmoothModelGrope4D.isCompact_bodyCarrier (F.G_kept ⟨k, j⟩)).isClosed
  have hAcl_cl : IsClosed A_cl := by
    have heq : A_cl = ⋃ k : OG.κ, ⋃ j : Fin (F.G_std k).stage.toThickened.genus,
        ⋃ ℓ : SmoothModelGrope4D.LeafIdx (F.G_kept ⟨k, j⟩),
          Set.range (tub.C_A4 ⟨⟨k, j⟩, ℓ⟩).disc.framing := by
      ext y; simp [A_cl, A_idx, H]
    rw [heq]
    refine (hLF_rA'.subset fun k => iUnion_subset fun j => iUnion_subset fun ℓ =>
      tub.hCA4_sub ⟨⟨k, j⟩, ℓ⟩).isClosed_iUnion fun k => ?_
    refine (isCompact_iUnion fun j => ?_).isClosed
    have : Finite (SmoothModelGrope4D.LeafIdx (F.G_kept ⟨k, j⟩)) :=
      SmoothModelGrope4D.finite_leafIdx _
    exact isCompact_iUnion fun ℓ => isCompact_range (tub.C_A4 ⟨⟨k, j⟩, ℓ⟩).disc.framing.continuous
  have hDisj_SB_childA (h₁ h₂ : H) :
      Disjoint ((F.G_std h₁.1).childB h₁.2).stage.toThickened.thickening
        (SmoothModelGrope4D.bodyCarrier ((F.G_std h₂.1).childA h₂.2)) := by
    by_cases hk : h₁.1 = h₂.1
    · rcases h₁ with ⟨k₁, j₁⟩; rcases h₂ with ⟨k₂, j₂⟩; dsimp only at hk; subst hk
      have hpw : Disjoint (SmoothModelGrope4D.bodyCarrier ((F.G_std k₁).childB j₁))
          (SmoothModelGrope4D.bodyCarrier ((F.G_std k₁).childA j₂)) :=
        (F.G_std k₁).child_body_pw
          (show (Sum.inr j₁ : Fin _ ⊕ Fin _) ≠ Sum.inl j₂ from Sum.inr_ne_inl)
      rw [step1_height1_bodyCarrier_eq_thickening] at hpw
      exact hpw
    · exact (F.body_pw hk).mono
        (fun _ hx => subset_union_right (mem_iUnion.mpr ⟨h₁.2, by rw [step1_height1_bodyCarrier_eq_thickening]; exact hx⟩))
        (fun _ hx => subset_union_left (subset_union_right (mem_iUnion.mpr ⟨h₂.2, hx⟩)))
  have hThinB_ex : ∀ h : H,
      Nonempty (Step1ThinChildBOut ((F.G_std h.1).childB h.2) A_cl Z_dual
        (step1HopRoom D rB h.1) Z_stage Z_Gk (F.O_SB h)) := fun h =>
    step1A_thin_single_childB ((F.G_std h.1).childB h.2) hAcl_cl hZdual_cl F.hZstage_cl hZGk_cl
      (F.hOSB_open h) (F.hOSB_K h) (F.hOSB_sub_hop h) (F.hOSB_th h)
      (subset_union_right.trans (F.hChildB_sub_hop h))
      (F.hDual_B h).symm
      (disjoint_iUnion_right.mpr fun α => (tub.hCA4_core α h).symm)
      (disjoint_iUnion_right.mpr fun α => Set.disjoint_left.mpr fun y hyB hyC => by
        rcases sub3_cap_range_subset_open_union_bdy (tub.C_A4 α) hyC with hyO | hyBd
        · exact Set.disjoint_left.mp (tub.hCA4_open_Z α) hyO
            (Or.inr (mem_iUnion.mpr ⟨h.1, (F.G_std h.1).stage.toThickened.basisB_subset h.2 hyB⟩))
        · exact Set.disjoint_left.mp (F.hCA2_bdy_disj_SB α h) hyBd
            (((F.G_std h.1).childB h.2).stage.toThickened.bdry_subset hyB))
      (disjoint_iUnion_left.mpr fun α => tub.hCA4_basis α h)
      (fun l side => disjoint_iUnion_right.mpr fun α => Set.disjoint_left.mpr fun y hyCore hyC => by
        rcases sub3_cap_range_subset_open_union_bdy (tub.C_A4 α) hyC with hyO | hyBd
        · refine Set.disjoint_left.mp (tub.hCA4_open_Z α) hyO (Or.inl (F.hZforb_CBcore h l ?_))
          cases side
          · exact Or.inl hyCore
          · exact Or.inr hyCore
        · have hyA : y ∈ SmoothModelGrope4D.bodyCarrier ((F.G_std α.1.1).childA α.1.2) :=
            F.hGk_body_sub α.1 (SmoothModelGrope4D.leafBdy_subset_bodyCarrier (F.G_kept α.1) α.2 hyBd)
          have hyB_body : y ∈ (F.G_std α.1.1).bodyCarrier :=
            subset_union_left (subset_union_right (mem_iUnion.mpr ⟨α.1.2, hyA⟩))
          cases side
          · have hyFr : y ∈ Set.range (((F.G_std h.1).childB h.2).childA l).disc.framing :=
              (((F.G_std h.1).childB h.2).childA l).disc.range_core_subset hyCore
            rcases sub3_cap_range_subset_open_union_bdy (((F.G_std h.1).childB h.2).childA l) hyFr with hO | hB
            · exact Set.disjoint_left.mp (hOpenCapsB h.1 α.1.1)
                (mem_iUnion.mpr ⟨h.2, Or.inl (mem_iUnion.mpr ⟨l, hO⟩)⟩) hyB_body
            · exact Set.disjoint_left.mp (hDisj_SB_childA h α.1)
                (((F.G_std h.1).childB h.2).stage.toThickened.basisA_subset l hB) hyA
          · have hyFr : y ∈ Set.range (((F.G_std h.1).childB h.2).childB l).disc.framing :=
              (((F.G_std h.1).childB h.2).childB l).disc.range_core_subset hyCore
            rcases sub3_cap_range_subset_open_union_bdy (((F.G_std h.1).childB h.2).childB l) hyFr with hO | hB
            · exact Set.disjoint_left.mp (hOpenCapsB h.1 α.1.1)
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
      Step1ThinChildBOut ((F.G_std h.1).childB h.2) A_cl Z_dual
        (step1HopRoom D rB h.1) Z_stage Z_Gk (F.O_SB h)) :=
    ⟨fun h => Classical.choice (hThinB_ex h)⟩
  -- Build replaced `childA` per handle `h : H`.
  let repA (h : H) := (F.G_kept h).replaceLeaves (fun ℓ => tub.C_A4 ⟨h, ℓ⟩)
    (fun ℓ => (tub.hCA4_open_Z ⟨h, ℓ⟩).mono_right ((F.hZforb_Gk h).trans subset_union_left))
  have hBody_sub_std (k : OG.κ) :
      ((F.G_std k).stage.toThickened.thickening ∪
        (⋃ j, SmoothModelGrope4D.bodyCarrier (repA ⟨k, j⟩).1) ∪
        (⋃ j, SmoothModelGrope4D.bodyCarrier (ThinB ⟨k, j⟩).G_thin)) ⊆ (F.G_std k).bodyCarrier :=
    union_subset (union_subset (subset_union_left.trans subset_union_left)
      (iUnion_subset fun j _ hx => subset_union_left (subset_union_right
        (mem_iUnion.mpr ⟨j, F.hGk_body_sub ⟨k, j⟩ ((repA ⟨k, j⟩).2.1 ▸ hx)⟩))))
      (iUnion_subset fun j _ hx => subset_union_right
        (mem_iUnion.mpr ⟨j, by rw [step1_height1_bodyCarrier_eq_thickening]; exact (ThinB ⟨k, j⟩).hBody_sub hx⟩))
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
    -- Split by whether `y` is in own `ThinB ⟨k₁, j⟩` body first:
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
            rcases sub3_cap_range_subset_open_union_bdy (((F.G_std k₁).childB j).childA l) hl with hO | hBd
            · exact Or.inl (mem_iUnion.mpr ⟨j, Or.inl (mem_iUnion.mpr ⟨l, hO⟩)⟩)
            · exact Or.inr (mem_iUnion.mpr ⟨l, (((F.G_std k₁).childB j).stage.basisA_subset_bdry l hBd).1⟩)
          · rcases mem_iUnion.mp hB with ⟨l, hl⟩
            rcases sub3_cap_range_subset_open_union_bdy (((F.G_std k₁).childB j).childB l) hl with hO | hBd
            · exact Or.inl (mem_iUnion.mpr ⟨j, Or.inr (mem_iUnion.mpr ⟨l, hO⟩)⟩)
            · exact Or.inr (mem_iUnion.mpr ⟨l, (((F.G_std k₁).childB j).stage.basisB_subset_bdry l hBd).1⟩)
        rcases hOld_split with hOp | hTor
        · exact Set.disjoint_left.mp (hOpenCapsB k₁ k₂) hOp (hBody_sub_std k₂ hyB)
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
            rw [(repA ⟨k₂, j₂⟩).2.1] at hj₂
            exact Set.disjoint_left.mp (hDisj_SB_childA ⟨k₁, j⟩ ⟨k₂, j₂⟩) hySB1 (F.hGk_body_sub ⟨k₂, j₂⟩ hj₂)
          · rcases mem_iUnion.mp hB with ⟨j₂, hj₂⟩
            have hne : (⟨k₁, j⟩ : H) ≠ ⟨k₂, j₂⟩ := fun heq => by
              cases heq; exact hOwn hj₂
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
  have hRepBody (h : H) :
      SmoothModelGrope4D.bodyCarrier (repA h).1 ⊆
        SmoothModelGrope4D.bodyCarrier ((F.G_std h.1).childA h.2) := by
    rw [(repA h).2.1]
    exact F.hGk_body_sub h
  have hThinBody (h : H) :
      SmoothModelGrope4D.bodyCarrier (ThinB h).G_thin ⊆
        SmoothModelGrope4D.bodyCarrier ((F.G_std h.1).childB h.2) :=
    (ThinB h).hBody_sub.trans (le_of_eq (step1_height1_bodyCarrier_eq_thickening _).symm)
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
        refine disjoint_iUnion_right.mpr fun ℓ => Set.disjoint_left.mpr fun y hyD hyC => ?_
        rcases sub3_cap_range_subset_open_union_bdy (tub.C_A4 ⟨⟨k, j⟩, ℓ⟩) hyC with hO | hBd
        · exact Set.disjoint_left.mp (tub.hCA4_open_Z ⟨⟨k, j⟩, ℓ⟩) hO (Or.inl (F.hZforb_dual hyD))
        · exact Set.disjoint_left.mp (F.hDual_Gk ⟨k, j⟩) hyD
            (SmoothModelGrope4D.leafBdy_subset_bodyCarrier (F.G_kept ⟨k, j⟩) ℓ hBd))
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

end Sub3ThinAndAssemble

end Poincare4DModern.Core
