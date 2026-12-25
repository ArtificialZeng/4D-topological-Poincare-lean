import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_L17_5_PrepTube4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Sub1Reduction25B4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (L17.5f): Full Unconditional Closure of BKKPR Lemma 17.5 (25B)
(`OAI_SwarmP1BDirect_Step1_L17_5_Close4D`)

Completes Stage 5 of BKKPR Lemma 17.5 on top of `Step1L17_5TubedOut`:
1. Normal-thins every Stage-2 B-side surface `S_B h` via `step1_thinNormal_disj_closed` (`ThinCollar4D`)
   with `ρ h := ρ_max h / 2` (so `2 * ρ h < 1`), clearing every interior `K_inner β`, every foreign
   `G_out β.bodyCarrier`, and every `G_out β.capsCarrier`.
2. Builds globally pairwise-disjoint open collar neighborhoods `V_clear β` (`step1_l17_5_thinCollar_sides_disj`
   + `step1_locallyFinite_disjoint_open_nbhds`) inside `O_SB β.1 \ (Z_dual ∪ Z_Gk ∪ Z_stage ∪ Z_capsA_kept)`.
3. Pinched-extends every tubed height-`(a + 1)` grope `G_out β` to `S_thin β.1` via
   `step1_l17_5_extendGropeSubDisc_to_thinNormal` (`Helpers4D`).
4. Assembles `Step1ABipGropeFamily D (a + 1) (a + 2) flipped rA (rA + 4 * rB + 2)`!

Exports:
- `step1A_sub4_l17_5_raiseBSide_25B : Step1A_Sub4_L17_5_RaiseBSide_25B` (25B hop budget)
- `step1A_sub4_l17_5_raiseBSide_uncond : Step1A_Sub4_L17_5_RaiseBSide` (6.4B hop budget)
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

section L17_5Close

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

omit [SecondCountableTopology M] in
private lemma l17_5_isCompact_collarBand :
    IsCompact {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
  have hcl : IsClosed {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} :=
    (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
      ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const))
  refine (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset hcl fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [euc4ToEuc2Prod, mkEuc2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    ring
  nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2,
    hz.2.1, hz.2.2]

/-- **Stage 5 of BKKPR Lemma 17.5 (25B)**: thins every `S_B h`, extends every tubed grope
`G_out β` across the thin collar, and assembles `Step1ABipGropeFamily D (a + 1) (a + 2)`. -/
theorem step1_l17_5_thin_extend_assemble {D : P1BDirectPreparedData ε P OG}
    {a : ℕ} {flipped : Bool} {rA rB : ℕ}
    (h25B : 2 * (rA + 4 * rB + 2) + 1 ≤ 25_000_000_000)
    (E : Step1L17_5SepStdExt D a flipped rA rB)
    (T : Step1L17_5TubedOut E) :
    Nonempty (Step1ABipGropeFamily D (a + 1) (a + 2) flipped rA (rA + 4 * rB + 2)) := by
  classical
  have hlfA : LocallyFinite (step1HopRoom D rA) := step1HopRoom_locallyFinite_25B D (by omega)
  have hlfB : LocallyFinite (step1HopRoom D rB) := step1HopRoom_locallyFinite_25B D (by omega)
  have hlfOut : LocallyFinite (step1HopRoom D (rA + 4 * rB + 2)) :=
    step1HopRoom_locallyFinite_25B D h25B
  let H := L17_5HandleIdx E
  let S_B := L17_5SB E
  let B := L17_5CapIdx E
  let b_sub (β : B) : FramedDiskBoundary M OG.obstacleW :=
    (L17_5OrigBdy E β).subDisc l17_5_abs_zero_le (T.hη0 β) (T.hη32 β)
  have hb_sub_sub_orig (β : B) : Set.range (b_sub β).map ⊆ Set.range (L17_5OrigBdy E β).map :=
    Set.range_comp_subset_range _ (L17_5OrigBdy E β).map
  have hLF_H_rA : LocallyFinite (fun h : H => step1HopRoom D rA h.1) :=
    step1_locallyFinite_sigma_of_finite hlfA fun _ => inferInstance
  have hLF_H_rB : LocallyFinite (fun h : H => step1HopRoom D rB h.1) :=
    step1_locallyFinite_sigma_of_finite hlfB fun _ => inferInstance
  have hLF_B_rB : LocallyFinite (fun β : B => step1HopRoom D rB β.1.1) :=
    step1_locallyFinite_sigma_of_finite hLF_H_rB fun _ => inferInstance
  have hLF_H_out : LocallyFinite (fun h : H => step1HopRoom D (rA + 4 * rB + 2) h.1) :=
    step1_locallyFinite_sigma_of_finite hlfOut fun _ => inferInstance
  have hLF_B_out : LocallyFinite (fun β : B => step1HopRoom D (rA + 4 * rB + 2) β.1.1) :=
    step1_locallyFinite_sigma_of_finite hLF_H_out fun _ => inferInstance
  have hW_lf := step1_l17_5_hopRoom_union_bdy_lf D hlfA
  -- Global closed forbidden sets for Stage 5.
  let Z_dual : Set M := step1DualUnion D
  let Z_Gk : Set M := ⋃ h : H, SmoothModelGrope4D.bodyCarrier (E.G_kept h)
  let Z_stage : Set M := ⋃ k : OG.κ, (E.G k).stage.toThickened.thickening
  let Z_capsAk : Set M := ⋃ h : H, SmoothModelGrope4D.capsCarrier (E.G_kept h)
  let Z_glob : Set M := Z_dual ∪ Z_Gk ∪ Z_stage ∪ Z_capsAk
  have hZdual_cl : IsClosed Z_dual := step1A_sub2_isClosed_dualUnion D
  have hZGk_cl : IsClosed Z_Gk :=
    (hLF_H_rA.subset fun h => (E.hGk_b h).trans (subset_union_left.trans (E.childA_sub h.1 h.2))).isClosed_iUnion
      fun h => (SmoothModelGrope4D.isCompact_bodyCarrier (E.G_kept h)).isClosed
  have hZstage_cl : IsClosed Z_stage :=
    (hW_lf.subset fun k y hy => by
      by_cases hb : y ∈ Set.range (OG.b_W k).map
      · exact Or.inr hb
      · exact Or.inl (step1BaseRoom_subset_hopRoom D rA k
          (step1A_sub2_stage_sdiff_bdy_sub_baseRoom D flipped k ⟨E.stage_eq k ▸ hy, hb⟩))).isClosed_iUnion
      fun k => (E.G k).stage.toThickened.isCompact_thickening.isClosed
  have hZcapsAk_cl : IsClosed Z_capsAk :=
    (hLF_H_rA.subset fun h => (E.hGk_c h).trans (subset_union_right.trans (E.childA_sub h.1 h.2))).isClosed_iUnion
      fun h => (step1_isCompact_gropeCaps (E.G_kept h)).isClosed
  have hZglob_cl : IsClosed Z_glob := ((hZdual_cl.union hZGk_cl).union hZstage_cl).union hZcapsAk_cl
  have hZglob_sub_Zbase : Z_glob ⊆ l17_5ZBase E := by
    rintro y (((hD | hG) | hSt) | hC)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hD)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hG)))
    · exact Or.inl (Or.inl (Or.inr hSt))
    · rcases mem_iUnion.mp hC with ⟨h, hh⟩
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨h.1, mem_iUnion.mpr ⟨h.2, E.hGk_c h hh⟩⟩))
  have hGout_body_disj_Zglob (β : B) : Disjoint (SmoothModelGrope4D.bodyCarrier (T.G_out β)) Z_glob := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
      (T.hGout_body_disj_dual β)
      (disjoint_iUnion_right.mpr fun h => T.hGout_body_disj_Gk β h))
      (disjoint_iUnion_right.mpr fun k => T.hGout_body_disj_stage β k)) ?_
    refine disjoint_iUnion_right.mpr fun h => Disjoint.mono_right (l17_5_grope_caps_sub_open_union_body (E.G_kept h)) ?_
    refine Disjoint.union_right ?_ (T.hGout_body_disj_Gk β h)
    exact (T.hGout_body_disj_openA β h.1).mono_right
      ((E.hGk_o h).trans (subset_iUnion (fun j => SmoothModelGrope4D.openCapsCarrier ((E.G h.1).childA j)) h.2))
  -- Step 1: Normal-thin each `S_B h` avoiding `A_cl h` with `ρ h := ρ_max h / 2` (so `2 * ρ h < 1`).
  let K_inner (β : B) : Set M :=
    (SmoothModelGrope4D.bodyCarrier (T.G_out β) ∩ (S_B β.1).toThickened.thickening) \ Set.range (b_sub β).map
  let A_cl (h : H) : Set M :=
    (⋃ β : B, if β.1 = h then K_inner β else SmoothModelGrope4D.bodyCarrier (T.G_out β)) ∪
    (⋃ β : B, SmoothModelGrope4D.capsCarrier (T.G_out β))
  have hThin_ex : ∀ h : H,
      ∃ (δ_col ρ_max : ℝ) (hδ0 : 0 < δ_col) (hδ8 : δ_col ≤ 1 / 8)
        (_hρmax0 : 0 < ρ_max) (hρmax_half : ρ_max ≤ 1 / 2),
        ∀ (ρ : ℝ) (hρ0 : 0 < ρ) (hρ_le : ρ ≤ ρ_max),
          let S_thin := (S_B h).thinNormal ρ hρ0 (by linarith)
            (step1_collarFixedThinScalar δ_col ρ) (contDiff_step1_collarFixedThinScalar δ_col ρ)
            (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).1)
            (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).2)
            (step1_collarFixedThinScalar_bdy hδ0 (by linarith))
            (step1_collarFixedThinScalar_seam (S_B h).genus_pos hδ0 hδ8)
          Disjoint S_thin.toThickened.thickening (A_cl h) ∧
          (∀ l : Fin (S_B h).toThickened.genus,
            Disjoint ((S_B h).torusMap l '' {z ∈ modelPuncturedTorus4D | ‖torusThickInvV z‖ ≤ 2 * ρ}) (A_cl h)) := by
    intro h
    have hAcl_cl : IsClosed (A_cl h) := by
      refine IsClosed.union ?_ ?_
      · refine (hLF_B_out.subset fun β => ?_).isClosed_iUnion fun β => ?_
        · split_ifs
          · exact (sdiff_subset.trans inter_subset_left).trans (T.hGout_body_sub β)
          · exact T.hGout_body_sub β
        · split_ifs
          · exact T.hGout_Kinner_cl β β.1
          · exact (SmoothModelGrope4D.isCompact_bodyCarrier (T.G_out β)).isClosed
      · exact (hLF_B_out.subset T.hGout_caps_sub).isClosed_iUnion
          fun β => (step1_isCompact_gropeCaps (T.G_out β)).isClosed
    have hAcl_core : Disjoint (S_B h).toThickened.coreSurface (A_cl h) :=
      Disjoint.union_right
        (disjoint_iUnion_right.mpr fun β => by
          split_ifs
          · exact (T.hGout_body_disj_core β h).symm.mono_right (sdiff_subset.trans inter_subset_left)
          · exact (T.hGout_body_disj_core β h).symm)
        (disjoint_iUnion_right.mpr fun β => (T.hGout_caps_disj_core β h).symm)
    have hAcl_bdy : Disjoint (Set.range ((E.G h.1).stage.toThickened.basisB h.2).map) (A_cl h) := by
      have hb_sub_st : Set.range ((E.G h.1).stage.toThickened.basisB h.2).map ⊆
          (E.G h.1).stage.toThickened.thickening := (E.G h.1).stage.toThickened.basisB_subset h.2
      refine Disjoint.union_right
        (disjoint_iUnion_right.mpr fun β => by
          split_ifs
          · exact (T.hGout_body_disj_stage β h.1).symm.mono hb_sub_st (sdiff_subset.trans inter_subset_left)
          · exact (T.hGout_body_disj_stage β h.1).symm.mono_left hb_sub_st)
        (disjoint_iUnion_right.mpr fun β => (T.hGout_caps_disj_stage β h.1).symm.mono_left hb_sub_st)
    exact step1_thinNormal_disj_closed (S_B h) (A_cl h) hAcl_cl hAcl_core hAcl_bdy
  choose δ_col ρ_max hδ0 hδ8 hρmax0 hρmax_half hThinProp using hThin_ex
  let ρ (h : H) : ℝ := ρ_max h / 2
  have hρ0 (h : H) : 0 < ρ h := half_pos (hρmax0 h)
  have hρ_le (h : H) : ρ h ≤ ρ_max h := half_le_self (hρmax0 h).le
  have hρ_half (h : H) : ρ h ≤ 1 / 2 := (hρ_le h).trans (hρmax_half h)
  have hρ_lt1 (h : H) : ρ h < 1 := by linarith [hρ_half h]
  have h2ρ_lt1 (h : H) : 2 * ρ h < 1 := by
    have : 2 * ρ h = ρ_max h := by dsimp only [ρ]; ring
    linarith [hρmax_half h]
  let S_thin (h : H) : SmoothModelSurfaceStage4D ((E.G h.1).stage.toThickened.basisB h.2) :=
    (S_B h).thinNormal (ρ h) (hρ0 h) (by linarith [hρ_half h])
      (step1_collarFixedThinScalar (δ_col h) (ρ h)) (contDiff_step1_collarFixedThinScalar (δ_col h) (ρ h))
      (fun u => (step1_collarFixedThinScalar_bounds (by linarith [hρ_half h]) u).1)
      (fun u => (step1_collarFixedThinScalar_bounds (by linarith [hρ_half h]) u).2)
      (step1_collarFixedThinScalar_bdy (hδ0 h) (by linarith [hδ8 h]))
      (step1_collarFixedThinScalar_seam (S_B h).genus_pos (hδ0 h) (hδ8 h))
  have hSthin_disj_A (h : H) : Disjoint (S_thin h).toThickened.thickening (A_cl h) :=
    (hThinProp h (ρ h) (hρ0 h) (hρ_le h)).1
  have h2ρ_disj_A (h : H) (l : Fin (S_B h).toThickened.genus) :
      Disjoint ((S_B h).torusMap l '' {z ∈ modelPuncturedTorus4D | ‖torusThickInvV z‖ ≤ 2 * ρ h}) (A_cl h) :=
    (hThinProp h (ρ h) (hρ0 h) (hρ_le h)).2 l
  have hSthin_sub_SB (h : H) : (S_thin h).toThickened.thickening ⊆ (S_B h).toThickened.thickening :=
    (S_B h).thinNormal_thickening_subset (ρ h) (hρ0 h) (by linarith [hρ_half h]) _ _ _ _ _ _
  -- Step 2: Pairwise-disjoint open collar neighborhoods `V_clear β ⊆ T.O_SB β.1 \ Z_glob`.
  let Band : Set Euc4 :=
    {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  let Col (β : B) : Set M :=
    (S_B β.1).torusMap β.2.1 '' (thinCollarModel4D (ρ β.1) β.2.2 '' Band)
  have hCol_sub_tor (β : B) : Col β ⊆ (S_B β.1).torusMap β.2.1 '' modelPuncturedTorus4D := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, thinCollarModel4D_mem_torus (hρ0 β.1) (hρ_lt1 β.1) β.2.2 hz.1 hz.2.1 hz.2.2, rfl⟩
  have hCol_sub_SB (β : B) : Col β ⊆ (S_B β.1).toThickened.thickening := fun y hy => by
    rw [(S_B β.1).thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨β.2.1, hCol_sub_tor β hy⟩)
  have hCol_cpt (β : B) : IsCompact (Col β) := by
    have hBand_dom : Band ⊆ thinCollarDom (ρ β.1) := fun _ hz =>
      thinCollarDom_of_band (hρ0 β.1) (hρ_lt1 β.1) hz.1 hz.2.1 hz.2.2
    have hMid_cpt : IsCompact (thinCollarModel4D (ρ β.1) β.2.2 '' Band) :=
      l17_5_isCompact_collarBand.image_of_continuousOn
        ((thinCollarModel4D_contDiffOn (ρ β.1) β.2.2).continuousOn.mono hBand_dom)
    exact hMid_cpt.image_of_continuousOn
      (((S_B β.1).contMDiffOn_torusMap β.2.1).continuousOn.mono fun _ ⟨z, hz, hEq⟩ =>
        hEq ▸ (S_B β.1).torus_subset_dom β.2.1
          (thinCollarModel4D_mem_torus (hρ0 β.1) (hρ_lt1 β.1) β.2.2 hz.1 hz.2.1 hz.2.2))
  have hCol_pw : Pairwise fun β₁ β₂ : B => Disjoint (Col β₁) (Col β₂) := by
    intro β₁ β₂ hne
    by_cases hh : β₁.1 = β₂.1
    · rcases β₁ with ⟨h, l₁, s₁⟩; rcases β₂ with ⟨h₂, l₂, s₂⟩; dsimp only at hh; subst hh
      by_cases hl : l₁ = l₂
      · subst hl
        have hs : s₁ ≠ s₂ := fun heq => hne (by subst heq; rfl)
        rw [Set.disjoint_left]
        rintro _ ⟨_, ⟨z₁, hz₁, rfl⟩, rfl⟩ ⟨_, ⟨z₂, hz₂, rfl⟩, hEq⟩
        have hm1 := thinCollarModel4D_mem_torus (hρ0 h) (hρ_lt1 h) s₁ hz₁.1 hz₁.2.1 hz₁.2.2
        have hm2 := thinCollarModel4D_mem_torus (hρ0 h) (hρ_lt1 h) s₂ hz₂.1 hz₂.2.1 hz₂.2.2
        have hzw := (S_B h).injOn_torus l₁ hm2 hm1 hEq
        cases s₁ <;> cases s₂
        · exact hs rfl
        · exact Set.disjoint_left.mp (step1_l17_5_thinCollar_sides_disj (hρ0 h) (hρ_lt1 h))
            ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hzw⟩
        · exact Set.disjoint_left.mp (step1_l17_5_thinCollar_sides_disj (hρ0 h) (hρ_lt1 h))
            ⟨z₂, hz₂, rfl⟩ ⟨z₁, hz₁, hzw.symm⟩
        · exact hs rfl
      · exact ((S_B h).torus_pw_disjoint hl).mono (hCol_sub_tor ⟨h, l₁, s₁⟩) (hCol_sub_tor ⟨h, l₂, s₂⟩)
    · exact (l17_5_SB_pw E hh).mono (hCol_sub_SB β₁) (hCol_sub_SB β₂)
  let U_col (β : B) : Set M := T.O_SB β.1 \ Z_glob
  obtain ⟨V_clear, hVclear_open, hVclear_col, hVclear_sub, hVclear_pw⟩ :=
    step1_locallyFinite_disjoint_open_nbhds Col U_col hCol_cpt
      (fun β => (T.hOSB_open β.1).sdiff hZglob_cl)
      (fun β y hy => ⟨T.hOSB_th β.1 (hCol_sub_SB β hy),
        Set.disjoint_left.mp ((l17_5_Zbase_disj_tor E β.1 β.2.1).symm.mono_right hZglob_sub_Zbase)
          (hCol_sub_tor β hy)⟩)
      hCol_pw (hLF_B_rB.subset fun β => (hCol_sub_SB β).trans (l17_5_SB_sub_rB E β.1))
  -- Step 3: Pinched extension of every `T.G_out β` to `S_thin β.1`.
  let A_ext (β : B) : Set M :=
    (⋃ β' : B, if β' = β then ∅
      else SmoothModelGrope4D.bodyCarrier (T.G_out β') ∪ SmoothModelGrope4D.capsCarrier (T.G_out β')) ∪ Z_glob
  have hGext_ex : ∀ β : B,
      ∃ G_ext : SmoothModelGrope4D (if β.2.2 then (S_thin β.1).toThickened.basisB β.2.1
          else (S_thin β.1).toThickened.basisA β.2.1) (a + 1),
        SmoothModelGrope4D.bodyCarrier G_ext ⊆ SmoothModelGrope4D.bodyCarrier (T.G_out β) ∪ V_clear β ∧
        SmoothModelGrope4D.capsCarrier G_ext ⊆ SmoothModelGrope4D.capsCarrier (T.G_out β) ∧
        SmoothModelGrope4D.openCapsCarrier G_ext ⊆ SmoothModelGrope4D.openCapsCarrier (T.G_out β) ∧
        SmoothModelGrope4D.bodyCarrier G_ext ∩ (S_thin β.1).toThickened.thickening =
          Set.range (if β.2.2 then (S_thin β.1).toThickened.basisB β.2.1
            else (S_thin β.1).toThickened.basisA β.2.1).map ∧
        Disjoint (SmoothModelGrope4D.bodyCarrier G_ext) (A_ext β) := by
    intro β
    let h := β.1
    let l := β.2.1
    let side := β.2.2
    have hAext_cl : IsClosed (A_ext β) := by
      refine IsClosed.union ?_ hZglob_cl
      refine (hLF_B_out.subset fun β' => ?_).isClosed_iUnion fun β' => ?_
      · split_ifs
        · exact empty_subset _
        · exact union_subset (T.hGout_body_sub β') (T.hGout_caps_sub β')
      · split_ifs
        · exact isClosed_empty
        · exact (SmoothModelGrope4D.isCompact_bodyCarrier (T.G_out β')).isClosed.union
            (step1_isCompact_gropeCaps (T.G_out β')).isClosed
    have hAext_disj_G : Disjoint (SmoothModelGrope4D.bodyCarrier (T.G_out β)) (A_ext β) := by
      refine Disjoint.union_right (disjoint_iUnion_right.mpr fun β' => ?_) (hGout_body_disj_Zglob β)
      split_ifs with hEq
      · exact disjoint_empty _
      · refine Disjoint.union_right (T.hGout_pw (Ne.symm hEq)) ?_
        exact Disjoint.mono_right (l17_5_grope_caps_sub_open_union_body (T.G_out β'))
          (Disjoint.union_right (T.hGout_open_disj_body β' β).symm (T.hGout_pw (Ne.symm hEq)))
    have hAext_2ρ : Disjoint ((S_B h).torusMap l '' {z ∈ modelPuncturedTorus4D | ‖torusThickInvV z‖ ≤ 2 * ρ h})
        (A_ext β) := by
      refine Disjoint.union_right (disjoint_iUnion_right.mpr fun β' => ?_) ?_
      · split_ifs with hEq
        · exact disjoint_empty _
        · refine Disjoint.union_right ?_ ((h2ρ_disj_A h l).mono_right
            (subset_union_right.trans' (subset_iUnion (fun γ => SmoothModelGrope4D.capsCarrier (T.G_out γ)) β')))
          by_cases hh' : β'.1 = h
          · rw [Set.disjoint_left]; intro y hy2ρ hyG
            by_cases hb : y ∈ Set.range (b_sub β').map
            · rcases β' with ⟨h', l', s'⟩; dsimp only at hh'; subst hh'
              exact Set.disjoint_left.mp
                (step1_l17_5_basis_disj_shell_lt1 (S_B h) l' l s' (h2ρ_lt1 h))
                (hb_sub_sub_orig ⟨h, l', s'⟩ hb) hy2ρ
            · have hySB : y ∈ (S_B β'.1).toThickened.thickening := by
                rw [hh', (S_B h).thickening_eq]
                rcases hy2ρ with ⟨z, ⟨hzM, _⟩, rfl⟩
                exact Or.inr (mem_iUnion.mpr ⟨l, z, hzM, rfl⟩)
              exact Set.disjoint_left.mp (h2ρ_disj_A h l) hy2ρ
                (Or.inl (mem_iUnion.mpr ⟨β', by simp only [hh', ↓reduceIte]; exact ⟨⟨hyG, hySB⟩, hb⟩⟩))
          · exact (h2ρ_disj_A h l).mono_right fun y hy =>
              Or.inl (mem_iUnion.mpr ⟨β', by simp only [hh', ↓reduceIte]; exact hy⟩)
      · exact ((l17_5_Zbase_disj_tor E h l).symm.mono_right hZglob_sub_Zbase).mono_left
          (image_mono (by exact fun _ hz => hz.1))
    let ColCore : Set M := (S_B h).torusMap l '' (thinCollarModel4D (ρ h) side ''
      {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ (euc4ToEuc2Prod z).2 = 0})
    have hCC_sub_Col : ColCore ⊆ Col β :=
      image_mono (image_mono (by exact fun _ hz => ⟨hz.1, hz.2.1, by rw [hz.2.2, norm_zero]; norm_num⟩))
    have hCC_sub_basis : ColCore ⊆ step1_surfaceBasisCoreSet (S_B h) :=
      step1_thinCollarCore_subset_surfaceBasisCoreSet (S_B h) l side (hρ0 h) (hρ_lt1 h).le
    have hAext_colCore : Disjoint ColCore (A_ext β) := by
      refine Disjoint.union_right (disjoint_iUnion_right.mpr fun β' => ?_) ?_
      · split_ifs with hEq
        · exact disjoint_empty _
        · refine Disjoint.union_right ?_ ((T.hGout_caps_disj_basis β' h).symm.mono_left hCC_sub_basis)
          rw [Set.disjoint_left]; intro y hyCC hyG
          by_cases hb : y ∈ Set.range (b_sub β').map
          · by_cases hh' : β'.1 = h
            · rcases β with ⟨h0, l0, s0⟩; rcases β' with ⟨h', l', s'⟩
              dsimp only [h, l, side] at hh' hEq hyCC ⊢
              subst hh'
              by_cases hl' : l' = l0
              · subst hl'
                have hs' : s' = !s0 := by cases s0 <;> cases s' <;> simp_all
                have hdisj := l17_5_thinCollar_disj_otherBasis (S_B h') l' s0 (hρ0 h') (hρ_lt1 h')
                have hmem : y ∈ Set.range (if !s0 then (S_B h').toThickened.basisB l'
                    else (S_B h').toThickened.basisA l').map := by
                  rw [← hs']; exact hb_sub_sub_orig ⟨h', l', s'⟩ hb
                exact Set.disjoint_left.mp hdisj (hCC_sub_Col hyCC) hmem
              · exact Set.disjoint_left.mp ((S_B h').torus_pw_disjoint hl')
                  (l17_5_bOrig_sub_tor E ⟨h', l', s'⟩ (hb_sub_sub_orig ⟨h', l', s'⟩ hb))
                  (hCol_sub_tor ⟨h', l0, s0⟩ (hCC_sub_Col hyCC))
            · exact Set.disjoint_left.mp (l17_5_SB_pw E hh')
                (l17_5_bOrig_sub_SB E β' (hb_sub_sub_orig β' hb)) (hCol_sub_SB β (hCC_sub_Col hyCC))
          · exact Set.disjoint_left.mp (T.hGout_sdiff_disj_basis β' h) ⟨hyG, hb⟩ (hCC_sub_basis hyCC)
      · exact ((l17_5_Zbase_disj_tor E h l).symm.mono_right hZglob_sub_Zbase).mono_left
          (hCC_sub_Col.trans (hCol_sub_tor β))
    have hKinner_sub_A : K_inner β ⊆ A_cl h := fun y hy =>
      Or.inl (mem_iUnion.mpr ⟨β, by simp only [h, ↓reduceIte]; exact hy⟩)
    have hCaps_sub_A : SmoothModelGrope4D.capsCarrier (T.G_out β) ⊆ A_cl h := fun y hy =>
      Or.inr (mem_iUnion.mpr ⟨β, hy⟩)
    exact step1_l17_5_extendGropeSubDisc_to_thinNormal (S_B h) l side
      (hδ0 h) (hδ8 h) (hρ0 h) (hρ_half h) (T.hη0 β) (T.hη32 β) (T.G_out β)
      (T.hGout_Kinner_cl β h)
      ((hSthin_disj_A h).mono_right hKinner_sub_A)
      ((h2ρ_disj_A h l).mono_right hKinner_sub_A)
      ((T.hGout_sdiff_disj_basis β h).symm.mono hCC_sub_basis (sdiff_subset_sdiff_left inter_subset_left))
      ((h2ρ_disj_A h l).mono_right hCaps_sub_A)
      ((T.hGout_caps_disj_basis β h).symm.mono_left hCC_sub_basis)
      (A_ext β) hAext_cl hAext_disj_G hAext_2ρ hAext_colCore
      (V_clear β) (hVclear_open β) (hVclear_col β)
      ((T.hOSB_K h).mono_left ((hVclear_sub β).trans sdiff_subset))
  choose G_ext hGext_body hGext_caps hGext_open hGext_inter hGext_disjA using hGext_ex
  -- Global pairwise disjointness of `G_ext β.bodyCarrier` and clearance of `S_thin h` & `Z_glob`.
  have hGext_pw : Pairwise fun β₁ β₂ : B =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_ext β₁)) (SmoothModelGrope4D.bodyCarrier (G_ext β₂)) := by
    intro β₁ β₂ hne
    rw [Set.disjoint_left]; intro y hy1 hy2
    rcases hGext_body β₁ hy1 with hG1 | hV1
    · exact Set.disjoint_left.mp (hGext_disjA β₂) hy2
        (Or.inl (mem_iUnion.mpr ⟨β₁, by simp only [hne, ↓reduceIte]; exact Or.inl hG1⟩))
    · rcases hGext_body β₂ hy2 with hG2 | hV2
      · exact Set.disjoint_left.mp (hGext_disjA β₁) hy1
          (Or.inl (mem_iUnion.mpr ⟨β₂, by simp only [hne.symm, ↓reduceIte]; exact Or.inl hG2⟩))
      · exact Set.disjoint_left.mp (hVclear_pw hne) hV1 hV2
  have hGext_disj_otherSthin (β : B) (h : H) (hne : β.1 ≠ h) :
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_ext β)) (S_thin h).toThickened.thickening := by
    refine Disjoint.mono_left (hGext_body β) (Disjoint.union_left ?_ ?_)
    · exact (hSthin_disj_A h).symm.mono_left fun y hy =>
        Or.inl (mem_iUnion.mpr ⟨β, by simp only [hne, ↓reduceIte]; exact hy⟩)
    · exact (T.hOSB_pw hne).mono ((hVclear_sub β).trans sdiff_subset)
        ((hSthin_sub_SB h).trans (T.hOSB_th h))
  have hGext_open_disj_Gext (β₁ β₂ : B) :
      Disjoint (SmoothModelGrope4D.openCapsCarrier (G_ext β₁)) (SmoothModelGrope4D.bodyCarrier (G_ext β₂)) := by
    by_cases hEq : β₁ = β₂
    · subst hEq; exact step1_grope_openCaps_disj_body (G_ext β₁)
    · exact (hGext_disjA β₂).symm.mono_left fun y hy =>
        Or.inl (mem_iUnion.mpr ⟨β₁, by
          simp only [hEq, ↓reduceIte]
          exact Or.inr (step1_grope_openCaps_sub_caps (T.G_out β₁) (hGext_open β₁ hy))⟩)
  have hGext_open_disj_Sthin (β : B) (h : H) :
      Disjoint (SmoothModelGrope4D.openCapsCarrier (G_ext β)) (S_thin h).toThickened.thickening :=
    (hSthin_disj_A h).symm.mono_left fun y hy =>
      Or.inr (mem_iUnion.mpr ⟨β, step1_grope_openCaps_sub_caps (T.G_out β) (hGext_open β hy)⟩)
  have hGext_sub_out (β : B) :
      SmoothModelGrope4D.bodyCarrier (G_ext β) ⊆ step1HopRoom D (rA + 4 * rB + 2) β.1.1 :=
    (hGext_body β).trans (union_subset (T.hGout_body_sub β)
      (((hVclear_sub β).trans sdiff_subset).trans ((T.hOSB_sub_rB β.1).trans (step1HopRoom_mono D (by omega) β.1.1))))
  -- Step 4: Assemble height-`(a + 2)` B-children `G_B_new h` and `(a + 1, a + 2)` family `G_new k`.
  let G_B_new (h : H) : SmoothModelGrope4D ((E.G h.1).stage.toThickened.basisB h.2) (a + 2) :=
    { stage := S_thin h
      childA := fun l => G_ext ⟨h, l, false⟩
      childB := fun l => G_ext ⟨h, l, true⟩
      childA_inter_stage := fun l => hGext_inter ⟨h, l, false⟩
      childB_inter_stage := fun l => hGext_inter ⟨h, l, true⟩
      child_body_pw := fun x y hxy => by
        cases x <;> cases y <;> simp only [Sum.elim_inl, Sum.elim_inr]
        · exact hGext_pw fun heq => hxy (by cases heq; rfl)
        · exact hGext_pw fun heq => by cases heq
        · exact hGext_pw fun heq => by cases heq
        · exact hGext_pw fun heq => hxy (by cases heq; rfl)
      child_openCaps_disj_body := fun x => by
        cases x with
        | inl l =>
          refine Disjoint.union_right (Disjoint.union_right (hGext_open_disj_Sthin ⟨h, l, false⟩ h)
            (disjoint_iUnion_right.mpr fun l' => hGext_open_disj_Gext ⟨h, l, false⟩ ⟨h, l', false⟩))
            (disjoint_iUnion_right.mpr fun l' => hGext_open_disj_Gext ⟨h, l, false⟩ ⟨h, l', true⟩)
        | inr l =>
          refine Disjoint.union_right (Disjoint.union_right (hGext_open_disj_Sthin ⟨h, l, true⟩ h)
            (disjoint_iUnion_right.mpr fun l' => hGext_open_disj_Gext ⟨h, l, true⟩ ⟨h, l', false⟩))
            (disjoint_iUnion_right.mpr fun l' => hGext_open_disj_Gext ⟨h, l, true⟩ ⟨h, l', true⟩) }
  have hGBnew_body_disj_stage (h : H) (k : OG.κ) (hne : h.1 ≠ k) :
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_B_new h)) (E.G k).stage.toThickened.thickening :=
    Disjoint.union_left (Disjoint.union_left
      ((E.body_pw hne).mono
        ((hSthin_sub_SB h).trans ((le_of_eq (step1_height1_bodyCarrier_eq_thickening _).symm).trans
          ((subset_iUnion (fun j => SmoothModelGrope4D.bodyCarrier ((E.G h.1).childB j)) h.2).trans subset_union_right)))
        (subset_union_left.trans subset_union_left))
      (disjoint_iUnion_left.mpr fun l => (hGext_disjA ⟨h, l, false⟩).mono_right
        fun _ hy => Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, hy⟩)))))
      (disjoint_iUnion_left.mpr fun l => (hGext_disjA ⟨h, l, true⟩).mono_right
        fun _ hy => Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, hy⟩))))
  have hGBnew_body_disj_Gk (h₁ h₂ : H) :
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_B_new h₁)) (SmoothModelGrope4D.bodyCarrier (E.G_kept h₂)) :=
    Disjoint.union_left (Disjoint.union_left
      ((l17_5_childA_disj_SB E h₂ h₁).symm.mono (hSthin_sub_SB h₁) (E.hGk_b h₂))
      (disjoint_iUnion_left.mpr fun l => (hGext_disjA ⟨h₁, l, false⟩).mono_right
        fun _ hy => Or.inr (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨h₂, hy⟩))))))
      (disjoint_iUnion_left.mpr fun l => (hGext_disjA ⟨h₁, l, true⟩).mono_right
        fun _ hy => Or.inr (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨h₂, hy⟩)))))
  have hGBnew_body_pw : Pairwise fun h₁ h₂ : H =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_B_new h₁)) (SmoothModelGrope4D.bodyCarrier (G_B_new h₂)) := by
    intro h₁ h₂ hne
    refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
    · refine Disjoint.union_right (Disjoint.union_right
        ((l17_5_SB_pw E hne).mono (hSthin_sub_SB h₁) (hSthin_sub_SB h₂))
        (disjoint_iUnion_right.mpr fun l => (hGext_disj_otherSthin ⟨h₂, l, false⟩ h₁ hne.symm).symm))
        (disjoint_iUnion_right.mpr fun l => (hGext_disj_otherSthin ⟨h₂, l, true⟩ h₁ hne.symm).symm)
    · refine disjoint_iUnion_left.mpr fun l₁ => Disjoint.union_right (Disjoint.union_right
        (hGext_disj_otherSthin ⟨h₁, l₁, false⟩ h₂ hne)
        (disjoint_iUnion_right.mpr fun l₂ => hGext_pw fun heq => hne (congrArg Sigma.fst heq)))
        (disjoint_iUnion_right.mpr fun l₂ => hGext_pw fun heq => hne (congrArg Sigma.fst heq))
    · refine disjoint_iUnion_left.mpr fun l₁ => Disjoint.union_right (Disjoint.union_right
        (hGext_disj_otherSthin ⟨h₁, l₁, true⟩ h₂ hne)
        (disjoint_iUnion_right.mpr fun l₂ => hGext_pw fun heq => hne (congrArg Sigma.fst heq)))
        (disjoint_iUnion_right.mpr fun l₂ => hGext_pw fun heq => hne (congrArg Sigma.fst heq))
  have hGk_pw : Pairwise fun h₁ h₂ : H =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (E.G_kept h₁)) (SmoothModelGrope4D.bodyCarrier (E.G_kept h₂)) := by
    intro h₁ h₂ hne
    by_cases hk : h₁.1 = h₂.1
    · rcases h₁ with ⟨k, j₁⟩; rcases h₂ with ⟨k₂, j₂⟩; dsimp only at hk; subst hk
      have hj : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
      exact ((E.G k).child_body_pw (show (Sum.inl j₁ : Fin _ ⊕ Fin _) ≠ Sum.inl j₂ from fun h => hj (Sum.inl.inj h))).mono
        (E.hGk_b ⟨k, j₁⟩) (E.hGk_b ⟨k, j₂⟩)
    · exact (E.body_pw hk).mono
        ((E.hGk_b h₁).trans (((subset_iUnion (fun j => SmoothModelGrope4D.bodyCarrier ((E.G h₁.1).childA j)) h₁.2).trans
          subset_union_right).trans subset_union_left))
        ((E.hGk_b h₂).trans (((subset_iUnion (fun j => SmoothModelGrope4D.bodyCarrier ((E.G h₂.1).childA j)) h₂.2).trans
          subset_union_right).trans subset_union_left))
  have hOpenA_disj_newBody (k₁ k₂ : OG.κ) (j₁ : Fin (E.G k₁).stage.toThickened.genus) :
      Disjoint (SmoothModelGrope4D.openCapsCarrier (E.G_kept ⟨k₁, j₁⟩))
        ((E.G k₂).stage.toThickened.thickening ∪
          (⋃ j₂, SmoothModelGrope4D.bodyCarrier (E.G_kept ⟨k₂, j₂⟩)) ∪
          (⋃ j₂, SmoothModelGrope4D.bodyCarrier (G_B_new ⟨k₂, j₂⟩))) := by
    have hO_sub_E : SmoothModelGrope4D.openCapsCarrier (E.G_kept ⟨k₁, j₁⟩) ⊆ (E.G k₁).openCapsACarrier :=
      (E.hGk_o ⟨k₁, j₁⟩).trans (subset_iUnion (fun j => SmoothModelGrope4D.openCapsCarrier ((E.G k₁).childA j)) j₁)
    refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
    · exact (E.openCaps_disj_body k₁ k₂).mono (hO_sub_E.trans subset_union_left)
        (subset_union_left.trans subset_union_left)
    · exact disjoint_iUnion_right.mpr fun j₂ => (E.openCaps_disj_body k₁ k₂).mono (hO_sub_E.trans subset_union_left)
        ((E.hGk_b ⟨k₂, j₂⟩).trans (((subset_iUnion (fun j => SmoothModelGrope4D.bodyCarrier ((E.G k₂).childA j)) j₂).trans
          subset_union_right).trans subset_union_left))
    · refine disjoint_iUnion_right.mpr fun j₂ => Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
      · exact (E.openCaps_disj_body k₁ k₂).mono (hO_sub_E.trans subset_union_left)
          ((hSthin_sub_SB ⟨k₂, j₂⟩).trans ((le_of_eq (step1_height1_bodyCarrier_eq_thickening _).symm).trans
            ((subset_iUnion (fun j => SmoothModelGrope4D.bodyCarrier ((E.G k₂).childB j)) j₂).trans subset_union_right)))
      · exact disjoint_iUnion_right.mpr fun l => Set.disjoint_left.mpr fun y hy hyG =>
          Set.disjoint_left.mp (hGext_disjA ⟨⟨k₂, j₂⟩, l, false⟩) hyG
            (Or.inr (Or.inr (mem_iUnion.mpr ⟨(⟨k₁, j₁⟩ : H), step1_grope_openCaps_sub_caps (E.G_kept ⟨k₁, j₁⟩) hy⟩)))
      · exact disjoint_iUnion_right.mpr fun l => Set.disjoint_left.mpr fun y hy hyG =>
          Set.disjoint_left.mp (hGext_disjA ⟨⟨k₂, j₂⟩, l, true⟩) hyG
            (Or.inr (Or.inr (mem_iUnion.mpr ⟨(⟨k₁, j₁⟩ : H), step1_grope_openCaps_sub_caps (E.G_kept ⟨k₁, j₁⟩) hy⟩)))
  have hOpenB_disj_newBody (k₁ k₂ : OG.κ) (j₁ : Fin (E.G k₁).stage.toThickened.genus) :
      Disjoint (SmoothModelGrope4D.openCapsCarrier (G_B_new ⟨k₁, j₁⟩))
        ((E.G k₂).stage.toThickened.thickening ∪
          (⋃ j₂, SmoothModelGrope4D.bodyCarrier (E.G_kept ⟨k₂, j₂⟩)) ∪
          (⋃ j₂, SmoothModelGrope4D.bodyCarrier (G_B_new ⟨k₂, j₂⟩))) := by
    have hPer (β : B) : Disjoint (SmoothModelGrope4D.openCapsCarrier (G_ext β))
        ((E.G k₂).stage.toThickened.thickening ∪
          (⋃ j₂, SmoothModelGrope4D.bodyCarrier (E.G_kept ⟨k₂, j₂⟩)) ∪
          (⋃ j₂, SmoothModelGrope4D.bodyCarrier (G_B_new ⟨k₂, j₂⟩))) := by
      refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
      · exact (T.hGout_caps_disj_stage β k₂).mono_left
          ((hGext_open β).trans (step1_grope_openCaps_sub_caps (T.G_out β)))
      · exact disjoint_iUnion_right.mpr fun j₂ => (T.hGout_open_disj_Gk β ⟨k₂, j₂⟩).mono_left (hGext_open β)
      · exact disjoint_iUnion_right.mpr fun j₂ => Disjoint.union_right (Disjoint.union_right
          (hGext_open_disj_Sthin β ⟨k₂, j₂⟩)
          (disjoint_iUnion_right.mpr fun l => hGext_open_disj_Gext β ⟨⟨k₂, j₂⟩, l, false⟩))
          (disjoint_iUnion_right.mpr fun l => hGext_open_disj_Gext β ⟨⟨k₂, j₂⟩, l, true⟩)
    exact Disjoint.union_left
      (disjoint_iUnion_left.mpr fun l => hPer ⟨⟨k₁, j₁⟩, l, false⟩)
      (disjoint_iUnion_left.mpr fun l => hPer ⟨⟨k₁, j₁⟩, l, true⟩)
  let G_new (k : OG.κ) : SmoothModelAsymGrope4D (OG.b_W k) (a + 1) (a + 2) :=
    { stage := (E.G k).stage
      childA := fun j => E.G_kept ⟨k, j⟩
      childB := fun j => G_B_new ⟨k, j⟩
      childA_inter_stage := fun j => Subset.antisymm
        ((inter_subset_inter_left _ (E.hGk_b ⟨k, j⟩)).trans ((E.G k).childA_inter_stage j).le)
        (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier _) ((E.G k).stage.toThickened.basisA_subset j))
      childB_inter_stage := fun j => Subset.antisymm
        (by
          rintro y ⟨((hyS | hyA) | hyB), hySt⟩
          · have hm : y ∈ SmoothModelGrope4D.bodyCarrier ((E.G k).childB j) ∩ (E.G k).stage.toThickened.thickening :=
              ⟨by rw [step1_height1_bodyCarrier_eq_thickening]; exact hSthin_sub_SB ⟨k, j⟩ hyS, hySt⟩
            rwa [(E.G k).childB_inter_stage j] at hm
          · rcases mem_iUnion.mp hyA with ⟨l, hl⟩
            exact False.elim (Set.disjoint_left.mp (hGext_disjA ⟨⟨k, j⟩, l, false⟩) hl
              (Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, hySt⟩)))))
          · rcases mem_iUnion.mp hyB with ⟨l, hl⟩
            exact False.elim (Set.disjoint_left.mp (hGext_disjA ⟨⟨k, j⟩, l, true⟩) hl
              (Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, hySt⟩))))))
        (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier _) ((E.G k).stage.toThickened.basisB_subset j))
      child_body_pw := fun x y hxy => by
        cases x <;> cases y <;> simp only [Sum.elim_inl, Sum.elim_inr]
        · exact hGk_pw fun heq => hxy (by cases heq; rfl)
        · exact (hGBnew_body_disj_Gk ⟨k, _⟩ ⟨k, _⟩).symm
        · exact hGBnew_body_disj_Gk ⟨k, _⟩ ⟨k, _⟩
        · exact hGBnew_body_pw fun heq => hxy (by cases heq; rfl)
      child_openCaps_disj_body := fun x => by
        cases x with
        | inl j => exact hOpenA_disj_newBody k k j
        | inr j => exact hOpenB_disj_newBody k k j }
  refine ⟨{
    G := G_new
    stage_eq := E.stage_eq
    body_pw := fun k₁ k₂ hne => by
      refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
      · refine Disjoint.union_right (Disjoint.union_right
          ((E.body_pw hne).mono (subset_union_left.trans subset_union_left)
            (subset_union_left.trans subset_union_left))
          (disjoint_iUnion_right.mpr fun j₂ => (E.body_pw hne).mono
            (subset_union_left.trans subset_union_left)
            ((E.hGk_b ⟨k₂, j₂⟩).trans (((subset_iUnion (fun j => SmoothModelGrope4D.bodyCarrier ((E.G k₂).childA j)) j₂).trans
              subset_union_right).trans subset_union_left))))
          (disjoint_iUnion_right.mpr fun j₂ => (hGBnew_body_disj_stage ⟨k₂, j₂⟩ k₁ hne.symm).symm)
      · refine disjoint_iUnion_left.mpr fun j₁ => Disjoint.union_right (Disjoint.union_right
          ((E.body_pw hne).mono
            ((E.hGk_b ⟨k₁, j₁⟩).trans (((subset_iUnion (fun j => SmoothModelGrope4D.bodyCarrier ((E.G k₁).childA j)) j₁).trans
              subset_union_right).trans subset_union_left))
            (subset_union_left.trans subset_union_left))
          (disjoint_iUnion_right.mpr fun j₂ => hGk_pw fun heq => hne (congrArg Sigma.fst heq)))
          (disjoint_iUnion_right.mpr fun j₂ => (hGBnew_body_disj_Gk ⟨k₂, j₂⟩ ⟨k₁, j₁⟩).symm)
      · refine disjoint_iUnion_left.mpr fun j₁ => Disjoint.union_right (Disjoint.union_right
          (hGBnew_body_disj_stage ⟨k₁, j₁⟩ k₂ hne)
          (disjoint_iUnion_right.mpr fun j₂ => hGBnew_body_disj_Gk ⟨k₁, j₁⟩ ⟨k₂, j₂⟩))
          (disjoint_iUnion_right.mpr fun j₂ => hGBnew_body_pw fun heq => hne (congrArg Sigma.fst heq))
    openCaps_disj_body := fun k₁ k₂ => Disjoint.union_left
      (disjoint_iUnion_left.mpr fun j => hOpenA_disj_newBody k₁ k₂ j)
      (disjoint_iUnion_left.mpr fun j => hOpenB_disj_newBody k₁ k₂ j)
    dual_higherA_clear := fun k j => (E.dual_higherA_clear k j).mono_right
      (union_subset ((E.hGk_b ⟨k, j⟩).trans subset_union_left) ((E.hGk_c ⟨k, j⟩).trans subset_union_right))
    dual_higherB_clear := fun k j => Disjoint.union_right
      (Disjoint.union_right (Disjoint.union_right
        ((E.dual_higherB_clear k j).mono_right
          ((hSthin_sub_SB ⟨k, j⟩).trans ((le_of_eq (step1_height1_bodyCarrier_eq_thickening _).symm).trans subset_union_left)))
        (disjoint_iUnion_right.mpr fun l => (hGext_disjA ⟨⟨k, j⟩, l, false⟩).symm.mono_left
          fun _ hD => Or.inr (Or.inl (Or.inl (Or.inl hD)))))
        (disjoint_iUnion_right.mpr fun l => (hGext_disjA ⟨⟨k, j⟩, l, true⟩).symm.mono_left
          fun _ hD => Or.inr (Or.inl (Or.inl (Or.inl hD)))))
      (Disjoint.union_right
        (disjoint_iUnion_right.mpr fun l => (T.hGout_caps_disj_dual ⟨⟨k, j⟩, l, false⟩).symm.mono_right
          (hGext_caps ⟨⟨k, j⟩, l, false⟩))
        (disjoint_iUnion_right.mpr fun l => (T.hGout_caps_disj_dual ⟨⟨k, j⟩, l, true⟩).symm.mono_right
          (hGext_caps ⟨⟨k, j⟩, l, true⟩)))
    childA_sub := fun k j => union_subset
      ((E.hGk_b ⟨k, j⟩).trans (subset_union_left.trans (E.childA_sub k j)))
      ((E.hGk_c ⟨k, j⟩).trans (subset_union_right.trans (E.childA_sub k j)))
    childB_sub := fun k j => union_subset
      (union_subset (union_subset
        ((hSthin_sub_SB ⟨k, j⟩).trans ((l17_5_SB_sub_rB E ⟨k, j⟩).trans (step1HopRoom_mono D (by omega) k)))
        (iUnion_subset fun l => hGext_sub_out ⟨⟨k, j⟩, l, false⟩))
        (iUnion_subset fun l => hGext_sub_out ⟨⟨k, j⟩, l, true⟩))
      (union_subset
        (iUnion_subset fun l => (hGext_caps ⟨⟨k, j⟩, l, false⟩).trans (T.hGout_caps_sub ⟨⟨k, j⟩, l, false⟩))
        (iUnion_subset fun l => (hGext_caps ⟨⟨k, j⟩, l, true⟩).trans (T.hGout_caps_sub ⟨⟨k, j⟩, l, true⟩))) }⟩

/-- **Full Unconditional BKKPR Lemma 17.5 (`Step1A_Sub4_L17_5_RaiseBSide_25B`)**:
upgrades every B-cap of a separated `(a + 1, 1)` family to a height-`(a + 1)` grope,
yielding `(a + 1, a + 2)` in hop rooms `(rA, rA + 4 * rB + 2)` under the 25B hop budget! -/
theorem step1A_sub4_l17_5_raiseBSide_25B : Step1A_Sub4_L17_5_RaiseBSide_25B := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D a flipped rA rB hle h25B F
  have hlfA : LocallyFinite (step1HopRoom D rA) := step1HopRoom_locallyFinite_25B D (by omega)
  obtain ⟨E⟩ := step1_l17_5_std_and_ext hle hlfA F
  obtain ⟨A⟩ := step1_l17_5_unembed_and_align h25B E
  obtain ⟨T⟩ := step1_l17_5_tube_of_aligned hle h25B E A
  exact step1_l17_5_thin_extend_assemble h25B E T

/-- Unconditional closure of the legacy 6.4B-budget `Step1A_Sub4_L17_5_RaiseBSide` as well. -/
theorem step1A_sub4_l17_5_raiseBSide_uncond : Step1A_Sub4_L17_5_RaiseBSide :=
  fun ε _ _ _ _ _ _ _ _ _ P OG D a flipped rA rB hle h6B F =>
    step1A_sub4_l17_5_raiseBSide_25B ε P OG D a flipped rA rB hle (by omega) F

end L17_5Close

#print axioms step1A_sub4_l17_5_raiseBSide_25B
#print axioms step1A_sub4_l17_5_raiseBSide_uncond

end Poincare4DModern.Core
