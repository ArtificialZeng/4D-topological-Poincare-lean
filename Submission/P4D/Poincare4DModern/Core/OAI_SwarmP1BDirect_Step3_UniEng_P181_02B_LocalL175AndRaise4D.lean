import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_02A_LocalL1744D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_CapUnembed4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_L17_5_Helpers4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_L17_5_BaseTubeGropes4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_L17_5_PrepTube4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_GropeHeightRed4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Prop. 18.1 Engine 02B: Local Single-Grope BKKPR Lemma 17.5 & Height `2 → 3` Raising
(`OAI_SwarmP1BDirect_Step3_UniEng_P181_02B_LocalL175AndRaise4D`)

Proves two completely local, zero-hop, interface-independent grope height-raising engines:
1. **`p1bStep3_uniEng_local_lemma17_5`**: Given ANY single separated asymmetric grope
   `G : SmoothModelAsymGrope4D b (a + 1) 1` (`Disjoint G.capsACarrier G.capsBCarrier`) inside open
   `U_open`, raises every B-side child from height `1` to height `a + 2` strictly inside `U_open`,
   returning `G' : SmoothModelAsymGrope4D b (a + 1) (a + 2)` with `G'.stage = G.stage`!
2. **`p1bStep3_uniEng_raise_height2_to_height3_local`**: Given ANY single height-2 grope
   `G : SmoothModelGrope4D b 2` inside open `U_open` (`G.carrier \ Set.range b.map ⊆ U_open`),
   chains `local_lemma17_4 (a = 0)` → `local_lemma17_5 (a = 0)` → `.swap` →
   `local_lemma17_4 (a = 1)` → `local_lemma17_5 (a = 1)` → `p1bStep3_symContract_height3_to_height2_pushOff`
   to produce a height-3 grope **`G3 : SmoothModelGrope4D b 3`** strictly inside `U_open`
   (`G3.carrier \ Set.range b.map ⊆ U_open`, ZERO hop expansion)!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

section LocalLemma175AndRaise

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma uniEng_175_cap_range_sub {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) :
    Set.range C.disc.framing ⊆
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪ Set.range b.map := by
  rintro _ ⟨p, rfl⟩
  by_cases hlt : ‖(p.1 : Euc2)‖ < 1
  · exact Or.inl ⟨p, mem_ball_zero_iff.mpr hlt, rfl⟩
  · have h1 : ‖(p.1 : Euc2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
    exact Or.inr ⟨⟨p, mem_sphere_zero_iff_norm.mpr h1⟩, (C.disc.agrees_boundary _).symm⟩

private lemma uniEng_175_isCompact_collarBand :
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

private lemma uniEng_175_torInt_sub_torus {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (l : Fin S.toThickened.genus) :
    S.torusMap l '' modelPuncturedTorus4DInt ⊆ S.torusMap l '' modelPuncturedTorus4D := by
  rintro _ ⟨w, ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpt, _⟩, rfl⟩, rfl⟩
  exact ⟨torusThickMap θ.1 φ.1 v.1, ⟨((θ, φ), v), ⟨show (1 / 16 : ℝ) ≤ _ from le_of_lt hpt, trivial⟩, rfl⟩, rfl⟩

private lemma uniEng_175_cast_collarA {K : Set M} {b : FramedDiskBoundary M K} {a c : ℕ}
    {G₁ : SmoothModelAsymGrope4D b (a + 1) c} {S₀ : SmoothModelSurfaceStage4D b}
    (hS : G₁.stage = S₀) (j : Fin G₁.stage.toThickened.genus) (z w : Euc4)
    (h : (G₁.childA (hS.symm ▸ (Equiv.cast (congrArg (fun S => Fin S.toThickened.genus) hS) j))).stage.baseMap z =
      S₀.torusMap (Equiv.cast (congrArg (fun S => Fin S.toThickened.genus) hS) j) w) :
    (G₁.childA j).stage.baseMap z = G₁.stage.torusMap j w := by
  cases hS; exact h

private lemma uniEng_175_cast_collarB {K : Set M} {b : FramedDiskBoundary M K} {a c : ℕ}
    {G₁ : SmoothModelAsymGrope4D b a (c + 1)} {S₀ : SmoothModelSurfaceStage4D b}
    (hS : G₁.stage = S₀) (j : Fin G₁.stage.toThickened.genus) (z w : Euc4)
    (h : (G₁.childB (hS.symm ▸ (Equiv.cast (congrArg (fun S => Fin S.toThickened.genus) hS) j))).stage.baseMap z =
      S₀.torusMap (Equiv.cast (congrArg (fun S => Fin S.toThickened.genus) hS) j) w) :
    (G₁.childB j).stage.baseMap z = G₁.stage.torusMap j w := by
  cases hS; exact h

private lemma uniEng_175_torCore_sub_torus {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (l : Fin S.toThickened.genus) :
    S.torusMap l '' modelPuncturedTorusCore ⊆ S.torusMap l '' modelPuncturedTorus4D := by
  rintro _ ⟨w, ⟨⟨θ, φ⟩, hpt, rfl⟩, rfl⟩
  exact ⟨torusThickMap θ.1 φ.1 0, ⟨((θ, φ), ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hpt, trivial⟩, rfl⟩, rfl⟩

private lemma uniEng_175_torus_sub_thickening {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (l : Fin S.toThickened.genus) :
    S.torusMap l '' modelPuncturedTorus4D ⊆ S.toThickened.thickening := by
  intro y hy; rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨l, hy⟩)

set_option maxHeartbeats 3600000 in
/-- **Local Single-Grope BKKPR Lemma 17.5 (`p1bStep3_uniEng_local_lemma17_5`)**:
Given ANY single separated asymmetric grope `G : SmoothModelAsymGrope4D b (a + 1) 1`
(`Disjoint G.capsACarrier G.capsBCarrier`) inside open `U_open`, upgrades every B-side child
from height `1` to height `a + 2` strictly inside `U_open` (zero hop expansion, preserving
`G.stage` identically)! -/
theorem p1bStep3_uniEng_local_lemma17_5
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K} {a : ℕ}
    (G : SmoothModelAsymGrope4D b (a + 1) 1)
    (U_open : Set M) (hU_open : IsOpen U_open) (hU_K : Disjoint U_open K)
    (hBody_U : G.bodyCarrier \ Set.range b.map ⊆ U_open)
    (hCaps_U : G.openCapsACarrier ∪ G.openCapsBCarrier ⊆ U_open)
    (hSep : Disjoint G.capsACarrier G.capsBCarrier) :
    ∃ G' : SmoothModelAsymGrope4D b (a + 1) (a + 2),
      G'.stage = G.stage ∧
      G'.bodyCarrier \ Set.range b.map ⊆ U_open ∧
      G'.openCapsACarrier ∪ G'.openCapsBCarrier ⊆ U_open := by
  classical
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace StandardHandle := inferInstance
  let : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  -- Step 1: Standardize outer collars of `G` (`κ := Unit`, `W := fun _ => U_open`).
  have hOpen_disj_self : Disjoint (G.openCapsACarrier ∪ G.openCapsBCarrier) G.bodyCarrier :=
    Disjoint.union_left
      (disjoint_iUnion_left.mpr fun j => G.child_openCaps_disj_body (Sum.inl j))
      (disjoint_iUnion_left.mpr fun j => G.child_openCaps_disj_body (Sum.inr j))
  obtain ⟨G_std_u, hStage_u, δ_A0, Λ_A0, δ_B0, Λ_B0, hA_bds0, hB_bds0, hGA_col0, hSB_col0,
      hBody_std, hCapsA_std, hCapsB_std, hOpenA_std, hOpenB_std, hBody_pw_std, hOpen_disj_std⟩ :=
    step1_standardize_asymGrope_family (κ := Unit) (b := fun _ => b) (G := fun _ => G)
      (W := fun _ => U_open) (fun _ => hU_open) (fun _ => hU_K)
      (fun _ => hBody_U) (fun _ => hCaps_U)
      (fun u₁ u₂ hne => absurd (Subsingleton.elim u₁ u₂) hne)
      (fun _ _ => hOpen_disj_self)
      (locallyFinite_of_finite _)
  let G_s : SmoothModelAsymGrope4D b (a + 1) 1 := G_std_u ()
  have hStage_eq : G_s.stage = G.stage := hStage_u ()
  have hSep_s : Disjoint G_s.capsACarrier G_s.capsBCarrier := by
    rw [hCapsA_std (), hCapsB_std ()]; exact hSep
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
    intro u j p hp; cases u
    exact uniEng_175_cast_collarA hStage_eq j _ _ (hGA_col0 () (castJ j) p hp)
  have hSB_col : ∀ (u : Unit) (j : Fin g) (p : StandardHandle), 1 - δ_B u j / 4 ≤ ‖(p.1 : Euc2)‖ →
      ((G_std_u u).childB j).stage.baseMap (handleToEuc4 p) =
        (G_std_u u).stage.torusMap j (extBasisModel4D true (collarLinMap (Λ_B u j) (handleToEuc4 p))) := by
    intro u j p hp; cases u
    exact uniEng_175_cast_collarB hStage_eq j _ _ (hSB_col0 () (castJ j) p hp)
  -- Step 2: Build exterior `(G_kept, T_ext, D_ext)` and pairwise-disjoint `O_SB, V_ext ⊆ U_open`.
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
  obtain ⟨O_SB, hOSB_open, hOSB_th, hOSB_U, hOSB_pw⟩ :=
    step1_locallyFinite_disjoint_open_nbhds (fun h : H => (S_B h).toThickened.thickening) (fun _ => U_open)
      (fun h => (S_B h).toThickened.isCompact_thickening) (fun _ => hU_open)
      hSB_sub_U hSB_pw (locallyFinite_of_finite _)
  obtain ⟨V_ext, hVext_open, hVext_D, hVext_U, hVext_pw⟩ :=
    step1_locallyFinite_disjoint_open_nbhds (fun h : H => Set.range (D_ext h).disc.framing) (fun _ => U_open)
      (fun h => isCompact_range (D_ext h).disc.framing.continuous) (fun _ => hU_open)
      (fun h => (hD_props h).2.1) hD_pw (locallyFinite_of_finite _)
  -- Step 3: Triple-free prep + unembed + align all B-caps `C_B0 → C_B0t → C_B1 → C_B3`!
  let B_idx := Σ h : H, Fin (S_B h).toThickened.genus × Bool
  have : Finite B_idx := inferInstance
  let b_orig (β : B_idx) : FramedDiskBoundary M K :=
    if β.2.2 then (S_B β.1).toThickened.basisB β.2.1 else (S_B β.1).toThickened.basisA β.2.1
  let C_B0 (β : B_idx) : SmoothCap4D (b_orig β) :=
    match β with
    | ⟨h, l, false⟩ => ((G_std_u h.1).childB h.2).childA l
    | ⟨h, l, true⟩ => ((G_std_u h.1).childB h.2).childB l
  have hbOrig_sub_tor (β : B_idx) : Set.range (b_orig β).map ⊆ (S_B β.1).torusMap β.2.1 '' modelPuncturedTorus4D := by
    rcases β with ⟨h, l, side⟩; cases side
    · exact fun _ hy => ((S_B h).basisA_subset_bdry l hy).1
    · exact fun _ hy => ((S_B h).basisB_subset_bdry l hy).1
  have hbOrig_sub_SB (β : B_idx) : Set.range (b_orig β).map ⊆ (S_B β.1).toThickened.thickening :=
    (hbOrig_sub_tor β).trans (uniEng_175_torus_sub_thickening (S_B β.1) β.2.1)
  have hbOrig_pw : Pairwise fun β₁ β₂ : B_idx => Disjoint (Set.range (b_orig β₁).map) (Set.range (b_orig β₂).map) := by
    rintro ⟨h₁, l₁, s₁⟩ ⟨h₂, l₂, s₂⟩ hne
    by_cases hh : h₁ = h₂
    · subst hh
      let toSum : Fin (S_B h₁).toThickened.genus × Bool →
          Fin (S_B h₁).toThickened.genus ⊕ Fin (S_B h₁).toThickened.genus :=
        fun p => if p.2 then Sum.inr p.1 else Sum.inl p.1
      have hneS : toSum (l₁, s₁) ≠ toSum (l₂, s₂) := fun heq => hne (by
        cases s₁ <;> cases s₂ <;> simp [toSum] at heq <;> subst heq <;> rfl)
      have h0 := (S_B h₁).toThickened.basis_pairwiseDisjoint hneS
      cases s₁ <;> cases s₂ <;> simpa [b_orig, toSum] using h0
    · exact (hSB_pw hh).mono (hbOrig_sub_SB _) (hbOrig_sub_SB _)
  let Z_Gk : Set M := ⋃ h : H, SmoothModelGrope4D.bodyCarrier (G_kept h)
  let Z_stage : Set M := G_s.stage.toThickened.thickening
  let Z_capsA : Set M := G_s.capsACarrier
  let Z_openCapsA : Set M := G_s.openCapsACarrier
  let Z_Dext : Set M := ⋃ h : H, Set.range (D_ext h).disc.framing
  let Z_Text : Set M := ⋃ h : H, SmoothModelGrope4D.bodyCarrier (T_ext h)
  let Z_SB : Set M := ⋃ h : H, (S_B h).toThickened.thickening
  let Z_base : Set M := Z_Gk ∪ Z_stage ∪ Z_capsA ∪ Z_Dext ∪ Z_Text
  have hZGk_cl : IsClosed Z_Gk := isClosed_iUnion_of_finite fun h => (SmoothModelGrope4D.isCompact_bodyCarrier (G_kept h)).isClosed
  have hZstage_cl : IsClosed Z_stage := G_s.stage.toThickened.isCompact_thickening.isClosed
  have hZcapsA_cl : IsClosed Z_capsA :=
    (isCompact_iUnion fun j => step1_isCompact_gropeCaps (G_s.childA j)).isClosed
  have hZDext_cl : IsClosed Z_Dext := isClosed_iUnion_of_finite fun h => (isCompact_range (D_ext h).disc.framing.continuous).isClosed
  have hZText_cl : IsClosed Z_Text := isClosed_iUnion_of_finite fun h => (SmoothModelGrope4D.isCompact_bodyCarrier (T_ext h)).isClosed
  have hZSB_cl : IsClosed Z_SB := isClosed_iUnion_of_finite fun h => (S_B h).toThickened.isCompact_thickening.isClosed
  have hZbase_cl : IsClosed Z_base := (((hZGk_cl.union hZstage_cl).union hZcapsA_cl).union hZDext_cl).union hZText_cl
  have hZcapsA_disj_SB (h : H) : Disjoint Z_capsA (S_B h).toThickened.thickening := by
    refine disjoint_iUnion_left.mpr fun j => Disjoint.mono_left (l17_5_grope_caps_sub_open_union_body (G_s.childA j)) ?_
    refine Disjoint.union_left ?_ ?_
    · exact (hOpen_disj_std () ()).mono
        (fun y hy => Or.inl (mem_iUnion.mpr ⟨j, hy⟩))
        (fun _ hy => Or.inr (mem_iUnion.mpr ⟨h.2, hSB_body_eq h ▸ hy⟩))
    · exact ((G_s.child_body_pw (show (Sum.inl j : Fin _ ⊕ Fin _) ≠ Sum.inr h.2 from Sum.inl_ne_inr)).mono_right
        (le_of_eq (hSB_body_eq h).symm))
  have hZbase_disj_tor (h : H) (l : Fin (S_B h).toThickened.genus) :
      Disjoint Z_base ((S_B h).torusMap l '' modelPuncturedTorus4D) := by
    have hsub := uniEng_175_torus_sub_thickening (S_B h) l
    refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_) ?_) ?_
    · exact disjoint_iUnion_left.mpr fun h' => (hGk_disj_SB h' h).mono_right hsub
    · rw [Set.disjoint_left]; intro y hySt hyT
      have hm : y ∈ SmoothModelGrope4D.bodyCarrier ((G_std_u h.1).childB h.2) ∩ Z_stage :=
        ⟨hSB_body_eq h ▸ hsub hyT, hySt⟩
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy (S_B h) l) hyT
        (((G_std_u h.1).childB_inter_stage h.2).subset hm)
    · exact (hZcapsA_disj_SB h).mono_right hsub
    · refine disjoint_iUnion_left.mpr fun h' => ?_
      by_cases heq : h' = h
      · subst heq; exact hD_disj_tor h' l
      · exact (hD_disj_otherSB h' h heq).mono_right hsub
    · exact disjoint_iUnion_left.mpr fun h' => (hText_disj_SB h' h).mono_right hsub
  have hCB0_open_Vtf (β : B_idx) :
      (C_B0 β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_open \ (Z_base ∪ Z_SB) := by
    intro y hy
    have hyO : y ∈ G_s.openCapsBCarrier := by
      rcases β with ⟨⟨⟨⟩, j⟩, l, side⟩
      refine mem_iUnion.mpr ⟨j, ?_⟩
      cases side
      · exact Or.inl (mem_iUnion.mpr ⟨l, hy⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨l, hy⟩)
    have hyC : y ∈ G_s.capsBCarrier := by
      rcases mem_iUnion.mp hyO with ⟨j, hj⟩
      exact mem_iUnion.mpr ⟨j, step1_grope_openCaps_sub_caps (G_s.childB j) hj⟩
    refine ⟨(hOpenB_std () ▸ hCaps_U) (Or.inr hyO), ?_⟩
    rintro (((((hGk | hSt) | hCA) | hD) | hT) | hSB)
    · rcases mem_iUnion.mp hGk with ⟨h, hh⟩
      exact Set.disjoint_left.mp (hOpen_disj_std () ()) (Or.inr hyO)
        (Or.inl (Or.inr (mem_iUnion.mpr ⟨h.2, hGk_body_sub_childA h hh⟩)))
    · exact Set.disjoint_left.mp (hOpen_disj_std () ()) (Or.inr hyO) (Or.inl (Or.inl hSt))
    · exact Set.disjoint_left.mp hSep_s hCA hyC
    · rcases mem_iUnion.mp hD with ⟨h, hh⟩
      exact Set.disjoint_left.mp (hD_disj_caps h ()) hh (Or.inr hyC)
    · rcases mem_iUnion.mp hT with ⟨h, hh⟩
      exact Set.disjoint_left.mp (hText_disj_open h ()) hh (Or.inr hyO)
    · rcases mem_iUnion.mp hSB with ⟨h, hh⟩
      exact Set.disjoint_left.mp (hOpen_disj_std () ()) (Or.inr hyO)
        (Or.inr (mem_iUnion.mpr ⟨h.2, hSB_body_eq h ▸ hh⟩))
  obtain ⟨C_B0t, hCB0t_open, -, -, hCB0t_sFin, -, hCB0t_pFin, hCB0t_nt⟩ :=
    step1_countable_tripleFree_caps orient b_orig C_B0 (fun _ => U_open \ (Z_base ∪ Z_SB))
      (fun _ => hU_open.sdiff (hZbase_cl.union hZSB_cl)) hCB0_open_Vtf
      (fun _ => hU_K.mono_left sdiff_subset)
      (fun _ β => disjoint_sdiff_left.mono_right ((hbOrig_sub_SB β).trans
        ((subset_iUnion (fun h => (S_B h).toThickened.thickening) β.1).trans subset_union_right)))
      hbOrig_pw
  have hCB0t_sub_Ubase (β : B_idx) : Set.range (C_B0t β).disc.framing ⊆ U_open \ Z_base := by
    refine (uniEng_175_cap_range_sub (C_B0t β)).trans (union_subset ?_ ?_)
    · exact (hCB0t_open β).trans (sdiff_subset_sdiff_right subset_union_left)
    · exact fun y hy => ⟨hSB_sub_U β.1 (hbOrig_sub_SB β hy),
        Set.disjoint_left.mp (hZbase_disj_tor β.1 β.2.1).symm (hbOrig_sub_tor β hy)⟩
  obtain ⟨η, hη0, hη32, C_B1, hCB1_inj, hCB1_pw, hCB1_rng, hCB1_col_ex, hCB1_disj_Zb, -⟩ :=
    step1_countable_unembed_caps_to_embedded_disjoint b_orig C_B0t (fun _ => U_open \ Z_base) Z_base
      (fun _ => hU_open.sdiff hZbase_cl) hCB0t_sub_Ubase (locallyFinite_of_finite _)
      (fun _ => hU_K.mono_left sdiff_subset) (fun _ => disjoint_sdiff_left)
      (fun β₁ β₂ hne => Disjoint.mono_left (uniEng_175_cap_range_sub (C_B0t β₁)) (Disjoint.union_left
        ((disjoint_sdiff_left.mono_left (hCB0t_open β₁)).mono_right ((hbOrig_sub_SB β₂).trans
          ((subset_iUnion (fun h => (S_B h).toThickened.thickening) β₂.1).trans subset_union_right)))
        (hbOrig_pw hne)))
      hCB0t_sFin hCB0t_pFin hCB0t_nt
  choose r_in hrin0 hrin1 hCB1_col_sub using hCB1_col_ex
  have hCB1_sub_U (β : B_idx) : Set.range (C_B1 β).disc.framing ⊆ U_open :=
    (hCB1_rng β).trans (union_subset ((hCB0t_sub_Ubase β).trans sdiff_subset)
      (iUnion₂_subset fun _ _ => sdiff_subset))
  obtain ⟨-, C_B3, -, -, hCB3_inj, hCB3_pw, -, hCB3_col_eq, hCB3_rng, hCB3_disj_Zb,
      hCB3_basis, hCB3_base, hCB3_tr, hCB3_finHits⟩ :=
    step1_l17_5_align_embedded_B_caps S_B O_SB hOSB_open hOSB_th hOSB_pw
      (fun h => hU_K.mono_left (hOSB_U h)) (locallyFinite_of_finite _)
      Z_base hZbase_cl
      (fun h => ((G_std_u h.1).stage.toThickened.basisB_subset h.2).trans
        (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
      (fun h l => (hZbase_disj_tor h l).mono_right (uniEng_175_torInt_sub_torus (S_B h) l))
      (fun h l => (hZbase_disj_tor h l).symm.mono_left (uniEng_175_torCore_sub_torus (S_B h) l))
      η hη0 hη32 C_B1 r_in hrin0 hrin1 hCB1_inj hCB1_pw (locallyFinite_of_finite _)
      (fun β h => ((disjoint_sdiff_left.mono_left (hCB0t_open β)).mono_right
        ((subset_iUnion (fun h' => (S_B h').toThickened.thickening) h).trans subset_union_right)).mono_left (hCB1_col_sub β))
      hCB1_disj_Zb (fun _ => Set.toFinite _)
  have hCB3_sub_U (β : B_idx) : Set.range (C_B3 β).disc.framing ⊆ U_open :=
    (hCB3_rng β).trans (union_subset (hCB1_sub_U β) (iUnion₂_subset fun h _ => hOSB_U h))
  -- Step 4: Tube `C_B3` into height-`(a + 1)` gropes `G_out` via `step1_l17_5_tube_aligned_caps_to_gropes`!
  let b_sub (β : B_idx) : FramedDiskBoundary M K := (b_orig β).subDisc l17_5_abs_zero_le (hη0 β) (hη32 β)
  have hbSub_sub_orig (β : B_idx) : Set.range (b_sub β).map ⊆ Set.range (b_orig β).map :=
    Set.range_comp_subset_range _ (b_orig β).map
  let Z_bsub : Set M := ⋃ β : B_idx, Set.range (b_sub β).map
  have hZbsub_cl : IsClosed Z_bsub := isClosed_iUnion_of_finite fun β => isCompact_range (b_sub β).isEmbedding.continuous |>.isClosed
  let Z_forb : Set M := Z_Gk ∪ Z_bsub
  have hZforb_cl : IsClosed Z_forb := hZGk_cl.union hZbsub_cl
  have hZstage_eq : Z_stage = ⋃ u : Unit, (G_std_u u).stage.toThickened.thickening := by
    ext y; simp only [Z_stage, G_s, mem_iUnion]
    exact ⟨fun h => ⟨(), h⟩, fun ⟨⟨⟩, h⟩ => h⟩
  have hZopen_sub_caps : Z_openCapsA ⊆ Z_capsA :=
    iUnion_mono fun j => step1_grope_openCaps_sub_caps (G_s.childA j)
  obtain ⟨G_out, hGout_pw, hGout_body, hGout_caps, hGout_open, hGout_open_body,
      hGout_body_openA, hGout_body_core, hGout_sdiff_basis, hGout_sdiff_Z,
      hGout_caps_core, hGout_caps_basis, hGout_Kinner_cl⟩ :=
    step1_l17_5_tube_aligned_caps_to_gropes G_std_u Λ_B (fun _ j => (hB_bds0 () (castJ j)).2.2.1)
      (fun _ => U_open) (fun _ => hU_open) (fun _ => hU_K) (locallyFinite_of_finite _) hBody_pw_std
      ε_ext δ_B' b_ext T_ext D_ext V_ext
      (fun h => (hExtBds h).1) (fun h => (hExtBds h).2.2.2)
      hVext_open hVext_U hVext_pw hVext_D hText_inter_D hText_disj_otherD hText_pw
      (fun h => (hD_props h).1) hD_pw (fun h => (hText_sub h).1) hText_disj_SB
      hD_disj_otherSB hD_disj_tor hD_eq hD_hits
      O_SB hOSB_open hOSB_th hOSB_U hOSB_pw (locallyFinite_of_finite _)
      Z_forb Z_stage Z_capsA Z_openCapsA hZforb_cl hZstage_cl hZcapsA_cl hZstage_eq hZopen_sub_caps
      (fun h => Disjoint.union_left
        (disjoint_iUnion_left.mpr fun h' => (hGk_disj_SB h' h).mono_right (S_B h).toThickened.coreSurface_subset)
        (disjoint_iUnion_left.mpr fun β => by
          by_cases heq : β.1 = h
          · subst heq; exact (step1_surface_basis_disj_torusInt_and_core (S_B β.1) β.2.1 β.2.2).2.mono_left (hbSub_sub_orig β)
          · exact (hSB_pw heq).mono ((hbSub_sub_orig β).trans (hbOrig_sub_SB β)) (S_B h).toThickened.coreSurface_subset))
      hZcapsA_disj_SB
      (fun h => Disjoint.union_right (Disjoint.union_right
        (Disjoint.union_right (disjoint_iUnion_right.mpr fun h' => hD_disj_Gk h h')
          (disjoint_iUnion_right.mpr fun β => by
            by_cases heq : h = β.1
            · subst heq; exact (hD_disj_tor β.1 β.2.1).mono_right ((hbSub_sub_orig β).trans (hbOrig_sub_tor β))
            · exact (hD_disj_otherSB h β.1 heq).mono_right ((hbSub_sub_orig β).trans (hbOrig_sub_SB β))))
        (hD_disj_stage h ()))
        ((hD_disj_caps h ()).mono_right subset_union_left))
      (fun h => Disjoint.union_right
        (Disjoint.union_right (disjoint_iUnion_right.mpr fun h' => hText_disj_Gk h h')
          (disjoint_iUnion_right.mpr fun β => (hText_disj_SB h β.1).mono_right ((hbSub_sub_orig β).trans (hbOrig_sub_SB β))))
        (hText_disj_stage h ()))
      (fun h => (hText_sub h).2.2.1.trans (subset_iUnion (fun j => SmoothModelGrope4D.openCapsCarrier (G_s.childA j)) h.2))
      (fun h => (hText_disj_open h ()).mono_right subset_union_left)
      C_B3 r_in hrin0 hrin1 hCB3_inj hCB3_pw (locallyFinite_of_finite _)
      (fun β h => by
        have hEq : (C_B3 β).disc.framing '' {p : StandardHandle | r_in β ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1} =
            (C_B1 β).disc.framing '' {p : StandardHandle | r_in β ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1} := by
          ext y; constructor <;> rintro ⟨p, hp, rfl⟩
          · exact ⟨p, hp, (hCB3_col_eq β p hp.1).symm⟩
          · exact ⟨p, hp, hCB3_col_eq β p hp.1⟩
        rw [hEq]
        exact ((disjoint_sdiff_left.mono_left (hCB0t_open β)).mono_right
          ((subset_iUnion (fun h' => (S_B h').toThickened.thickening) h).trans subset_union_right)).mono_left (hCB1_col_sub β))
      (fun β => (subset_iUnion (fun γ : B_idx => Set.range (b_sub γ).map) β).trans subset_union_right)
      (fun β h => by
        by_cases heq : β.1 = h
        · subst heq; exact (step1_surface_basis_disj_torusInt_and_core (S_B β.1) β.2.1 β.2.2).2.mono_left (hbSub_sub_orig β)
        · exact (hSB_pw heq).mono ((hbSub_sub_orig β).trans (hbOrig_sub_SB β)) (S_B h).toThickened.coreSurface_subset)
      (fun β => Disjoint.union_right
        (Disjoint.union_right
          ((hCB3_disj_Zb β).mono (image_subset_range _ _)
            (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
          (disjoint_iUnion_right.mpr fun γ => by
            by_cases heq : γ = β
            · subst heq; exact (C_B3 γ).open_disj_bdy
            · exact (hCB3_pw (Ne.symm heq)).mono (image_subset_range _ _)
                (fun _ h => by rcases h with ⟨p, hp⟩; exact ⟨p.1, ((C_B3 γ).disc.agrees_boundary p).trans hp⟩)))
        ((hCB3_disj_Zb β).mono (image_subset_range _ _)
          (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
      (fun β => (hCB3_disj_Zb β).mono_right (subset_union_right.trans (subset_union_left.trans subset_union_left)))
      (fun β h => (hCB3_disj_Zb β).mono_right ((subset_iUnion (fun h' => Set.range (D_ext h').disc.framing) h).trans
        (subset_union_right.trans subset_union_left)))
      (fun β h => (hCB3_disj_Zb β).mono_right ((subset_iUnion (fun h' => SmoothModelGrope4D.bodyCarrier (T_ext h')) h).trans subset_union_right))
      hCB3_basis hCB3_base hCB3_tr hCB3_finHits (fun _ => Set.toFinite _) (fun _ => Set.toFinite _)
  have hGout_body_U (β : B_idx) : SmoothModelGrope4D.bodyCarrier (G_out β) ⊆ U_open :=
    (hGout_body β).trans (union_subset (hCB3_sub_U β) (iUnion₂_subset fun _ _ => Subset.rfl))
  have hGout_open_U (β : B_idx) : SmoothModelGrope4D.openCapsCarrier (G_out β) ⊆ U_open :=
    (hGout_open β).trans (union_subset ((image_subset_range _ _).trans (hCB3_sub_U β))
      (by change G_s.openCapsACarrier ⊆ U_open; rw [hOpenA_std ()]; exact subset_union_left.trans hCaps_U))
  -- Step 5: Thin every `S_B h`, extend every `G_out β` to `S_thin β.1`, and assemble `G'`!
  let Z_capsAk : Set M := ⋃ h : H, SmoothModelGrope4D.capsCarrier (G_kept h)
  have hZcapsAk_cl : IsClosed Z_capsAk := isClosed_iUnion_of_finite fun h => (step1_isCompact_gropeCaps (G_kept h)).isClosed
  let Z_glob : Set M := Z_Gk ∪ Z_stage ∪ Z_capsAk
  have hZglob_cl : IsClosed Z_glob := (hZGk_cl.union hZstage_cl).union hZcapsAk_cl
  have hZglob_sub_Zbase : Z_glob ⊆ Z_base := by
    rintro y ((hG | hSt) | hCA)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hG)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hSt)))
    · rcases mem_iUnion.mp hCA with ⟨h, hh⟩
      exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨h.2, (hGk_sub h).2.1 hh⟩)))
  have hGout_body_disj_Zglob (β : B_idx) : Disjoint (SmoothModelGrope4D.bodyCarrier (G_out β)) Z_glob := by
    have hdisj_GkSt : Disjoint (SmoothModelGrope4D.bodyCarrier (G_out β)) (Z_Gk ∪ Z_stage) := by
      rw [Set.disjoint_left]; intro y hyG hyZ
      by_cases hb : y ∈ Set.range (b_sub β).map
      · exact Set.disjoint_left.mp ((hZbase_disj_tor β.1 β.2.1).mono_left
          (union_subset (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
            (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
          hyZ (hbOrig_sub_tor β (hbSub_sub_orig β hb))
      · exact Set.disjoint_left.mp (hGout_sdiff_Z β) ⟨hyG, hb⟩ (hyZ.elim (Or.inl ∘ Or.inl) Or.inr)
    refine Disjoint.union_right hdisj_GkSt (disjoint_iUnion_right.mpr fun h => ?_)
    refine Disjoint.mono_right (l17_5_grope_caps_sub_open_union_body (G_kept h)) (Disjoint.union_right ?_ ?_)
    · exact (hGout_body_openA β).mono_right ((hGk_sub h).2.2.trans (subset_iUnion (fun j => SmoothModelGrope4D.openCapsCarrier (G_s.childA j)) h.2))
    · exact hdisj_GkSt.mono_right ((subset_iUnion (fun h' => SmoothModelGrope4D.bodyCarrier (G_kept h')) h).trans subset_union_left)
  have hGout_caps_disj_stage (β : B_idx) : Disjoint (SmoothModelGrope4D.capsCarrier (G_out β)) Z_stage := by
    refine Disjoint.mono_left (hGout_caps β) (Disjoint.union_left ?_ (disjoint_iUnion₂_left.mpr fun h _ => ?_))
    · exact (hCB3_disj_Zb β).mono (image_subset_range _ _)
        (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
    · exact (step1_asymGrope_allCaps_disj_stages G_std_u hBody_pw_std hOpen_disj_std () ()).mono_left
        (((hText_sub h).2.1.trans (subset_iUnion (fun j => SmoothModelGrope4D.capsCarrier (G_s.childA j)) h.2)).trans subset_union_left)
  let K_inner (β : B_idx) : Set M :=
    (SmoothModelGrope4D.bodyCarrier (G_out β) ∩ (S_B β.1).toThickened.thickening) \ Set.range (b_sub β).map
  let A_cl (h : H) : Set M :=
    (⋃ β : B_idx, if β.1 = h then K_inner β else SmoothModelGrope4D.bodyCarrier (G_out β)) ∪
    (⋃ β : B_idx, SmoothModelGrope4D.capsCarrier (G_out β))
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
            Disjoint ((S_B h).torusMap l '' {z ∈ modelPuncturedTorus4D | ‖torusThickInvV z‖ ≤ 2 * ρ}) (A_cl h)) := fun h => by
    have hAcl_cl : IsClosed (A_cl h) :=
      (isClosed_iUnion_of_finite fun β => by
        by_cases hbh : β.1 = h
        · simp only [hbh, ↓reduceIte]; exact hGout_Kinner_cl β β.1
        · simp only [hbh, ↓reduceIte]; exact (SmoothModelGrope4D.isCompact_bodyCarrier (G_out β)).isClosed).union
        (isClosed_iUnion_of_finite fun β => (step1_isCompact_gropeCaps (G_out β)).isClosed)
    have hAcl_core : Disjoint (S_B h).toThickened.coreSurface (A_cl h) :=
      Disjoint.union_right
        (disjoint_iUnion_right.mpr fun β => by
          by_cases hbh : β.1 = h
          · simp only [hbh, ↓reduceIte]; exact (hGout_body_core β h).symm.mono_right (sdiff_subset.trans inter_subset_left)
          · simp only [hbh, ↓reduceIte]; exact (hGout_body_core β h).symm)
        (disjoint_iUnion_right.mpr fun β => (hGout_caps_core β h).symm)
    have hAcl_bdy : Disjoint (Set.range ((G_std_u h.1).stage.toThickened.basisB h.2).map) (A_cl h) := by
      have hb_st : Set.range ((G_std_u h.1).stage.toThickened.basisB h.2).map ⊆ Z_stage :=
        (G_std_u h.1).stage.toThickened.basisB_subset h.2
      refine Disjoint.union_right
        (disjoint_iUnion_right.mpr fun β => by
          by_cases hbh : β.1 = h
          · simp only [hbh, ↓reduceIte]
            exact (hGout_body_disj_Zglob β).symm.mono (hb_st.trans (subset_union_right.trans subset_union_left))
              (sdiff_subset.trans inter_subset_left)
          · simp only [hbh, ↓reduceIte]
            exact (hGout_body_disj_Zglob β).symm.mono_left (hb_st.trans (subset_union_right.trans subset_union_left)))
        (disjoint_iUnion_right.mpr fun β => (hGout_caps_disj_stage β).symm.mono_left hb_st)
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
  let S_thin (h : H) : SmoothModelSurfaceStage4D ((G_std_u h.1).stage.toThickened.basisB h.2) :=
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
  let Band : Set Euc4 :=
    {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  let Col (β : B_idx) : Set M := (S_B β.1).torusMap β.2.1 '' (thinCollarModel4D (ρ β.1) β.2.2 '' Band)
  have hCol_sub_tor (β : B_idx) : Col β ⊆ (S_B β.1).torusMap β.2.1 '' modelPuncturedTorus4D := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨_, thinCollarModel4D_mem_torus (hρ0 β.1) (hρ_lt1 β.1) β.2.2 hz.1 hz.2.1 hz.2.2, rfl⟩
  have hCol_sub_SB (β : B_idx) : Col β ⊆ (S_B β.1).toThickened.thickening :=
    (hCol_sub_tor β).trans (uniEng_175_torus_sub_thickening (S_B β.1) β.2.1)
  have hCol_cpt (β : B_idx) : IsCompact (Col β) := by
    have hBand_dom : Band ⊆ thinCollarDom (ρ β.1) := fun _ hz =>
      thinCollarDom_of_band (hρ0 β.1) (hρ_lt1 β.1) hz.1 hz.2.1 hz.2.2
    have hMid_cpt : IsCompact (thinCollarModel4D (ρ β.1) β.2.2 '' Band) :=
      uniEng_175_isCompact_collarBand.image_of_continuousOn
        ((thinCollarModel4D_contDiffOn (ρ β.1) β.2.2).continuousOn.mono hBand_dom)
    exact hMid_cpt.image_of_continuousOn
      (((S_B β.1).contMDiffOn_torusMap β.2.1).continuousOn.mono fun _ ⟨z, hz, hEq⟩ =>
        hEq ▸ (S_B β.1).torus_subset_dom β.2.1
          (thinCollarModel4D_mem_torus (hρ0 β.1) (hρ_lt1 β.1) β.2.2 hz.1 hz.2.1 hz.2.2))
  have hCol_pw : Pairwise fun β₁ β₂ : B_idx => Disjoint (Col β₁) (Col β₂) := by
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
    · exact (hSB_pw hh).mono (hCol_sub_SB β₁) (hCol_sub_SB β₂)
  obtain ⟨V_clear, hVclear_open, hVclear_col, hVclear_sub, hVclear_pw⟩ :=
    step1_locallyFinite_disjoint_open_nbhds Col (fun β => O_SB β.1 \ Z_glob) hCol_cpt
      (fun β => (hOSB_open β.1).sdiff hZglob_cl)
      (fun β y hy => ⟨hOSB_th β.1 (hCol_sub_SB β hy),
        Set.disjoint_left.mp ((hZbase_disj_tor β.1 β.2.1).symm.mono_right hZglob_sub_Zbase)
          (hCol_sub_tor β hy)⟩)
      hCol_pw (locallyFinite_of_finite _)
  let A_ext (β : B_idx) : Set M :=
    (⋃ β' : B_idx, if β' = β then ∅
      else SmoothModelGrope4D.bodyCarrier (G_out β') ∪ SmoothModelGrope4D.capsCarrier (G_out β')) ∪ Z_glob
  have hGext_ex : ∀ β : B_idx,
      ∃ G_ext : SmoothModelGrope4D (if β.2.2 then (S_thin β.1).toThickened.basisB β.2.1
          else (S_thin β.1).toThickened.basisA β.2.1) (a + 1),
        SmoothModelGrope4D.bodyCarrier G_ext ⊆ SmoothModelGrope4D.bodyCarrier (G_out β) ∪ V_clear β ∧
        SmoothModelGrope4D.capsCarrier G_ext ⊆ SmoothModelGrope4D.capsCarrier (G_out β) ∧
        SmoothModelGrope4D.openCapsCarrier G_ext ⊆ SmoothModelGrope4D.openCapsCarrier (G_out β) ∧
        SmoothModelGrope4D.bodyCarrier G_ext ∩ (S_thin β.1).toThickened.thickening =
          Set.range (if β.2.2 then (S_thin β.1).toThickened.basisB β.2.1
            else (S_thin β.1).toThickened.basisA β.2.1).map ∧
        Disjoint (SmoothModelGrope4D.bodyCarrier G_ext) (A_ext β) := by
    intro β
    let h := β.1; let l := β.2.1; let side := β.2.2
    have hAext_cl : IsClosed (A_ext β) :=
      (isClosed_iUnion_of_finite fun β' => by
        by_cases hEq : β' = β
        · simp only [hEq, ↓reduceIte]; exact isClosed_empty
        · simp only [hEq, ↓reduceIte]
          exact (SmoothModelGrope4D.isCompact_bodyCarrier (G_out β')).isClosed.union
            (step1_isCompact_gropeCaps (G_out β')).isClosed).union hZglob_cl
    have hAext_disj_G : Disjoint (SmoothModelGrope4D.bodyCarrier (G_out β)) (A_ext β) := by
      refine Disjoint.union_right (disjoint_iUnion_right.mpr fun β' => ?_) (hGout_body_disj_Zglob β)
      by_cases hEq : β' = β
      · simp only [hEq, ↓reduceIte]; exact disjoint_empty _
      · simp only [hEq, ↓reduceIte]
        refine Disjoint.union_right (hGout_pw (Ne.symm hEq)) ?_
        exact Disjoint.mono_right (l17_5_grope_caps_sub_open_union_body (G_out β'))
          (Disjoint.union_right (hGout_open_body β' β).symm (hGout_pw (Ne.symm hEq)))
    have hAext_2ρ : Disjoint ((S_B h).torusMap l '' {z ∈ modelPuncturedTorus4D | ‖torusThickInvV z‖ ≤ 2 * ρ h})
        (A_ext β) := by
      refine Disjoint.union_right (disjoint_iUnion_right.mpr fun β' => ?_) ?_
      · by_cases hEq : β' = β
        · simp only [hEq, ↓reduceIte]; exact disjoint_empty _
        · simp only [hEq, ↓reduceIte]
          refine Disjoint.union_right ?_ ((h2ρ_disj_A h l).mono_right
            (subset_union_right.trans' (subset_iUnion (fun γ => SmoothModelGrope4D.capsCarrier (G_out γ)) β')))
          by_cases hh' : β'.1 = h
          · rw [Set.disjoint_left]; intro y hy2ρ hyG
            by_cases hb : y ∈ Set.range (b_sub β').map
            · rcases β' with ⟨h', l', s'⟩; dsimp only at hh'; subst hh'
              exact Set.disjoint_left.mp
                (step1_l17_5_basis_disj_shell_lt1 (S_B h) l' l s' (h2ρ_lt1 h))
                (hbSub_sub_orig ⟨h, l', s'⟩ hb) hy2ρ
            · have hySB : y ∈ (S_B β'.1).toThickened.thickening := by
                rw [hh', (S_B h).thickening_eq]
                rcases hy2ρ with ⟨z, ⟨hzM, _⟩, rfl⟩
                exact Or.inr (mem_iUnion.mpr ⟨l, z, hzM, rfl⟩)
              exact Set.disjoint_left.mp (h2ρ_disj_A h l) hy2ρ
                (Or.inl (mem_iUnion.mpr ⟨β', by simp only [hh', ↓reduceIte]; exact ⟨⟨hyG, hySB⟩, hb⟩⟩))
          · exact (h2ρ_disj_A h l).mono_right fun y hy =>
              Or.inl (mem_iUnion.mpr ⟨β', by simp only [hh', ↓reduceIte]; exact hy⟩)
      · exact ((hZbase_disj_tor h l).symm.mono_right hZglob_sub_Zbase).mono_left
          (image_mono (by exact fun _ hz => hz.1))
    let ColCore : Set M := (S_B h).torusMap l '' (thinCollarModel4D (ρ h) side ''
      {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ (euc4ToEuc2Prod z).2 = 0})
    have hCC_sub_Col : ColCore ⊆ Col β :=
      image_mono (image_mono (by exact fun _ hz => ⟨hz.1, hz.2.1, by rw [hz.2.2, norm_zero]; norm_num⟩))
    have hCC_sub_basis : ColCore ⊆ step1_surfaceBasisCoreSet (S_B h) :=
      step1_thinCollarCore_subset_surfaceBasisCoreSet (S_B h) l side (hρ0 h) (hρ_lt1 h).le
    have hAext_colCore : Disjoint ColCore (A_ext β) := by
      refine Disjoint.union_right (disjoint_iUnion_right.mpr fun β' => ?_) ?_
      · by_cases hEq : β' = β
        · simp only [hEq, ↓reduceIte]; exact disjoint_empty _
        · simp only [hEq, ↓reduceIte]
          refine Disjoint.union_right ?_ ((hGout_caps_basis β' h).symm.mono_left hCC_sub_basis)
          rw [Set.disjoint_left]; intro y hyCC hyG
          by_cases hb : y ∈ Set.range (b_sub β').map
          · by_cases hh' : β'.1 = h
            · rcases β with ⟨h0, l0, s0⟩; rcases β' with ⟨h', l', s'⟩
              dsimp only [h, l, side] at hh' hEq hyCC ⊢; subst hh'
              by_cases hl' : l' = l0
              · subst hl'
                have hs' : s' = !s0 := by cases s0 <;> cases s' <;> simp_all
                have hdisj := l17_5_thinCollar_disj_otherBasis (S_B h') l' s0 (hρ0 h') (hρ_lt1 h')
                have hmem : y ∈ Set.range (if !s0 then (S_B h').toThickened.basisB l'
                    else (S_B h').toThickened.basisA l').map := by
                  rw [← hs']; exact hbSub_sub_orig ⟨h', l', s'⟩ hb
                exact Set.disjoint_left.mp hdisj (hCC_sub_Col hyCC) hmem
              · exact Set.disjoint_left.mp ((S_B h').torus_pw_disjoint hl')
                  (hbOrig_sub_tor ⟨h', l', s'⟩ (hbSub_sub_orig ⟨h', l', s'⟩ hb))
                  (hCol_sub_tor ⟨h', l0, s0⟩ (hCC_sub_Col hyCC))
            · exact Set.disjoint_left.mp (hSB_pw hh')
                (hbOrig_sub_SB β' (hbSub_sub_orig β' hb)) (hCol_sub_SB β (hCC_sub_Col hyCC))
          · exact Set.disjoint_left.mp (hGout_sdiff_basis β' h) ⟨hyG, hb⟩ (hCC_sub_basis hyCC)
      · exact ((hZbase_disj_tor h l).symm.mono_right hZglob_sub_Zbase).mono_left
          (hCC_sub_Col.trans (hCol_sub_tor β))
    exact step1_l17_5_extendGropeSubDisc_to_thinNormal (S_B h) l side
      (hδ0 h) (hδ8 h) (hρ0 h) (hρ_half h) (hη0 β) (hη32 β) (G_out β)
      (hGout_Kinner_cl β h)
      ((hSthin_disj_A h).mono_right fun y hy => Or.inl (mem_iUnion.mpr ⟨β, by simp only [h, ↓reduceIte]; exact hy⟩))
      ((h2ρ_disj_A h l).mono_right fun y hy => Or.inl (mem_iUnion.mpr ⟨β, by simp only [h, ↓reduceIte]; exact hy⟩))
      ((hGout_sdiff_basis β h).symm.mono hCC_sub_basis (sdiff_subset_sdiff_left inter_subset_left))
      ((h2ρ_disj_A h l).mono_right fun y hy => Or.inr (mem_iUnion.mpr ⟨β, hy⟩))
      ((hGout_caps_basis β h).symm.mono_left hCC_sub_basis)
      (A_ext β) hAext_cl hAext_disj_G hAext_2ρ hAext_colCore
      (V_clear β) (hVclear_open β) (hVclear_col β)
      (hU_K.mono_left (((hVclear_sub β).trans sdiff_subset).trans (hOSB_U h)))
  choose G_ext hGext_body hGext_caps hGext_open hGext_inter hGext_disjA using hGext_ex
  have hGext_pw : Pairwise fun β₁ β₂ : B_idx =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_ext β₁)) (SmoothModelGrope4D.bodyCarrier (G_ext β₂)) := by
    intro β₁ β₂ hne; rw [Set.disjoint_left]; intro y hy1 hy2
    rcases hGext_body β₁ hy1 with hG1 | hV1
    · exact Set.disjoint_left.mp (hGext_disjA β₂) hy2
        (Or.inl (mem_iUnion.mpr ⟨β₁, by simp only [hne, ↓reduceIte]; exact Or.inl hG1⟩))
    · rcases hGext_body β₂ hy2 with hG2 | hV2
      · exact Set.disjoint_left.mp (hGext_disjA β₁) hy1
          (Or.inl (mem_iUnion.mpr ⟨β₂, by simp only [hne.symm, ↓reduceIte]; exact Or.inl hG2⟩))
      · exact Set.disjoint_left.mp (hVclear_pw hne) hV1 hV2
  have hGext_disj_otherSthin (β : B_idx) (h : H) (hne : β.1 ≠ h) :
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_ext β)) (S_thin h).toThickened.thickening :=
    Disjoint.mono_left (hGext_body β) (Disjoint.union_left
      ((hSthin_disj_A h).symm.mono_left fun y hy => Or.inl (mem_iUnion.mpr ⟨β, by simp only [hne, ↓reduceIte]; exact hy⟩))
      ((hOSB_pw hne).mono ((hVclear_sub β).trans sdiff_subset) ((hSthin_sub_SB h).trans (hOSB_th h))))
  have hGext_open_disj_Gext (β₁ β₂ : B_idx) :
      Disjoint (SmoothModelGrope4D.openCapsCarrier (G_ext β₁)) (SmoothModelGrope4D.bodyCarrier (G_ext β₂)) := by
    by_cases hEq : β₁ = β₂
    · subst hEq; exact step1_grope_openCaps_disj_body (G_ext β₁)
    · exact (hGext_disjA β₂).symm.mono_left fun y hy =>
        Or.inl (mem_iUnion.mpr ⟨β₁, by simp only [hEq, ↓reduceIte]; exact Or.inr (step1_grope_openCaps_sub_caps (G_out β₁) (hGext_open β₁ hy))⟩)
  have hGext_open_disj_Sthin (β : B_idx) (h : H) :
      Disjoint (SmoothModelGrope4D.openCapsCarrier (G_ext β)) (S_thin h).toThickened.thickening :=
    (hSthin_disj_A h).symm.mono_left fun y hy =>
      Or.inr (mem_iUnion.mpr ⟨β, step1_grope_openCaps_sub_caps (G_out β) (hGext_open β hy)⟩)
  have hGext_body_U (β : B_idx) : SmoothModelGrope4D.bodyCarrier (G_ext β) ⊆ U_open :=
    (hGext_body β).trans (union_subset (hGout_body_U β) (((hVclear_sub β).trans sdiff_subset).trans (hOSB_U β.1)))
  let G_B_new (h : H) : SmoothModelGrope4D ((G_std_u h.1).stage.toThickened.basisB h.2) (a + 2) :=
    { stage := S_thin h
      childA := fun l => G_ext ⟨h, l, false⟩
      childB := fun l => G_ext ⟨h, l, true⟩
      childA_inter_stage := fun l => hGext_inter ⟨h, l, false⟩
      childB_inter_stage := fun l => hGext_inter ⟨h, l, true⟩
      child_body_pw := by
        rintro (l₁ | l₁) (l₂ | l₂) hne
        · exact hGext_pw (fun heq => hne (by cases heq; rfl))
        · exact hGext_pw (fun heq => by cases heq)
        · exact hGext_pw (fun heq => by cases heq)
        · exact hGext_pw (fun heq => hne (by cases heq; rfl))
      child_openCaps_disj_body := by
        rintro (l | l)
        · exact Disjoint.union_right (Disjoint.union_right (hGext_open_disj_Sthin ⟨h, l, false⟩ h)
            (disjoint_iUnion_right.mpr fun l' => hGext_open_disj_Gext ⟨h, l, false⟩ ⟨h, l', false⟩))
            (disjoint_iUnion_right.mpr fun l' => hGext_open_disj_Gext ⟨h, l, false⟩ ⟨h, l', true⟩)
        · exact Disjoint.union_right (Disjoint.union_right (hGext_open_disj_Sthin ⟨h, l, true⟩ h)
            (disjoint_iUnion_right.mpr fun l' => hGext_open_disj_Gext ⟨h, l, true⟩ ⟨h, l', false⟩))
            (disjoint_iUnion_right.mpr fun l' => hGext_open_disj_Gext ⟨h, l, true⟩ ⟨h, l', true⟩) }
  have hGBn_disj_Gk (h₁ h₂ : H) :
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_B_new h₁)) (SmoothModelGrope4D.bodyCarrier (G_kept h₂)) :=
    Disjoint.union_left (Disjoint.union_left
      ((hGk_disj_SB h₂ h₁).symm.mono_left (hSthin_sub_SB h₁))
      (disjoint_iUnion_left.mpr fun l => (hGext_disjA ⟨h₁, l, false⟩).mono_right
        ((subset_iUnion (fun h' => SmoothModelGrope4D.bodyCarrier (G_kept h')) h₂).trans
          (subset_union_left.trans (subset_union_left.trans subset_union_right)))))
      (disjoint_iUnion_left.mpr fun l => (hGext_disjA ⟨h₁, l, true⟩).mono_right
        ((subset_iUnion (fun h' => SmoothModelGrope4D.bodyCarrier (G_kept h')) h₂).trans
          (subset_union_left.trans (subset_union_left.trans subset_union_right))))
  have hGBn_pw : Pairwise fun h₁ h₂ : H =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G_B_new h₁)) (SmoothModelGrope4D.bodyCarrier (G_B_new h₂)) := fun h₁ h₂ hne =>
    Disjoint.union_left (Disjoint.union_left
      (Disjoint.union_right (Disjoint.union_right
        ((hSB_pw hne).mono (hSthin_sub_SB h₁) (hSthin_sub_SB h₂))
        (disjoint_iUnion_right.mpr fun l => (hGext_disj_otherSthin ⟨h₂, l, false⟩ h₁ hne.symm).symm))
        (disjoint_iUnion_right.mpr fun l => (hGext_disj_otherSthin ⟨h₂, l, true⟩ h₁ hne.symm).symm))
      (disjoint_iUnion_left.mpr fun l₁ => Disjoint.union_right (Disjoint.union_right
        (hGext_disj_otherSthin ⟨h₁, l₁, false⟩ h₂ hne)
        (disjoint_iUnion_right.mpr fun l₂ => hGext_pw (fun heq => hne (congrArg Sigma.fst heq))))
        (disjoint_iUnion_right.mpr fun l₂ => hGext_pw (fun heq => hne (congrArg Sigma.fst heq)))))
      (disjoint_iUnion_left.mpr fun l₁ => Disjoint.union_right (Disjoint.union_right
        (hGext_disj_otherSthin ⟨h₁, l₁, true⟩ h₂ hne)
        (disjoint_iUnion_right.mpr fun l₂ => hGext_pw (fun heq => hne (congrArg Sigma.fst heq))))
        (disjoint_iUnion_right.mpr fun l₂ => hGext_pw (fun heq => hne (congrArg Sigma.fst heq))))
  let G'_s : SmoothModelAsymGrope4D b (a + 1) (a + 2) :=
    { stage := G_s.stage
      childA := fun j => G_kept ⟨(), j⟩
      childB := fun j => G_B_new ⟨(), j⟩
      childA_inter_stage := fun j =>
        Subset.antisymm
          ((inter_subset_inter_left _ (hGk_body_sub_childA ⟨(), j⟩)).trans (G_s.childA_inter_stage j).subset)
          (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G_kept ⟨(), j⟩)) (G_s.stage.toThickened.basisA_subset j))
      childB_inter_stage := fun j => by
        apply Subset.antisymm
        · rintro y ⟨((hyS | hyA) | hyB), hySt⟩
          · have hm : y ∈ SmoothModelGrope4D.bodyCarrier (G_s.childB j) ∩ Z_stage :=
              ⟨hSB_body_eq ⟨(), j⟩ ▸ hSthin_sub_SB ⟨(), j⟩ hyS, hySt⟩
            exact (G_s.childB_inter_stage j).subset hm
          · rcases mem_iUnion.mp hyA with ⟨l, hl⟩
            exact False.elim (Set.disjoint_left.mp (hGext_disjA ⟨⟨(), j⟩, l, false⟩) hl
              (Or.inr (Or.inl (Or.inr hySt))))
          · rcases mem_iUnion.mp hyB with ⟨l, hl⟩
            exact False.elim (Set.disjoint_left.mp (hGext_disjA ⟨⟨(), j⟩, l, true⟩) hl
              (Or.inr (Or.inl (Or.inr hySt))))
        · exact subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G_B_new ⟨(), j⟩))
            (G_s.stage.toThickened.basisB_subset j)
      child_body_pw := by
        rintro (j₁ | j₁) (j₂ | j₂) hne
        · exact hGk_pw (fun h => hne (by cases h; rfl))
        · exact (hGBn_disj_Gk ⟨(), j₂⟩ ⟨(), j₁⟩).symm
        · exact hGBn_disj_Gk ⟨(), j₁⟩ ⟨(), j₂⟩
        · exact hGBn_pw (fun h => hne (by cases h; rfl))
      child_openCaps_disj_body := by
        rintro (j | j)
        · refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
          · exact (hOpen_disj_std () ()).mono
              (fun y hy => Or.inl (mem_iUnion.mpr ⟨j, (hGk_sub ⟨(), j⟩).2.2 hy⟩))
              (subset_union_left.trans subset_union_left)
          · exact disjoint_iUnion_right.mpr fun j' =>
              (hOpen_disj_std () ()).mono
                (fun y hy => Or.inl (mem_iUnion.mpr ⟨j, (hGk_sub ⟨(), j⟩).2.2 hy⟩))
                ((hGk_body_sub_childA ⟨(), j'⟩).trans
                  ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G_s.childA l)) j').trans
                    (subset_union_right.trans subset_union_left)))
          · refine disjoint_iUnion_right.mpr fun j' => Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
            · exact (hOpen_disj_std () ()).mono
                (fun y hy => Or.inl (mem_iUnion.mpr ⟨j, (hGk_sub ⟨(), j⟩).2.2 hy⟩))
                (((hSthin_sub_SB ⟨(), j'⟩).trans (le_of_eq (hSB_body_eq ⟨(), j'⟩).symm)).trans
                  ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G_s.childB l)) j').trans subset_union_right))
            · exact disjoint_iUnion_right.mpr fun l => (hGext_disjA ⟨⟨(), j'⟩, l, false⟩).symm.mono_left
                ((step1_grope_openCaps_sub_caps (G_kept ⟨(), j⟩)).trans
                  ((subset_iUnion (fun h' => SmoothModelGrope4D.capsCarrier (G_kept h')) ⟨(), j⟩).trans
                    (subset_union_right.trans subset_union_right)))
            · exact disjoint_iUnion_right.mpr fun l => (hGext_disjA ⟨⟨(), j'⟩, l, true⟩).symm.mono_left
                ((step1_grope_openCaps_sub_caps (G_kept ⟨(), j⟩)).trans
                  ((subset_iUnion (fun h' => SmoothModelGrope4D.capsCarrier (G_kept h')) ⟨(), j⟩).trans
                    (subset_union_right.trans subset_union_right)))
        · refine Disjoint.union_left (disjoint_iUnion_left.mpr fun l => ?_) (disjoint_iUnion_left.mpr fun l => ?_)
          · refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
            · exact (hGout_caps_disj_stage ⟨⟨(), j⟩, l, false⟩).mono_left
                ((hGext_open ⟨⟨(), j⟩, l, false⟩).trans (step1_grope_openCaps_sub_caps (G_out ⟨⟨(), j⟩, l, false⟩)))
            · refine disjoint_iUnion_right.mpr fun j' =>
                ((hGext_open ⟨⟨(), j⟩, l, false⟩).trans (hGout_open ⟨⟨(), j⟩, l, false⟩) |> Disjoint.mono_left)
                  (Disjoint.union_left
                    ((hCB3_disj_Zb ⟨⟨(), j⟩, l, false⟩).mono (image_subset_range _ _)
                      ((subset_iUnion (fun h' => SmoothModelGrope4D.bodyCarrier (G_kept h')) ⟨(), j'⟩).trans
                        (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
                    ((hOpen_disj_std () ()).mono subset_union_left
                      ((hGk_body_sub_childA ⟨(), j'⟩).trans
                        ((subset_iUnion (fun l' => SmoothModelGrope4D.bodyCarrier (G_s.childA l')) j').trans
                          (subset_union_right.trans subset_union_left)))))
            · exact disjoint_iUnion_right.mpr fun j' => Disjoint.union_right (Disjoint.union_right
                (hGext_open_disj_Sthin ⟨⟨(), j⟩, l, false⟩ ⟨(), j'⟩)
                (disjoint_iUnion_right.mpr fun l' => hGext_open_disj_Gext ⟨⟨(), j⟩, l, false⟩ ⟨⟨(), j'⟩, l', false⟩))
                (disjoint_iUnion_right.mpr fun l' => hGext_open_disj_Gext ⟨⟨(), j⟩, l, false⟩ ⟨⟨(), j'⟩, l', true⟩)
          · refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
            · exact (hGout_caps_disj_stage ⟨⟨(), j⟩, l, true⟩).mono_left
                ((hGext_open ⟨⟨(), j⟩, l, true⟩).trans (step1_grope_openCaps_sub_caps (G_out ⟨⟨(), j⟩, l, true⟩)))
            · refine disjoint_iUnion_right.mpr fun j' =>
                ((hGext_open ⟨⟨(), j⟩, l, true⟩).trans (hGout_open ⟨⟨(), j⟩, l, true⟩) |> Disjoint.mono_left)
                  (Disjoint.union_left
                    ((hCB3_disj_Zb ⟨⟨(), j⟩, l, true⟩).mono (image_subset_range _ _)
                      ((subset_iUnion (fun h' => SmoothModelGrope4D.bodyCarrier (G_kept h')) ⟨(), j'⟩).trans
                        (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))))
                    ((hOpen_disj_std () ()).mono subset_union_left
                      ((hGk_body_sub_childA ⟨(), j'⟩).trans
                        ((subset_iUnion (fun l' => SmoothModelGrope4D.bodyCarrier (G_s.childA l')) j').trans
                          (subset_union_right.trans subset_union_left)))))
            · exact disjoint_iUnion_right.mpr fun j' => Disjoint.union_right (Disjoint.union_right
                (hGext_open_disj_Sthin ⟨⟨(), j⟩, l, true⟩ ⟨(), j'⟩)
                (disjoint_iUnion_right.mpr fun l' => hGext_open_disj_Gext ⟨⟨(), j⟩, l, true⟩ ⟨⟨(), j'⟩, l', false⟩))
                (disjoint_iUnion_right.mpr fun l' => hGext_open_disj_Gext ⟨⟨(), j⟩, l, true⟩ ⟨⟨(), j'⟩, l', true⟩) }
  refine ⟨G'_s, hStage_eq, ?_, ?_⟩
  · rintro y ⟨((hySt | hyA) | hyB), hynb⟩
    · exact hBody_std () ⟨Or.inl (Or.inl hySt), hynb⟩
    · rcases mem_iUnion.mp hyA with ⟨j, hj⟩
      exact hBody_std () ⟨Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hGk_body_sub_childA ⟨(), j⟩ hj⟩)), hynb⟩
    · rcases mem_iUnion.mp hyB with ⟨j, ((hyS | hyGA) | hyGB)⟩
      · exact hSB_sub_U ⟨(), j⟩ (hSthin_sub_SB ⟨(), j⟩ hyS)
      · rcases mem_iUnion.mp hyGA with ⟨l, hl⟩; exact hGext_body_U ⟨⟨(), j⟩, l, false⟩ hl
      · rcases mem_iUnion.mp hyGB with ⟨l, hl⟩; exact hGext_body_U ⟨⟨(), j⟩, l, true⟩ hl
  · refine union_subset (iUnion_subset fun j => ?_) (iUnion_subset fun j => ?_)
    · exact ((hGk_sub ⟨(), j⟩).2.2.trans (subset_iUnion (fun l => SmoothModelGrope4D.openCapsCarrier (G_s.childA l)) j)).trans
        (show G_s.openCapsACarrier ⊆ U_open by rw [hOpenA_std ()]; exact subset_union_left.trans hCaps_U)
    · exact union_subset
        (iUnion_subset fun l => (hGext_open ⟨⟨(), j⟩, l, false⟩).trans (hGout_open_U ⟨⟨(), j⟩, l, false⟩))
        (iUnion_subset fun l => (hGext_open ⟨⟨(), j⟩, l, true⟩).trans (hGout_open_U ⟨⟨(), j⟩, l, true⟩))

set_option maxHeartbeats 2400000 in
/-- **Master Local Height `2 → 3` Grope Raiser (`p1bStep3_uniEng_raise_height2_to_height3_local`)**:
Given ANY single height-2 grope `G : SmoothModelGrope4D b 2` inside an open set `U_open`
(`IsOpen U_open`, `Disjoint U_open K`, `G.carrier \ Set.range b.map ⊆ U_open`), raises `G`
to a height-3 grope `G3 : SmoothModelGrope4D b 3` strictly inside `U_open`
(`G3.carrier \ Set.range b.map ⊆ U_open`, ZERO hop expansion)! -/
theorem p1bStep3_uniEng_raise_height2_to_height3_local
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 2)
    (U_open : Set M) (hU_open : IsOpen U_open) (hU_K : Disjoint U_open K)
    (hG_U : G.carrier \ Set.range b.map ⊆ U_open) :
    ∃ G3 : SmoothModelGrope4D b 3,
      G3.carrier \ Set.range b.map ⊆ U_open := by
  classical
  -- Step 1: View `G : SmoothModelGrope4D b 2` as `SmoothModelAsymGrope4D b 1 1`.
  let G0 : SmoothModelAsymGrope4D b 1 1 :=
    { stage := G.stage
      childA := G.childA
      childB := G.childB
      childA_inter_stage := G.childA_inter_stage
      childB_inter_stage := G.childB_inter_stage
      child_body_pw := G.child_body_pw
      child_openCaps_disj_body := G.child_openCaps_disj_body }
  have hG0_body : G0.bodyCarrier \ Set.range b.map ⊆ U_open :=
    (sdiff_subset_sdiff_left subset_union_left).trans hG_U
  have hG0_caps : G0.openCapsACarrier ∪ G0.openCapsBCarrier ⊆ U_open := fun y hy =>
    hG_U ⟨Or.inr (step1_grope_openCaps_sub_caps G hy), fun hb =>
      Set.disjoint_left.mp (step1_grope_openCaps_disj_body G) hy
        (SmoothModelGrope4D.bdry_subset_bodyCarrier G hb)⟩
  -- Step 2: Round 1 `(1, 1) →sep (1, 1) →17.5 (1, 2)` strictly inside `U_open`!
  obtain ⟨G_sep0, -, hS0_body, hS0_caps, hS0_sep⟩ :=
    p1bStep3_uniEng_local_lemma17_4 orient G0 U_open hU_open hU_K hG0_body hG0_caps
  obtain ⟨G_12, -, h12_body, h12_caps⟩ :=
    p1bStep3_uniEng_local_lemma17_5 orient G_sep0 U_open hU_open hU_K hS0_body hS0_caps hS0_sep
  -- Step 3: Swap `(1, 2) → (2, 1)` and run Round 2 `(2, 1) →sep (2, 1) →17.5 (2, 3)` strictly inside `U_open`!
  let G_21 : SmoothModelAsymGrope4D b 2 1 := G_12.swap
  have h21_body : G_21.bodyCarrier \ Set.range b.map ⊆ U_open := by
    rw [G_12.swap_bodyCarrier]; exact h12_body
  have h21_caps : G_21.openCapsACarrier ∪ G_21.openCapsBCarrier ⊆ U_open :=
    (union_comm _ _).symm ▸ h12_caps
  obtain ⟨G_sep1, -, hS1_body, hS1_caps, hS1_sep⟩ :=
    p1bStep3_uniEng_local_lemma17_4 orient G_21 U_open hU_open hU_K h21_body h21_caps
  obtain ⟨G_23, -, h23_body, h23_caps⟩ :=
    p1bStep3_uniEng_local_lemma17_5 orient G_sep1 U_open hU_open hU_K hS1_body hS1_caps hS1_sep
  -- Step 4: Contract each `G_23.childB j` (`height 3 → 2`) inside its own body-avoiding open subset of `U_open`!
  let g := G_23.stage.toThickened.genus
  let Z_A : Set M := G_23.stage.toThickened.thickening ∪ ⋃ j : Fin g, SmoothModelGrope4D.bodyCarrier (G_23.childA j)
  have hZA_cl : IsClosed Z_A :=
    G_23.stage.toThickened.isCompact_thickening.isClosed.union
      (isClosed_iUnion_of_finite fun j => (SmoothModelGrope4D.isCompact_bodyCarrier (G_23.childA j)).isClosed)
  have hTrunc_ex : ∀ j : Fin g,
      ∃ G_B2 : SmoothModelGrope4D (G_23.stage.toThickened.basisB j) 2,
        SmoothModelGrope4D.bodyCarrier G_B2 ⊆ SmoothModelGrope4D.bodyCarrier (G_23.childB j) ∧
        SmoothModelGrope4D.openCapsCarrier G_B2 ⊆ U_open \
          (Z_A ∪ (⋃ j' : Fin g, if j' = j then ∅ else SmoothModelGrope4D.bodyCarrier (G_23.childB j')) ∪
            SmoothModelGrope4D.bodyCarrier G_B2) := by
    intro j
    let Z_othB : Set M := ⋃ j' : Fin g, if j' = j then ∅ else SmoothModelGrope4D.bodyCarrier (G_23.childB j')
    have hZothB_cl : IsClosed Z_othB := isClosed_iUnion_of_finite fun j' => by
      split_ifs; exact isClosed_empty; exact (SmoothModelGrope4D.isCompact_bodyCarrier (G_23.childB j')).isClosed
    let U_j : Set M := U_open \ (Z_A ∪ Z_othB)
    have hUj_open : IsOpen U_j := hU_open.sdiff (hZA_cl.union hZothB_cl)
    have hChildB_Uj : SmoothModelGrope4D.carrier (G_23.childB j) \ Set.range (G_23.stage.toThickened.basisB j).map ⊆ U_j := by
      rintro y ⟨hyC, hynb⟩
      rcases hyC with hyB | hyCap
      · have hnotb : y ∉ Set.range b.map := fun hb => by
          have hm : y ∈ SmoothModelGrope4D.bodyCarrier (G_23.childB j) ∩ G_23.stage.toThickened.thickening :=
            ⟨hyB, G_23.stage.toThickened.bdry_subset hb⟩
          rw [G_23.childB_inter_stage j] at hm
          exact hynb hm
        refine ⟨h23_body ⟨Or.inr (mem_iUnion.mpr ⟨j, hyB⟩), hnotb⟩, ?_⟩
        rintro ((hySt | hyA) | hyOth)
        · exact hynb ((G_23.childB_inter_stage j).subset ⟨hyB, hySt⟩)
        · rcases mem_iUnion.mp hyA with ⟨j', hj'⟩
          exact Set.disjoint_left.mp (G_23.child_body_pw (show (Sum.inr j : Fin g ⊕ Fin g) ≠ Sum.inl j' from Sum.inr_ne_inl)) hyB hj'
        · rcases mem_iUnion.mp hyOth with ⟨j', hj'⟩
          split_ifs at hj' with hjj
          · exact hj'
          · exact Set.disjoint_left.mp (G_23.child_body_pw (show (Sum.inr j : Fin g ⊕ Fin g) ≠ Sum.inr j' from fun h => hjj (Sum.inr.inj h).symm)) hyB hj'
      · rcases l17_5_grope_caps_sub_open_union_body (G_23.childB j) hyCap with hyO | hyB
        · refine ⟨h23_caps (Or.inr (mem_iUnion.mpr ⟨j, hyO⟩)), ?_⟩
          rintro ((hySt | hyA) | hyOth)
          · exact Set.disjoint_left.mp (G_23.child_openCaps_disj_body (Sum.inr j)) hyO (Or.inl (Or.inl hySt))
          · exact Set.disjoint_left.mp (G_23.child_openCaps_disj_body (Sum.inr j)) hyO (Or.inl (Or.inr hyA))
          · rcases mem_iUnion.mp hyOth with ⟨j', hj'⟩
            split_ifs at hj' with hjj
            · exact hj'
            · exact Set.disjoint_left.mp (G_23.child_openCaps_disj_body (Sum.inr j)) hyO (Or.inr (mem_iUnion.mpr ⟨j', hj'⟩))
        · have hnotb : y ∉ Set.range b.map := fun hb => by
            have hm : y ∈ SmoothModelGrope4D.bodyCarrier (G_23.childB j) ∩ G_23.stage.toThickened.thickening :=
              ⟨hyB, G_23.stage.toThickened.bdry_subset hb⟩
            rw [G_23.childB_inter_stage j] at hm
            exact hynb hm
          refine ⟨h23_body ⟨Or.inr (mem_iUnion.mpr ⟨j, hyB⟩), hnotb⟩, ?_⟩
          rintro ((hySt | hyA) | hyOth)
          · exact hynb ((G_23.childB_inter_stage j).subset ⟨hyB, hySt⟩)
          · rcases mem_iUnion.mp hyA with ⟨j', hj'⟩
            exact Set.disjoint_left.mp (G_23.child_body_pw (show (Sum.inr j : Fin g ⊕ Fin g) ≠ Sum.inl j' from Sum.inr_ne_inl)) hyB hj'
          · rcases mem_iUnion.mp hyOth with ⟨j', hj'⟩
            split_ifs at hj' with hjj
            · exact hj'
            · exact Set.disjoint_left.mp (G_23.child_body_pw (show (Sum.inr j : Fin g ⊕ Fin g) ≠ Sum.inr j' from fun h => hjj (Sum.inr.inj h).symm)) hyB hj'
    obtain ⟨G_B2, _, -, hGB2_body, hGB2_open, -, -, -, -, -, -⟩ :=
      p1bStep3_symContract_height3_to_height2_pushOff orient (G_23.childB j) U_j hUj_open
        (hU_K.mono_left sdiff_subset) hChildB_Uj
        (m := 0) (K_D := fun _ => K) (b_D := Fin.elim0) (fun t => Fin.elim0 t)
        (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
    refine ⟨G_B2, hGB2_body, fun y hy => ?_⟩
    have h1 := hGB2_open hy
    exact ⟨h1.1.1, fun hbad => hbad.elim h1.1.2 h1.2⟩
  choose G_B2 hGB2_body hGB2_open using hTrunc_ex
  -- Step 5: Assemble `G3 : SmoothModelGrope4D b 3`!
  let G3 : SmoothModelGrope4D b 3 :=
    { stage := G_23.stage
      childA := G_23.childA
      childB := G_B2
      childA_inter_stage := G_23.childA_inter_stage
      childB_inter_stage := fun j =>
        Subset.antisymm
          ((inter_subset_inter_left _ (hGB2_body j)).trans (G_23.childB_inter_stage j).subset)
          (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G_B2 j)) (G_23.stage.toThickened.basisB_subset j))
      child_body_pw := by
        rintro (j₁ | j₁) (j₂ | j₂) hne
        · exact G_23.child_body_pw hne
        · exact (G_23.child_body_pw hne).mono_right (hGB2_body j₂)
        · exact (G_23.child_body_pw hne).mono_left (hGB2_body j₁)
        · exact (G_23.child_body_pw hne).mono (hGB2_body j₁) (hGB2_body j₂)
      child_openCaps_disj_body := by
        rintro (j | j)
        · exact (G_23.child_openCaps_disj_body (Sum.inl j)).mono_right
            (union_subset_union_right _ (iUnion_mono hGB2_body))
        · refine Set.disjoint_left.mpr fun y hyO hyBody => ?_
          have h1 := hGB2_open j hyO
          rcases hyBody with (hySt | hyA) | hyB
          · exact h1.2 (Or.inl (Or.inl (Or.inl hySt)))
          · exact h1.2 (Or.inl (Or.inl (Or.inr hyA)))
          · rcases mem_iUnion.mp hyB with ⟨j', hj'⟩
            by_cases hjj : j' = j
            · subst hjj; exact h1.2 (Or.inr hj')
            · exact h1.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨j', by simp only [hjj, ↓reduceIte]; exact hGB2_body j' hj'⟩))) }
  refine ⟨G3, ?_⟩
  have hG3_body : G3.bodyCarrier ⊆ G_23.bodyCarrier :=
    union_subset_union_right _ (iUnion_mono hGB2_body)
  have hG3_open : G3.openCapsCarrier ⊆ U_open :=
    union_subset
      (iUnion_subset fun j y hy => h23_caps (Or.inl (mem_iUnion.mpr ⟨j, hy⟩)))
      (iUnion_subset fun j => (hGB2_open j).trans sdiff_subset)
  rintro y ⟨hyB | hyC, hynb⟩
  · exact h23_body ⟨hG3_body hyB, hynb⟩
  · rcases l17_5_grope_caps_sub_open_union_body G3 hyC with hyO | hyB
    · exact hG3_open hyO
    · exact h23_body ⟨hG3_body hyB, hynb⟩

set_option maxHeartbeats 2400000 in
/-- **Local Height `4 → 3` Grope Contraction (`p1bStep3_uniEng_contract_height4_to_height3_local`)**:
Contracts every Stage-1 child (`SmoothModelGrope4D _ 3`) of a height-4 grope `H` from height `3 → 2`
inside its own body-avoiding open subset of `U_open`, producing `H3 : SmoothModelGrope4D b 3` with
`H3.stage = H.stage`, `H3.bodyCarrier ⊆ H.bodyCarrier`, and `H3.openCapsCarrier ⊆ U_open \ H3.bodyCarrier`! -/
theorem p1bStep3_uniEng_contract_height4_to_height3_local
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (H : SmoothModelGrope4D b 4)
    (U_open : Set M) (hU_open : IsOpen U_open) (hU_K : Disjoint U_open K)
    (hH_U : H.carrier \ Set.range b.map ⊆ U_open) :
    ∃ H3 : SmoothModelGrope4D b 3,
      H3.stage = H.stage ∧
      H3.bodyCarrier ⊆ H.bodyCarrier ∧
      H3.openCapsCarrier ⊆ U_open \ H3.bodyCarrier ∧
      H3.carrier \ Set.range b.map ⊆ U_open := by
  classical
  let g := H.stage.toThickened.genus
  let bCh : Fin g ⊕ Fin g → FramedDiskBoundary M K :=
    Sum.elim H.stage.toThickened.basisA H.stage.toThickened.basisB
  let ch : ∀ x : Fin g ⊕ Fin g, SmoothModelGrope4D (bCh x) 3 := fun x =>
    match x with | Sum.inl j => H.childA j | Sum.inr j => H.childB j
  have hch_body_sub : ∀ x, SmoothModelGrope4D.bodyCarrier (ch x) ⊆ H.bodyCarrier := by
    rintro (j | j)
    · exact (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (H.childA l)) j).trans
        (subset_union_right.trans subset_union_left)
    · exact (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (H.childB l)) j).trans subset_union_right
  have hch_open_sub : ∀ x, SmoothModelGrope4D.openCapsCarrier (ch x) ⊆ H.openCapsCarrier := by
    rintro (j | j)
    · exact (subset_iUnion (fun l => SmoothModelGrope4D.openCapsCarrier (H.childA l)) j).trans subset_union_left
    · exact (subset_iUnion (fun l => SmoothModelGrope4D.openCapsCarrier (H.childB l)) j).trans subset_union_right
  have hch_inter : ∀ x, SmoothModelGrope4D.bodyCarrier (ch x) ∩ H.stage.toThickened.thickening =
      Set.range (bCh x).map := by
    rintro (j | j)
    · exact H.childA_inter_stage j
    · exact H.childB_inter_stage j
  have hch_open_disj : ∀ x, Disjoint (SmoothModelGrope4D.openCapsCarrier (ch x)) H.bodyCarrier := by
    rintro (j | j)
    · exact H.child_openCaps_disj_body (Sum.inl j)
    · exact H.child_openCaps_disj_body (Sum.inr j)
  have hEx : ∀ x : Fin g ⊕ Fin g,
      ∃ ch2 : SmoothModelGrope4D (bCh x) 2,
        SmoothModelGrope4D.bodyCarrier ch2 ⊆ SmoothModelGrope4D.bodyCarrier (ch x) ∧
        SmoothModelGrope4D.openCapsCarrier ch2 ⊆ U_open \
          (H.stage.toThickened.thickening ∪
            (⋃ y : Fin g ⊕ Fin g, if y = x then ∅ else SmoothModelGrope4D.bodyCarrier (ch y)) ∪
            SmoothModelGrope4D.bodyCarrier ch2) := by
    intro x
    let Z_oth : Set M := H.stage.toThickened.thickening ∪
      ⋃ y : Fin g ⊕ Fin g, if y = x then ∅ else SmoothModelGrope4D.bodyCarrier (ch y)
    have hZoth_cl : IsClosed Z_oth :=
      H.stage.toThickened.isCompact_thickening.isClosed.union
        (isClosed_iUnion_of_finite fun y => by
          split_ifs; exact isClosed_empty; exact (SmoothModelGrope4D.isCompact_bodyCarrier (ch y)).isClosed)
    let U_x : Set M := U_open \ Z_oth
    have hUx_o : IsOpen U_x := hU_open.sdiff hZoth_cl
    have hch_Ux : SmoothModelGrope4D.carrier (ch x) \ Set.range (bCh x).map ⊆ U_x := by
      rintro z ⟨hzC, hznb⟩
      rcases hzC with hzB | hzCap
      · have hnotb : z ∉ Set.range b.map := fun hb =>
          hznb ((hch_inter x).subset ⟨hzB, H.stage.toThickened.bdry_subset hb⟩)
        refine ⟨hH_U ⟨Or.inl (hch_body_sub x hzB), hnotb⟩, ?_⟩
        rintro (hSt | hOth)
        · exact hznb ((hch_inter x).subset ⟨hzB, hSt⟩)
        · rcases mem_iUnion.mp hOth with ⟨y, hy⟩
          split_ifs at hy with hyx
          · exact hy
          · have hpw : Disjoint (SmoothModelGrope4D.bodyCarrier (ch x)) (SmoothModelGrope4D.bodyCarrier (ch y)) := by
              have h1 : SmoothModelGrope4D.bodyCarrier (ch x) =
                  Sum.elim (fun l => SmoothModelGrope4D.bodyCarrier (H.childA l))
                    (fun l => SmoothModelGrope4D.bodyCarrier (H.childB l)) x := by cases x <;> rfl
              have h2 : SmoothModelGrope4D.bodyCarrier (ch y) =
                  Sum.elim (fun l => SmoothModelGrope4D.bodyCarrier (H.childA l))
                    (fun l => SmoothModelGrope4D.bodyCarrier (H.childB l)) y := by cases y <;> rfl
              rw [h1, h2]; exact H.child_body_pw (Ne.symm hyx)
            exact Set.disjoint_left.mp hpw hzB hy
      · rcases l17_5_grope_caps_sub_open_union_body (ch x) hzCap with hzO | hzB
        · have hnotb : z ∉ Set.range b.map := fun hb =>
            Set.disjoint_left.mp (hch_open_disj x) hzO (SmoothModelGrope4D.bdry_subset_bodyCarrier H hb)
          refine ⟨hH_U ⟨Or.inr (step1_grope_openCaps_sub_caps H (hch_open_sub x hzO)), hnotb⟩, ?_⟩
          rintro (hSt | hOth)
          · exact Set.disjoint_left.mp (hch_open_disj x) hzO (Or.inl (Or.inl hSt))
          · rcases mem_iUnion.mp hOth with ⟨y, hy⟩
            split_ifs at hy with hyx
            · exact hy
            · exact Set.disjoint_left.mp (hch_open_disj x) hzO (hch_body_sub y hy)
        · have hnotb : z ∉ Set.range b.map := fun hb =>
            hznb ((hch_inter x).subset ⟨hzB, H.stage.toThickened.bdry_subset hb⟩)
          refine ⟨hH_U ⟨Or.inl (hch_body_sub x hzB), hnotb⟩, ?_⟩
          rintro (hSt | hOth)
          · exact hznb ((hch_inter x).subset ⟨hzB, hSt⟩)
          · rcases mem_iUnion.mp hOth with ⟨y, hy⟩
            split_ifs at hy with hyx
            · exact hy
            · have hpw : Disjoint (SmoothModelGrope4D.bodyCarrier (ch x)) (SmoothModelGrope4D.bodyCarrier (ch y)) := by
                have h1 : SmoothModelGrope4D.bodyCarrier (ch x) =
                    Sum.elim (fun l => SmoothModelGrope4D.bodyCarrier (H.childA l))
                      (fun l => SmoothModelGrope4D.bodyCarrier (H.childB l)) x := by cases x <;> rfl
                have h2 : SmoothModelGrope4D.bodyCarrier (ch y) =
                    Sum.elim (fun l => SmoothModelGrope4D.bodyCarrier (H.childA l))
                      (fun l => SmoothModelGrope4D.bodyCarrier (H.childB l)) y := by cases y <;> rfl
                rw [h1, h2]; exact H.child_body_pw (Ne.symm hyx)
              exact Set.disjoint_left.mp hpw hzB hy
    obtain ⟨ch2, _, -, hch2_body, hch2_open, -, -, -, -, -, -⟩ :=
      p1bStep3_symContract_height3_to_height2_pushOff orient (ch x) U_x hUx_o
        (hU_K.mono_left sdiff_subset) hch_Ux
        (m := 0) (K_D := fun _ => K) (b_D := Fin.elim0) (fun t => Fin.elim0 t)
        (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
    exact ⟨ch2, hch2_body, fun z hz => ⟨(hch2_open hz).1.1, fun hb => hb.elim (hch2_open hz).1.2 (hch2_open hz).2⟩⟩
  choose ch2 hch2_body hch2_open using hEx
  let H3 : SmoothModelGrope4D b 3 :=
    { stage := H.stage
      childA := fun j => ch2 (Sum.inl j)
      childB := fun j => ch2 (Sum.inr j)
      childA_inter_stage := fun j =>
        Subset.antisymm
          ((inter_subset_inter_left _ (hch2_body (Sum.inl j))).trans (H.childA_inter_stage j).subset)
          (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (ch2 (Sum.inl j))) (H.stage.toThickened.basisA_subset j))
      childB_inter_stage := fun j =>
        Subset.antisymm
          ((inter_subset_inter_left _ (hch2_body (Sum.inr j))).trans (H.childB_inter_stage j).subset)
          (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (ch2 (Sum.inr j))) (H.stage.toThickened.basisB_subset j))
      child_body_pw := fun x₁ x₂ hne => by
        have h1 : Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (ch2 (Sum.inl j)))
            (fun j => SmoothModelGrope4D.bodyCarrier (ch2 (Sum.inr j))) x₁ ⊆
            Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (H.childA j))
              (fun j => SmoothModelGrope4D.bodyCarrier (H.childB j)) x₁ := by
          cases x₁ <;> exact hch2_body _
        have h2 : Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (ch2 (Sum.inl j)))
            (fun j => SmoothModelGrope4D.bodyCarrier (ch2 (Sum.inr j))) x₂ ⊆
            Sum.elim (fun j => SmoothModelGrope4D.bodyCarrier (H.childA j))
              (fun j => SmoothModelGrope4D.bodyCarrier (H.childB j)) x₂ := by
          cases x₂ <;> exact hch2_body _
        exact (H.child_body_pw hne).mono h1 h2
      child_openCaps_disj_body := fun x => by
        have hsub : SmoothModelGrope4D.openCapsCarrier (ch2 x) =
            Sum.elim (fun j => SmoothModelGrope4D.openCapsCarrier (ch2 (Sum.inl j)))
              (fun j => SmoothModelGrope4D.openCapsCarrier (ch2 (Sum.inr j))) x := by cases x <;> rfl
        change Disjoint (Sum.elim (fun j => SmoothModelGrope4D.openCapsCarrier (ch2 (Sum.inl j)))
            (fun j => SmoothModelGrope4D.openCapsCarrier (ch2 (Sum.inr j))) x) _
        rw [← hsub, Set.disjoint_left]
        intro z hzO hzB
        have h1 := hch2_open x hzO
        rcases hzB with (hSt | hA) | hB
        · exact h1.2 (Or.inl (Or.inl hSt))
        · rcases mem_iUnion.mp hA with ⟨j, hj⟩
          by_cases heq : (Sum.inl j : Fin g ⊕ Fin g) = x
          · subst heq; exact h1.2 (Or.inr hj)
          · exact h1.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨Sum.inl j, by simp only [heq, ↓reduceIte]; exact hch2_body (Sum.inl j) hj⟩)))
        · rcases mem_iUnion.mp hB with ⟨j, hj⟩
          by_cases heq : (Sum.inr j : Fin g ⊕ Fin g) = x
          · subst heq; exact h1.2 (Or.inr hj)
          · exact h1.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨Sum.inr j, by simp only [heq, ↓reduceIte]; exact hch2_body (Sum.inr j) hj⟩))) }
  have hH3_body : H3.bodyCarrier ⊆ H.bodyCarrier :=
    union_subset_union
      (union_subset_union Subset.rfl (iUnion_mono fun j => hch2_body (Sum.inl j)))
      (iUnion_mono fun j => hch2_body (Sum.inr j))
  have hH3_open : H3.openCapsCarrier ⊆ U_open \ H3.bodyCarrier := by
    intro z hz
    have hdisj : z ∉ H3.bodyCarrier := Set.disjoint_left.mp (step1_grope_openCaps_disj_body H3) hz
    rcases hz with hA | hB
    · rcases mem_iUnion.mp hA with ⟨j, hj⟩
      exact ⟨(hch2_open (Sum.inl j) hj).1, hdisj⟩
    · rcases mem_iUnion.mp hB with ⟨j, hj⟩
      exact ⟨(hch2_open (Sum.inr j) hj).1, hdisj⟩
  refine ⟨H3, rfl, hH3_body, hH3_open, ?_⟩
  rintro z ⟨hzB | hzC, hznb⟩
  · exact hH_U ⟨Or.inl (hH3_body hzB), hznb⟩
  · rcases l17_5_grope_caps_sub_open_union_body H3 hzC with hzO | hzB
    · exact (hH3_open hzO).1
    · exact hH_U ⟨Or.inl (hH3_body hzB), hznb⟩

set_option maxHeartbeats 2400000 in
/-- **Master Local Height `3 → 4` Grope Raiser (`p1bStep3_uniEng_raise_height3_to_height4_local`)**:
Given ANY single height-3 grope `G : SmoothModelGrope4D b 3` inside open `U_open`
(`G.carrier \ Set.range b.map ⊆ U_open`), raises `G` to a height-4 grope
`G4 : SmoothModelGrope4D b 4` strictly inside `U_open` (ZERO hop expansion)! -/
theorem p1bStep3_uniEng_raise_height3_to_height4_local
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 3)
    (U_open : Set M) (hU_open : IsOpen U_open) (hU_K : Disjoint U_open K)
    (hG_U : G.carrier \ Set.range b.map ⊆ U_open) :
    ∃ G4 : SmoothModelGrope4D b 4,
      G4.carrier \ Set.range b.map ⊆ U_open := by
  classical
  -- Step 1: Truncate B-side children of `G` from height `2 → 1` to get `(2, 1)` strictly inside `U_open`.
  let g0 := G.stage.toThickened.genus
  let Z_A0 : Set M := G.stage.toThickened.thickening ∪ ⋃ j : Fin g0, SmoothModelGrope4D.bodyCarrier (G.childA j)
  have hZA0_cl : IsClosed Z_A0 :=
    G.stage.toThickened.isCompact_thickening.isClosed.union
      (isClosed_iUnion_of_finite fun j => (SmoothModelGrope4D.isCompact_bodyCarrier (G.childA j)).isClosed)
  have hTr0 : ∀ j : Fin g0,
      ∃ G_B1 : SmoothModelGrope4D (G.stage.toThickened.basisB j) 1,
        SmoothModelGrope4D.bodyCarrier G_B1 ⊆ SmoothModelGrope4D.bodyCarrier (G.childB j) ∧
        SmoothModelGrope4D.openCapsCarrier G_B1 ⊆ U_open \
          (Z_A0 ∪ (⋃ j' : Fin g0, if j' = j then ∅ else SmoothModelGrope4D.bodyCarrier (G.childB j')) ∪
            SmoothModelGrope4D.bodyCarrier G_B1) := by
    intro j
    let Z_othB : Set M := ⋃ j' : Fin g0, if j' = j then ∅ else SmoothModelGrope4D.bodyCarrier (G.childB j')
    have hZothB_cl : IsClosed Z_othB := isClosed_iUnion_of_finite fun j' => by
      split_ifs; exact isClosed_empty; exact (SmoothModelGrope4D.isCompact_bodyCarrier (G.childB j')).isClosed
    let U_j : Set M := U_open \ (Z_A0 ∪ Z_othB)
    have hUj_open : IsOpen U_j := hU_open.sdiff (hZA0_cl.union hZothB_cl)
    have hChildB_Uj : SmoothModelGrope4D.carrier (G.childB j) \ Set.range (G.stage.toThickened.basisB j).map ⊆ U_j := by
      rintro y ⟨hyC, hynb⟩
      rcases hyC with hyB | hyCap
      · have hnotb : y ∉ Set.range b.map := fun hb =>
          hynb ((G.childB_inter_stage j).subset ⟨hyB, G.stage.toThickened.bdry_subset hb⟩)
        refine ⟨hG_U ⟨Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hyB⟩)), hnotb⟩, ?_⟩
        rintro ((hySt | hyA) | hyOth)
        · exact hynb ((G.childB_inter_stage j).subset ⟨hyB, hySt⟩)
        · rcases mem_iUnion.mp hyA with ⟨j', hj'⟩
          exact Set.disjoint_left.mp (G.child_body_pw (show (Sum.inr j : Fin g0 ⊕ Fin g0) ≠ Sum.inl j' from Sum.inr_ne_inl)) hyB hj'
        · rcases mem_iUnion.mp hyOth with ⟨j', hj'⟩
          split_ifs at hj' with hjj
          · exact hj'
          · exact Set.disjoint_left.mp (G.child_body_pw (show (Sum.inr j : Fin g0 ⊕ Fin g0) ≠ Sum.inr j' from fun h => hjj (Sum.inr.inj h).symm)) hyB hj'
      · rcases l17_5_grope_caps_sub_open_union_body (G.childB j) hyCap with hyO | hyB
        · have hnotb : y ∉ Set.range b.map := fun hb =>
            Set.disjoint_left.mp (G.child_openCaps_disj_body (Sum.inr j)) hyO (SmoothModelGrope4D.bdry_subset_bodyCarrier G hb)
          refine ⟨hG_U ⟨Or.inr (step1_grope_openCaps_sub_caps G (Or.inr (mem_iUnion.mpr ⟨j, hyO⟩))), hnotb⟩, ?_⟩
          rintro ((hySt | hyA) | hyOth)
          · exact Set.disjoint_left.mp (G.child_openCaps_disj_body (Sum.inr j)) hyO (Or.inl (Or.inl hySt))
          · exact Set.disjoint_left.mp (G.child_openCaps_disj_body (Sum.inr j)) hyO (Or.inl (Or.inr hyA))
          · rcases mem_iUnion.mp hyOth with ⟨j', hj'⟩
            split_ifs at hj' with hjj
            · exact hj'
            · exact Set.disjoint_left.mp (G.child_openCaps_disj_body (Sum.inr j)) hyO (Or.inr (mem_iUnion.mpr ⟨j', hj'⟩))
        · have hnotb : y ∉ Set.range b.map := fun hb =>
            hynb ((G.childB_inter_stage j).subset ⟨hyB, G.stage.toThickened.bdry_subset hb⟩)
          refine ⟨hG_U ⟨Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hyB⟩)), hnotb⟩, ?_⟩
          rintro ((hySt | hyA) | hyOth)
          · exact hynb ((G.childB_inter_stage j).subset ⟨hyB, hySt⟩)
          · rcases mem_iUnion.mp hyA with ⟨j', hj'⟩
            exact Set.disjoint_left.mp (G.child_body_pw (show (Sum.inr j : Fin g0 ⊕ Fin g0) ≠ Sum.inl j' from Sum.inr_ne_inl)) hyB hj'
          · rcases mem_iUnion.mp hyOth with ⟨j', hj'⟩
            split_ifs at hj' with hjj
            · exact hj'
            · exact Set.disjoint_left.mp (G.child_body_pw (show (Sum.inr j : Fin g0 ⊕ Fin g0) ≠ Sum.inr j' from fun h => hjj (Sum.inr.inj h).symm)) hyB hj'
    obtain ⟨G_B1, _, -, hGB1_body, hGB1_open, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
      p1bStep3_symContract_height2_to_height1_pushOff orient (G.childB j) U_j hUj_open
        (hU_K.mono_left sdiff_subset) hChildB_Uj
        (m := 0) (K_D := fun _ => K) (b_D := Fin.elim0) (fun t => Fin.elim0 t)
        (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
    refine ⟨G_B1, ?_, fun y hy => ?_⟩
    · rw [hGB1_body]; exact subset_union_left.trans subset_union_left
    · have h1 := hGB1_open hy
      refine ⟨h1.1.1, ?_⟩
      rintro (hbad | hB1)
      · exact h1.1.2 hbad
      · rw [hGB1_body] at hB1; exact h1.2 hB1
  choose G_B1 hGB1_body hGB1_open using hTr0
  let G_21 : SmoothModelAsymGrope4D b 2 1 :=
    { stage := G.stage
      childA := G.childA
      childB := G_B1
      childA_inter_stage := G.childA_inter_stage
      childB_inter_stage := fun j =>
        Subset.antisymm
          ((inter_subset_inter_left _ (hGB1_body j)).trans (G.childB_inter_stage j).subset)
          (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G_B1 j)) (G.stage.toThickened.basisB_subset j))
      child_body_pw := by
        rintro (j₁ | j₁) (j₂ | j₂) hne
        · exact G.child_body_pw hne
        · exact (G.child_body_pw hne).mono_right (hGB1_body j₂)
        · exact (G.child_body_pw hne).mono_left (hGB1_body j₁)
        · exact (G.child_body_pw hne).mono (hGB1_body j₁) (hGB1_body j₂)
      child_openCaps_disj_body := by
        rintro (j | j)
        · exact (G.child_openCaps_disj_body (Sum.inl j)).mono_right
            (union_subset_union_right _ (iUnion_mono hGB1_body))
        · refine Set.disjoint_left.mpr fun y hyO hyBody => ?_
          have h1 := hGB1_open j hyO
          rcases hyBody with (hySt | hyA) | hyB
          · exact h1.2 (Or.inl (Or.inl (Or.inl hySt)))
          · exact h1.2 (Or.inl (Or.inl (Or.inr hyA)))
          · rcases mem_iUnion.mp hyB with ⟨j', hj'⟩
            by_cases hjj : j' = j
            · subst hjj; exact h1.2 (Or.inr hj')
            · exact h1.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨j', by simp only [hjj, ↓reduceIte]; exact hGB1_body j' hj'⟩))) }
  have h21_body : G_21.bodyCarrier \ Set.range b.map ⊆ U_open := by
    rintro y ⟨hyB, hynb⟩
    have hsub : G_21.bodyCarrier ⊆ G.bodyCarrier := union_subset_union_right _ (iUnion_mono hGB1_body)
    exact hG_U ⟨Or.inl (hsub hyB), hynb⟩
  have h21_caps : G_21.openCapsACarrier ∪ G_21.openCapsBCarrier ⊆ U_open := by
    refine union_subset (iUnion_subset fun j y hy => ?_) (iUnion_subset fun j => (hGB1_open j).trans sdiff_subset)
    have hnotb : y ∉ Set.range b.map := fun hb =>
      Set.disjoint_left.mp (G.child_openCaps_disj_body (Sum.inl j)) hy (SmoothModelGrope4D.bdry_subset_bodyCarrier G hb)
    exact hG_U ⟨Or.inr (step1_grope_openCaps_sub_caps G (Or.inl (mem_iUnion.mpr ⟨j, hy⟩))), hnotb⟩
  -- Step 2: Round 1 `(2, 1) →sep (2, 1) →17.5 (2, 3)`.
  obtain ⟨G_sep1, -, hS1_body, hS1_caps, hS1_sep⟩ :=
    p1bStep3_uniEng_local_lemma17_4 orient G_21 U_open hU_open hU_K h21_body h21_caps
  obtain ⟨G_23, -, h23_body, h23_caps⟩ :=
    p1bStep3_uniEng_local_lemma17_5 orient G_sep1 U_open hU_open hU_K hS1_body hS1_caps hS1_sep
  -- Step 3: Swap `(2, 3) → (3, 2)` and truncate B-side children (`2 → 1`) to get `(3, 1)`.
  let G_32 : SmoothModelAsymGrope4D b 3 2 := G_23.swap
  have h32_body : G_32.bodyCarrier \ Set.range b.map ⊆ U_open := by rw [G_23.swap_bodyCarrier]; exact h23_body
  have h32_caps : G_32.openCapsACarrier ∪ G_32.openCapsBCarrier ⊆ U_open := (union_comm _ _).symm ▸ h23_caps
  let g1 := G_32.stage.toThickened.genus
  let Z_A1 : Set M := G_32.stage.toThickened.thickening ∪ ⋃ j : Fin g1, SmoothModelGrope4D.bodyCarrier (G_32.childA j)
  have hZA1_cl : IsClosed Z_A1 :=
    G_32.stage.toThickened.isCompact_thickening.isClosed.union
      (isClosed_iUnion_of_finite fun j => (SmoothModelGrope4D.isCompact_bodyCarrier (G_32.childA j)).isClosed)
  have hTr1 : ∀ j : Fin g1,
      ∃ G_B1' : SmoothModelGrope4D (G_32.stage.toThickened.basisB j) 1,
        SmoothModelGrope4D.bodyCarrier G_B1' ⊆ SmoothModelGrope4D.bodyCarrier (G_32.childB j) ∧
        SmoothModelGrope4D.openCapsCarrier G_B1' ⊆ U_open \
          (Z_A1 ∪ (⋃ j' : Fin g1, if j' = j then ∅ else SmoothModelGrope4D.bodyCarrier (G_32.childB j')) ∪
            SmoothModelGrope4D.bodyCarrier G_B1') := by
    intro j
    let Z_othB : Set M := ⋃ j' : Fin g1, if j' = j then ∅ else SmoothModelGrope4D.bodyCarrier (G_32.childB j')
    have hZothB_cl : IsClosed Z_othB := isClosed_iUnion_of_finite fun j' => by
      split_ifs; exact isClosed_empty; exact (SmoothModelGrope4D.isCompact_bodyCarrier (G_32.childB j')).isClosed
    let U_j : Set M := U_open \ (Z_A1 ∪ Z_othB)
    have hUj_open : IsOpen U_j := hU_open.sdiff (hZA1_cl.union hZothB_cl)
    have hChildB_Uj : SmoothModelGrope4D.carrier (G_32.childB j) \ Set.range (G_32.stage.toThickened.basisB j).map ⊆ U_j := by
      rintro y ⟨hyC, hynb⟩
      rcases hyC with hyB | hyCap
      · have hnotb : y ∉ Set.range b.map := fun hb =>
          hynb ((G_32.childB_inter_stage j).subset ⟨hyB, G_32.stage.toThickened.bdry_subset hb⟩)
        refine ⟨h32_body ⟨Or.inr (mem_iUnion.mpr ⟨j, hyB⟩), hnotb⟩, ?_⟩
        rintro ((hySt | hyA) | hyOth)
        · exact hynb ((G_32.childB_inter_stage j).subset ⟨hyB, hySt⟩)
        · rcases mem_iUnion.mp hyA with ⟨j', hj'⟩
          exact Set.disjoint_left.mp (G_32.child_body_pw (show (Sum.inr j : Fin g1 ⊕ Fin g1) ≠ Sum.inl j' from Sum.inr_ne_inl)) hyB hj'
        · rcases mem_iUnion.mp hyOth with ⟨j', hj'⟩
          split_ifs at hj' with hjj
          · exact hj'
          · exact Set.disjoint_left.mp (G_32.child_body_pw (show (Sum.inr j : Fin g1 ⊕ Fin g1) ≠ Sum.inr j' from fun h => hjj (Sum.inr.inj h).symm)) hyB hj'
      · rcases l17_5_grope_caps_sub_open_union_body (G_32.childB j) hyCap with hyO | hyB
        · refine ⟨h32_caps (Or.inr (mem_iUnion.mpr ⟨j, hyO⟩)), ?_⟩
          rintro ((hySt | hyA) | hyOth)
          · exact Set.disjoint_left.mp (G_32.child_openCaps_disj_body (Sum.inr j)) hyO (Or.inl (Or.inl hySt))
          · exact Set.disjoint_left.mp (G_32.child_openCaps_disj_body (Sum.inr j)) hyO (Or.inl (Or.inr hyA))
          · rcases mem_iUnion.mp hyOth with ⟨j', hj'⟩
            split_ifs at hj' with hjj
            · exact hj'
            · exact Set.disjoint_left.mp (G_32.child_openCaps_disj_body (Sum.inr j)) hyO (Or.inr (mem_iUnion.mpr ⟨j', hj'⟩))
        · have hnotb : y ∉ Set.range b.map := fun hb =>
            hynb ((G_32.childB_inter_stage j).subset ⟨hyB, G_32.stage.toThickened.bdry_subset hb⟩)
          refine ⟨h32_body ⟨Or.inr (mem_iUnion.mpr ⟨j, hyB⟩), hnotb⟩, ?_⟩
          rintro ((hySt | hyA) | hyOth)
          · exact hynb ((G_32.childB_inter_stage j).subset ⟨hyB, hySt⟩)
          · rcases mem_iUnion.mp hyA with ⟨j', hj'⟩
            exact Set.disjoint_left.mp (G_32.child_body_pw (show (Sum.inr j : Fin g1 ⊕ Fin g1) ≠ Sum.inl j' from Sum.inr_ne_inl)) hyB hj'
          · rcases mem_iUnion.mp hyOth with ⟨j', hj'⟩
            split_ifs at hj' with hjj
            · exact hj'
            · exact Set.disjoint_left.mp (G_32.child_body_pw (show (Sum.inr j : Fin g1 ⊕ Fin g1) ≠ Sum.inr j' from fun h => hjj (Sum.inr.inj h).symm)) hyB hj'
    obtain ⟨G_B1', _, -, hGB1_body, hGB1_open, -, -, -, -, -, -, -, -, -, -, -, -⟩ :=
      p1bStep3_symContract_height2_to_height1_pushOff orient (G_32.childB j) U_j hUj_open
        (hU_K.mono_left sdiff_subset) hChildB_Uj
        (m := 0) (K_D := fun _ => K) (b_D := Fin.elim0) (fun t => Fin.elim0 t)
        (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
    refine ⟨G_B1', ?_, fun y hy => ?_⟩
    · rw [hGB1_body]; exact subset_union_left.trans subset_union_left
    · have h1 := hGB1_open hy
      refine ⟨h1.1.1, ?_⟩
      rintro (hbad | hB1)
      · exact h1.1.2 hbad
      · rw [hGB1_body] at hB1; exact h1.2 hB1
  choose G_B1' hGB1'_body hGB1'_open using hTr1
  let G_31 : SmoothModelAsymGrope4D b 3 1 :=
    { stage := G_32.stage
      childA := G_32.childA
      childB := G_B1'
      childA_inter_stage := G_32.childA_inter_stage
      childB_inter_stage := fun j =>
        Subset.antisymm
          ((inter_subset_inter_left _ (hGB1'_body j)).trans (G_32.childB_inter_stage j).subset)
          (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G_B1' j)) (G_32.stage.toThickened.basisB_subset j))
      child_body_pw := by
        rintro (j₁ | j₁) (j₂ | j₂) hne
        · exact G_32.child_body_pw hne
        · exact (G_32.child_body_pw hne).mono_right (hGB1'_body j₂)
        · exact (G_32.child_body_pw hne).mono_left (hGB1'_body j₁)
        · exact (G_32.child_body_pw hne).mono (hGB1'_body j₁) (hGB1'_body j₂)
      child_openCaps_disj_body := by
        rintro (j | j)
        · exact (G_32.child_openCaps_disj_body (Sum.inl j)).mono_right
            (union_subset_union_right _ (iUnion_mono hGB1'_body))
        · refine Set.disjoint_left.mpr fun y hyO hyBody => ?_
          have h1 := hGB1'_open j hyO
          rcases hyBody with (hySt | hyA) | hyB
          · exact h1.2 (Or.inl (Or.inl (Or.inl hySt)))
          · exact h1.2 (Or.inl (Or.inl (Or.inr hyA)))
          · rcases mem_iUnion.mp hyB with ⟨j', hj'⟩
            by_cases hjj : j' = j
            · subst hjj; exact h1.2 (Or.inr hj')
            · exact h1.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨j', by simp only [hjj, ↓reduceIte]; exact hGB1'_body j' hj'⟩))) }
  have h31_body : G_31.bodyCarrier \ Set.range b.map ⊆ U_open :=
    (sdiff_subset_sdiff_left (union_subset_union_right _ (iUnion_mono hGB1'_body))).trans h32_body
  have h31_caps : G_31.openCapsACarrier ∪ G_31.openCapsBCarrier ⊆ U_open :=
    union_subset (subset_union_left.trans h32_caps) (iUnion_subset fun j => (hGB1'_open j).trans sdiff_subset)
  -- Step 4: Round 2 `(3, 1) →sep (3, 1) →17.5 (3, 4)`.
  obtain ⟨G_sep2, -, hS2_body, hS2_caps, hS2_sep⟩ :=
    p1bStep3_uniEng_local_lemma17_4 orient G_31 U_open hU_open hU_K h31_body h31_caps
  obtain ⟨G_34, -, h34_body, h34_caps⟩ :=
    p1bStep3_uniEng_local_lemma17_5 orient G_sep2 U_open hU_open hU_K hS2_body hS2_caps hS2_sep
  -- Step 5: Contract each `G_34.childB j` (`4 → 3`) inside its own body-avoiding open subset of `U_open`!
  let g2 := G_34.stage.toThickened.genus
  let Z_A2 : Set M := G_34.stage.toThickened.thickening ∪ ⋃ j : Fin g2, SmoothModelGrope4D.bodyCarrier (G_34.childA j)
  have hZA2_cl : IsClosed Z_A2 :=
    G_34.stage.toThickened.isCompact_thickening.isClosed.union
      (isClosed_iUnion_of_finite fun j => (SmoothModelGrope4D.isCompact_bodyCarrier (G_34.childA j)).isClosed)
  have hTr2 : ∀ j : Fin g2,
      ∃ G_B3 : SmoothModelGrope4D (G_34.stage.toThickened.basisB j) 3,
        SmoothModelGrope4D.bodyCarrier G_B3 ⊆ SmoothModelGrope4D.bodyCarrier (G_34.childB j) ∧
        SmoothModelGrope4D.openCapsCarrier G_B3 ⊆ U_open \
          (Z_A2 ∪ (⋃ j' : Fin g2, if j' = j then ∅ else SmoothModelGrope4D.bodyCarrier (G_34.childB j')) ∪
            SmoothModelGrope4D.bodyCarrier G_B3) := by
    intro j
    let Z_othB : Set M := ⋃ j' : Fin g2, if j' = j then ∅ else SmoothModelGrope4D.bodyCarrier (G_34.childB j')
    have hZothB_cl : IsClosed Z_othB := isClosed_iUnion_of_finite fun j' => by
      split_ifs; exact isClosed_empty; exact (SmoothModelGrope4D.isCompact_bodyCarrier (G_34.childB j')).isClosed
    let U_j : Set M := U_open \ (Z_A2 ∪ Z_othB)
    have hUj_open : IsOpen U_j := hU_open.sdiff (hZA2_cl.union hZothB_cl)
    have hChildB_Uj : SmoothModelGrope4D.carrier (G_34.childB j) \ Set.range (G_34.stage.toThickened.basisB j).map ⊆ U_j := by
      rintro y ⟨hyC, hynb⟩
      rcases hyC with hyB | hyCap
      · have hnotb : y ∉ Set.range b.map := fun hb =>
          hynb ((G_34.childB_inter_stage j).subset ⟨hyB, G_34.stage.toThickened.bdry_subset hb⟩)
        refine ⟨h34_body ⟨Or.inr (mem_iUnion.mpr ⟨j, hyB⟩), hnotb⟩, ?_⟩
        rintro ((hySt | hyA) | hyOth)
        · exact hynb ((G_34.childB_inter_stage j).subset ⟨hyB, hySt⟩)
        · rcases mem_iUnion.mp hyA with ⟨j', hj'⟩
          exact Set.disjoint_left.mp (G_34.child_body_pw (show (Sum.inr j : Fin g2 ⊕ Fin g2) ≠ Sum.inl j' from Sum.inr_ne_inl)) hyB hj'
        · rcases mem_iUnion.mp hyOth with ⟨j', hj'⟩
          split_ifs at hj' with hjj
          · exact hj'
          · exact Set.disjoint_left.mp (G_34.child_body_pw (show (Sum.inr j : Fin g2 ⊕ Fin g2) ≠ Sum.inr j' from fun h => hjj (Sum.inr.inj h).symm)) hyB hj'
      · rcases l17_5_grope_caps_sub_open_union_body (G_34.childB j) hyCap with hyO | hyB
        · refine ⟨h34_caps (Or.inr (mem_iUnion.mpr ⟨j, hyO⟩)), ?_⟩
          rintro ((hySt | hyA) | hyOth)
          · exact Set.disjoint_left.mp (G_34.child_openCaps_disj_body (Sum.inr j)) hyO (Or.inl (Or.inl hySt))
          · exact Set.disjoint_left.mp (G_34.child_openCaps_disj_body (Sum.inr j)) hyO (Or.inl (Or.inr hyA))
          · rcases mem_iUnion.mp hyOth with ⟨j', hj'⟩
            split_ifs at hj' with hjj
            · exact hj'
            · exact Set.disjoint_left.mp (G_34.child_openCaps_disj_body (Sum.inr j)) hyO (Or.inr (mem_iUnion.mpr ⟨j', hj'⟩))
        · have hnotb : y ∉ Set.range b.map := fun hb =>
            hynb ((G_34.childB_inter_stage j).subset ⟨hyB, G_34.stage.toThickened.bdry_subset hb⟩)
          refine ⟨h34_body ⟨Or.inr (mem_iUnion.mpr ⟨j, hyB⟩), hnotb⟩, ?_⟩
          rintro ((hySt | hyA) | hyOth)
          · exact hynb ((G_34.childB_inter_stage j).subset ⟨hyB, hySt⟩)
          · rcases mem_iUnion.mp hyA with ⟨j', hj'⟩
            exact Set.disjoint_left.mp (G_34.child_body_pw (show (Sum.inr j : Fin g2 ⊕ Fin g2) ≠ Sum.inl j' from Sum.inr_ne_inl)) hyB hj'
          · rcases mem_iUnion.mp hyOth with ⟨j', hj'⟩
            split_ifs at hj' with hjj
            · exact hj'
            · exact Set.disjoint_left.mp (G_34.child_body_pw (show (Sum.inr j : Fin g2 ⊕ Fin g2) ≠ Sum.inr j' from fun h => hjj (Sum.inr.inj h).symm)) hyB hj'
    obtain ⟨G_B3, -, hGB3_body, hGB3_open, -⟩ :=
      p1bStep3_uniEng_contract_height4_to_height3_local orient (G_34.childB j) U_j hUj_open
        (hU_K.mono_left sdiff_subset) hChildB_Uj
    exact ⟨G_B3, hGB3_body, fun y hy => ⟨(hGB3_open hy).1.1, fun hb => hb.elim (hGB3_open hy).1.2 (hGB3_open hy).2⟩⟩
  choose G_B3 hGB3_body hGB3_open using hTr2
  let G4 : SmoothModelGrope4D b 4 :=
    { stage := G_34.stage
      childA := G_34.childA
      childB := G_B3
      childA_inter_stage := G_34.childA_inter_stage
      childB_inter_stage := fun j =>
        Subset.antisymm
          ((inter_subset_inter_left _ (hGB3_body j)).trans (G_34.childB_inter_stage j).subset)
          (subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (G_B3 j)) (G_34.stage.toThickened.basisB_subset j))
      child_body_pw := by
        rintro (j₁ | j₁) (j₂ | j₂) hne
        · exact G_34.child_body_pw hne
        · exact (G_34.child_body_pw hne).mono_right (hGB3_body j₂)
        · exact (G_34.child_body_pw hne).mono_left (hGB3_body j₁)
        · exact (G_34.child_body_pw hne).mono (hGB3_body j₁) (hGB3_body j₂)
      child_openCaps_disj_body := by
        rintro (j | j)
        · exact (G_34.child_openCaps_disj_body (Sum.inl j)).mono_right
            (union_subset_union_right _ (iUnion_mono hGB3_body))
        · refine Set.disjoint_left.mpr fun y hyO hyBody => ?_
          have h1 := hGB3_open j hyO
          rcases hyBody with (hySt | hyA) | hyB
          · exact h1.2 (Or.inl (Or.inl (Or.inl hySt)))
          · exact h1.2 (Or.inl (Or.inl (Or.inr hyA)))
          · rcases mem_iUnion.mp hyB with ⟨j', hj'⟩
            by_cases hjj : j' = j
            · subst hjj; exact h1.2 (Or.inr hj')
            · exact h1.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨j', by simp only [hjj, ↓reduceIte]; exact hGB3_body j' hj'⟩))) }
  refine ⟨G4, ?_⟩
  have hG4_body : G4.bodyCarrier ⊆ G_34.bodyCarrier :=
    union_subset_union_right _ (iUnion_mono hGB3_body)
  have hG4_open : G4.openCapsCarrier ⊆ U_open :=
    union_subset
      (iUnion_subset fun j y hy => h34_caps (Or.inl (mem_iUnion.mpr ⟨j, hy⟩)))
      (iUnion_subset fun j => (hGB3_open j).trans sdiff_subset)
  rintro y ⟨hyB | hyC, hynb⟩
  · exact h34_body ⟨hG4_body hyB, hynb⟩
  · rcases l17_5_grope_caps_sub_open_union_body G4 hyC with hyO | hyB
    · exact hG4_open hyO
    · exact h34_body ⟨hG4_body hyB, hynb⟩

/-- **Local Height `2 → 4` Grope Raiser (`p1bStep3_uniEng_raise_height2_to_height4_local`)**:
Chains `raise_height2_to_height3_local` and `raise_height3_to_height4_local` strictly inside `U_open`! -/
theorem p1bStep3_uniEng_raise_height2_to_height4_local
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b 2)
    (U_open : Set M) (hU_open : IsOpen U_open) (hU_K : Disjoint U_open K)
    (hG_U : G.carrier \ Set.range b.map ⊆ U_open) :
    ∃ G4 : SmoothModelGrope4D b 4,
      G4.carrier \ Set.range b.map ⊆ U_open := by
  obtain ⟨G3, hG3_U⟩ := p1bStep3_uniEng_raise_height2_to_height3_local orient G U_open hU_open hU_K hG_U
  exact p1bStep3_uniEng_raise_height3_to_height4_local orient G3 U_open hU_open hU_K hG3_U

end LocalLemma175AndRaise

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniEng_local_lemma17_5
#print axioms Poincare4DModern.Core.p1bStep3_uniEng_raise_height2_to_height3_local
#print axioms Poincare4DModern.Core.p1bStep3_uniEng_contract_height4_to_height3_local
#print axioms Poincare4DModern.Core.p1bStep3_uniEng_raise_height3_to_height4_local
#print axioms Poincare4DModern.Core.p1bStep3_uniEng_raise_height2_to_height4_local
