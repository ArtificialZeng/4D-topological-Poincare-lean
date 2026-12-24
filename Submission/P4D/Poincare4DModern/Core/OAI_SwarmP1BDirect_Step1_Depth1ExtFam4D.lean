import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Depth1Shared4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 5e): Simultaneous Exterior `(G_kept, T_ext, D_ext)` Family
(`OAI_SwarmP1BDirect_Step1_Depth1ExtFam4D`)
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 4 — Simultaneous Exterior `(G_kept, T_ext, D_ext)` Family -/

/-- Simultaneously builds pairwise-disjoint exterior `(G_kept h, T_ext h, D_ext h)` for EVERY
handle `h = ⟨k, j⟩` of a standardized `(a + 1, 1)` asymmetric grope family `G`. -/
theorem step1_prepare_exterior_family
    {K : Set M} {κ : Type} {a : ℕ} {b : κ → FramedDiskBoundary M K}
    (G : ∀ k : κ, SmoothModelAsymGrope4D (b k) (a + 1) 1)
    (δ_A Λ_A δ_B Λ_B : ∀ k, Fin (G k).stage.toThickened.genus → ℝ)
    (hA_bds : ∀ k j, 0 < δ_A k j ∧ δ_A k j ≤ 1 / 8 ∧ 0 < Λ_A k j ∧ Λ_A k j ≤ 1 / 2)
    (hB_bds : ∀ k j, 0 < δ_B k j ∧ δ_B k j ≤ 1 / 8 ∧ 0 < Λ_B k j ∧ Λ_B k j ≤ 1 / 2)
    (hGA_col : ∀ k j (p : StandardHandle), 1 - δ_A k j / 4 ≤ ‖(p.1 : Euc2)‖ →
      ((G k).childA j).stage.baseMap (handleToEuc4 p) =
        (G k).stage.torusMap j (extBasisModel4D false (collarLinMap (Λ_A k j) (handleToEuc4 p))))
    (hSB_col : ∀ k j (p : StandardHandle), 1 - δ_B k j / 4 ≤ ‖(p.1 : Euc2)‖ →
      ((G k).childB j).stage.baseMap (handleToEuc4 p) =
        (G k).stage.torusMap j (extBasisModel4D true (collarLinMap (Λ_B k j) (handleToEuc4 p))))
    (W : κ → Set M) (Z_avoid : Set M)
    (hW_open : ∀ k, IsOpen (W k)) (hW_K : ∀ k, Disjoint (W k) K) (hW_Z : ∀ k, Disjoint (W k) Z_avoid)
    (_hZ_cl : IsClosed Z_avoid)
    (hBody_sub : ∀ k, (G k).bodyCarrier \ Set.range (b k).map ⊆ W k)
    (hCaps_sub : ∀ k, (G k).openCapsACarrier ∪ (G k).openCapsBCarrier ⊆ W k)
    (hBody_pw : Pairwise fun k₁ k₂ => Disjoint (G k₁).bodyCarrier (G k₂).bodyCarrier)
    (hOpenCaps_disj : ∀ k₁ k₂,
      Disjoint ((G k₁).openCapsACarrier ∪ (G k₁).openCapsBCarrier) (G k₂).bodyCarrier)
    (hW_lf : LocallyFinite fun k => W k ∪ Set.range (b k).map) :
    let H := Σ k : κ, Fin (G k).stage.toThickened.genus
    let α_ext : ℝ := gropeShiftBound (a + 1)
    let ρ_ext : ℝ := Real.sin α_ext / 8
    ∃ (ε δ_B' : H → ℝ) (b_ext : H → FramedDiskBoundary M K)
      (G_kept : ∀ h : H, SmoothModelGrope4D ((G h.1).stage.toThickened.basisA h.2) (a + 1))
      (T_ext : ∀ h : H, SmoothModelGrope4D (b_ext h) (a + 1))
      (D_ext : ∀ h : H, SmoothCap4D (b_ext h)),
      (∀ h, 0 < ε h ∧ ε h ≤ 1 / 8 ∧ 0 < δ_B' h ∧ δ_B' h ≤ 1 / 32) ∧
      (∀ h, SmoothModelGrope4D.bodyCarrier (G_kept h) ⊆ SmoothModelGrope4D.bodyCarrier ((G h.1).childA h.2) ∧
        SmoothModelGrope4D.capsCarrier (G_kept h) ⊆ SmoothModelGrope4D.capsCarrier ((G h.1).childA h.2) ∧
        SmoothModelGrope4D.openCapsCarrier (G_kept h) ⊆ SmoothModelGrope4D.openCapsCarrier ((G h.1).childA h.2)) ∧
      (∀ h, SmoothModelGrope4D.bodyCarrier (T_ext h) ⊆ W h.1 ∧
        SmoothModelGrope4D.capsCarrier (T_ext h) ⊆ SmoothModelGrope4D.capsCarrier ((G h.1).childA h.2) ∧
        SmoothModelGrope4D.openCapsCarrier (T_ext h) ⊆ SmoothModelGrope4D.openCapsCarrier ((G h.1).childA h.2) ∧
        Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext h)) Z_avoid) ∧
      (Pairwise fun h₁ h₂ : H =>
        Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext h₁)) (SmoothModelGrope4D.bodyCarrier (T_ext h₂))) ∧
      (∀ h₁ h₂ : H, Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext h₁)) (SmoothModelGrope4D.bodyCarrier (G_kept h₂))) ∧
      (∀ (h : H) (k : κ), Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext h)) (G k).stage.toThickened.thickening) ∧
      (∀ h₁ h₂ : H, Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext h₁))
        ((G h₂.1).childB h₂.2).stage.toThickened.thickening) ∧
      (∀ h : H, SmoothModelGrope4D.bodyCarrier (T_ext h) ∩ Set.range (D_ext h).disc.framing = Set.range (b_ext h).map) ∧
      (∀ h₁ h₂ : H, h₁ ≠ h₂ → Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext h₁)) (Set.range (D_ext h₂).disc.framing)) ∧
      (∀ h : H, Set.InjOn (D_ext h).disc.framing Set.univ ∧ Set.range (D_ext h).disc.framing ⊆ W h.1 ∧
        Disjoint (Set.range (D_ext h).disc.framing) Z_avoid) ∧
      (Pairwise fun h₁ h₂ : H => Disjoint (Set.range (D_ext h₁).disc.framing) (Set.range (D_ext h₂).disc.framing)) ∧
      (∀ h₁ h₂ : H, Disjoint (Set.range (D_ext h₁).disc.framing) (SmoothModelGrope4D.bodyCarrier (G_kept h₂))) ∧
      (∀ (h : H) (k : κ), Disjoint (Set.range (D_ext h).disc.framing) (G k).stage.toThickened.thickening) ∧
      (∀ h₁ h₂ : H, h₁ ≠ h₂ → Disjoint (Set.range (D_ext h₁).disc.framing)
        ((G h₂.1).childB h₂.2).stage.toThickened.thickening) ∧
      (∀ (h : H) (l : Fin ((G h.1).childB h.2).stage.toThickened.genus),
        Disjoint (Set.range (D_ext h).disc.framing)
          (((G h.1).childB h.2).stage.torusMap l '' modelPuncturedTorus4D)) ∧
      (∀ (h : H) (k : κ), Disjoint (Set.range (D_ext h).disc.framing) ((G k).capsACarrier ∪ (G k).capsBCarrier)) ∧
      (∀ (h : H) (k : κ), Disjoint (SmoothModelGrope4D.bodyCarrier (T_ext h))
        ((G k).openCapsACarrier ∪ (G k).openCapsBCarrier)) ∧
      (∀ h (p : StandardHandle),
        (D_ext h).disc.framing p =
          (G h.1).stage.torusMap h.2 (extLinkingAnnulus4D (ε h) α_ext ρ_ext (extAffMerid (handleToEuc4 p)))) ∧
      (∀ (h : H) (s : ℝ) (_hs : |s| ≤ 1 / 8) (hv : WithLp.toLp 2 ![0, s] ∈ ClosedD2),
        let S_B := ((G h.1).childB h.2).stage
        let u_h := extMeridHitPt (ε h) (Λ_B h.1 h.2) ρ_ext s
        let v_s : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], hv⟩
        1 - δ_B' h < ‖u_h‖ ∧ ‖u_h‖ < 1 ∧
        (D_ext h).disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, v_s) =
          S_B.baseMap (euc2ProdToEuc4 (u_h, 0)) ∧
        (∀ (x : ClosedD2) (y : M), y ∈ S_B.toThickened.coreSurface →
          (D_ext h).disc.framing (x, v_s) = y →
          x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = S_B.baseMap (euc2ProdToEuc4 (u_h, 0))) ∧
        IsManifoldTransverseAt 4
          (fun x : Euc2 => (G h.1).stage.torusMap h.2 (extLinkingAnnulus4D (ε h) α_ext ρ_ext
            (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])))))
          (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_h) := by
  classical
  let H := Σ k : κ, Fin (G k).stage.toThickened.genus
  let α_ext : ℝ := gropeShiftBound (a + 1)
  have hα0 : 0 < α_ext := by dsimp only [α_ext, gropeShiftBound]; positivity
  have hα16 : α_ext ≤ 1 / 16 := (gropeShiftBound_le_200 (a + 1)).trans (by norm_num)
  let ρ_ext : ℝ := Real.sin α_ext / 8
  have hρ0 : 0 < ρ_ext := div_pos (Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_gt_three])) (by norm_num)
  let AllCaps : Set M := ⋃ k : κ, ((G k).capsACarrier ∪ (G k).capsBCarrier)
  have hCaps_in_W : ∀ k, (G k).capsACarrier ∪ (G k).capsBCarrier ⊆ W k ∪ Set.range (b k).map := fun k y hy => by
    have hBody_in : (G k).bodyCarrier ⊆ W k ∪ Set.range (b k).map := fun z hz => by
      by_cases hb : z ∈ Set.range (b k).map
      · exact Or.inr hb
      · exact Or.inl (hBody_sub k ⟨hz, hb⟩)
    rcases hy with hyA | hyB
    · rcases mem_iUnion.mp hyA with ⟨j, hj⟩
      rcases step1_grope_caps_sub_open_union_children ((G k).childA j) hj with (ho | hcA) | hcB
      · exact Or.inl (hCaps_sub k (Or.inl (mem_iUnion.mpr ⟨j, ho⟩)))
      · rcases mem_iUnion.mp hcA with ⟨l, hl⟩
        exact hBody_in (subset_union_left (subset_union_right (mem_iUnion.mpr ⟨j,
          subset_union_left (subset_union_right (mem_iUnion.mpr ⟨l, hl⟩))⟩)))
      · rcases mem_iUnion.mp hcB with ⟨l, hl⟩
        exact hBody_in (subset_union_left (subset_union_right (mem_iUnion.mpr ⟨j,
          subset_union_right (mem_iUnion.mpr ⟨l, hl⟩)⟩)))
    · rcases mem_iUnion.mp hyB with ⟨j, hj⟩
      rcases step1_grope_caps_sub_open_union_children ((G k).childB j) hj with (ho | hcA) | hcB
      · exact Or.inl (hCaps_sub k (Or.inr (mem_iUnion.mpr ⟨j, ho⟩)))
      · rcases mem_iUnion.mp hcA with ⟨l, hl⟩
        exact hBody_in (subset_union_right (mem_iUnion.mpr ⟨j,
          subset_union_left (subset_union_right (mem_iUnion.mpr ⟨l, hl⟩))⟩))
      · rcases mem_iUnion.mp hcB with ⟨l, hl⟩
        exact hBody_in (subset_union_right (mem_iUnion.mpr ⟨j,
          subset_union_right (mem_iUnion.mpr ⟨l, hl⟩)⟩))
  have hAllCaps_cl : IsClosed AllCaps :=
    (hW_lf.subset hCaps_in_W).isClosed_iUnion fun k => (step1_isCompact_asymCaps (G k)).isClosed
  have hBody_lf : LocallyFinite (fun k => (G k).bodyCarrier) := hW_lf.subset fun k y hy => by
    by_cases hb : y ∈ Set.range (b k).map
    · exact Or.inr hb
    · exact Or.inl (hBody_sub k ⟨hy, hb⟩)
  let Tor (h : H) : Set M := (G h.1).stage.torusMap h.2 '' modelPuncturedTorus4D
  have hTor_sub_stage (h : H) : Tor h ⊆ (G h.1).stage.toThickened.thickening := by
    rw [(G h.1).stage.thickening_eq]
    exact (subset_iUnion (fun j => (G h.1).stage.torusMap j '' modelPuncturedTorus4D) h.2).trans subset_union_right
  have hTor_sub_W (h : H) : Tor h ⊆ W h.1 := fun y hy =>
    hBody_sub h.1 ⟨subset_union_left (subset_union_left (hTor_sub_stage h hy)),
      Set.disjoint_left.mp (torusMap_disjoint_bdy (G h.1).stage h.2) hy⟩
  have hTor_cpt (h : H) : IsCompact (Tor h) :=
    step1_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((G h.1).stage.contMDiffOn_torusMap h.2).continuousOn.mono ((G h.1).stage.torus_subset_dom h.2))
  have hTor_pw : Pairwise fun h₁ h₂ : H => Disjoint (Tor h₁) (Tor h₂) := by
    intro h₁ h₂ hne
    by_cases hk : h₁.1 = h₂.1
    · rcases h₁ with ⟨k₁, j₁⟩; rcases h₂ with ⟨k₂, j₂⟩; dsimp only at hk; subst hk
      exact (G k₁).stage.torus_pw_disjoint (fun hj => hne (by subst hj; rfl))
    · exact (hBody_pw hk).mono
        ((hTor_sub_stage h₁).trans (subset_union_left.trans subset_union_left))
        ((hTor_sub_stage h₂).trans (subset_union_left.trans subset_union_left))
  let OthAll (h : H) : Set M :=
    (⋃ k' : κ, if k' = h.1 then ∅ else (G k').bodyCarrier) ∪
    (⋃ j' : Fin (G h.1).stage.toThickened.genus, if j' = h.2 then ∅ else
      SmoothModelGrope4D.bodyCarrier ((G h.1).childA j') ∪ SmoothModelGrope4D.bodyCarrier ((G h.1).childB j'))
  have hOth_cl (h : H) : IsClosed (OthAll h) := by
    refine IsClosed.union ?_ ?_
    · refine (hBody_lf.subset fun k' => by split_ifs <;> simp).isClosed_iUnion fun k' => ?_
      split_ifs
      · exact isClosed_empty
      · exact (step1_isCompact_asymBody (G k')).isClosed
    · refine isClosed_iUnion_of_finite fun j' => ?_
      split_ifs
      · exact isClosed_empty
      · exact (SmoothModelGrope4D.isCompact_bodyCarrier _).isClosed.union
          (SmoothModelGrope4D.isCompact_bodyCarrier _).isClosed
  have hTor_disj_Oth (h : H) : Disjoint (Tor h) (OthAll h) := by
    refine Disjoint.union_right (disjoint_iUnion_right.mpr fun k' => ?_)
      (disjoint_iUnion_right.mpr fun j' => ?_)
    · split_ifs with hk
      · exact disjoint_empty _
      · exact (hBody_pw (Ne.symm hk)).mono_left
          ((hTor_sub_stage h).trans (subset_union_left.trans subset_union_left))
    · split_ifs with hj
      · exact disjoint_empty _
      · refine Disjoint.union_right ?_ ?_
        · rw [Set.disjoint_left]; intro y hyT hyA
          have hm : y ∈ SmoothModelGrope4D.bodyCarrier ((G h.1).childA j') ∩
              (G h.1).stage.toThickened.thickening := ⟨hyA, hTor_sub_stage h hyT⟩
          rw [(G h.1).childA_inter_stage j'] at hm
          exact Set.disjoint_left.mp ((G h.1).stage.torus_pw_disjoint (Ne.symm hj)) hyT
            ((G h.1).stage.basisA_subset_bdry j' hm).1
        · rw [Set.disjoint_left]; intro y hyT hyB
          have hm : y ∈ SmoothModelGrope4D.bodyCarrier ((G h.1).childB j') ∩
              (G h.1).stage.toThickened.thickening := ⟨hyB, hTor_sub_stage h hyT⟩
          rw [(G h.1).childB_inter_stage j'] at hm
          exact Set.disjoint_left.mp ((G h.1).stage.torus_pw_disjoint (Ne.symm hj)) hyT
            ((G h.1).stage.basisB_subset_bdry j' hm).1
  let U_ext (h : H) : Set M := W h.1 \ (AllCaps ∪ OthAll h)
  have hUext_open (h : H) : IsOpen (U_ext h) := (hW_open h.1).sdiff (hAllCaps_cl.union (hOth_cl h))
  have hTor_sub_U (h : H) : Tor h ⊆ U_ext h := fun y hy =>
    ⟨hTor_sub_W h hy, fun hbad => hbad.elim
      (fun hC => Set.disjoint_left.mp (disjoint_iUnion_left.mpr fun k₁ =>
        step1_asymGrope_allCaps_disj_stages G hBody_pw hOpenCaps_disj k₁ h.1) hC (hTor_sub_stage h hy))
      (fun hO => Set.disjoint_left.mp (hTor_disj_Oth h) hy hO)⟩
  obtain ⟨V_ext, hVext_open, hVext_tor, hVext_sub, hVext_pw⟩ :=
    step1_locallyFinite_disjoint_open_nbhds Tor U_ext hTor_cpt hUext_open hTor_sub_U hTor_pw
      ((step1_locallyFinite_sigma_of_finite hW_lf fun k => inferInstance).subset fun h =>
        (hTor_sub_W h).trans subset_union_left)
  have hExt_ex : ∀ h : H, ∃ (ε δ_B' : ℝ) (b_ext : FramedDiskBoundary M K)
      (G_kept : SmoothModelGrope4D ((G h.1).stage.toThickened.basisA h.2) (a + 1))
      (T_ext : SmoothModelGrope4D b_ext (a + 1))
      (D_ext : SmoothCap4D b_ext),
      0 < ε ∧ ε ≤ 1 / 8 ∧ 0 < δ_B' ∧ δ_B' ≤ 1 / 32 ∧
      SmoothModelGrope4D.bodyCarrier G_kept ⊆ SmoothModelGrope4D.bodyCarrier ((G h.1).childA h.2) ∧
      SmoothModelGrope4D.capsCarrier G_kept ⊆ SmoothModelGrope4D.capsCarrier ((G h.1).childA h.2) ∧
      SmoothModelGrope4D.openCapsCarrier G_kept ⊆ SmoothModelGrope4D.openCapsCarrier ((G h.1).childA h.2) ∧
      SmoothModelGrope4D.bodyCarrier T_ext ⊆
        SmoothModelGrope4D.bodyCarrier ((G h.1).childA h.2) ∪
          (V_ext h \ ((G h.1).stage.toThickened.thickening ∪ OthAll h)) ∧
      SmoothModelGrope4D.capsCarrier T_ext ⊆ SmoothModelGrope4D.capsCarrier ((G h.1).childA h.2) ∧
      SmoothModelGrope4D.openCapsCarrier T_ext ⊆ SmoothModelGrope4D.openCapsCarrier ((G h.1).childA h.2) ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) (SmoothModelGrope4D.bodyCarrier G_kept) ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) (G h.1).stage.toThickened.thickening ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier T_ext) ((G h.1).childB h.2).stage.toThickened.thickening ∧
      SmoothModelGrope4D.bodyCarrier T_ext ∩ Set.range D_ext.disc.framing = Set.range b_ext.map ∧
      Set.InjOn D_ext.disc.framing Set.univ ∧
      Set.range D_ext.disc.framing ⊆ V_ext h \ ((G h.1).stage.toThickened.thickening ∪ OthAll h) ∧
      Disjoint (Set.range D_ext.disc.framing) (SmoothModelGrope4D.bodyCarrier G_kept) ∧
      (∀ l : Fin ((G h.1).childB h.2).stage.toThickened.genus,
        Disjoint (Set.range D_ext.disc.framing)
          (((G h.1).childB h.2).stage.torusMap l '' modelPuncturedTorus4D)) ∧
      (∀ p : StandardHandle, D_ext.disc.framing p =
        (G h.1).stage.torusMap h.2 (extLinkingAnnulus4D ε α_ext ρ_ext (extAffMerid (handleToEuc4 p)))) ∧
      (∀ (s : ℝ) (_hs : |s| ≤ 1 / 8) (hv : WithLp.toLp 2 ![0, s] ∈ ClosedD2),
        let S_B := ((G h.1).childB h.2).stage
        let u_h := extMeridHitPt ε (Λ_B h.1 h.2) ρ_ext s
        let v_s : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], hv⟩
        1 - δ_B' < ‖u_h‖ ∧ ‖u_h‖ < 1 ∧
        D_ext.disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, v_s) =
          S_B.baseMap (euc2ProdToEuc4 (u_h, 0)) ∧
        (∀ (x : ClosedD2) (y : M), y ∈ S_B.toThickened.coreSurface →
          D_ext.disc.framing (x, v_s) = y →
          x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = S_B.baseMap (euc2ProdToEuc4 (u_h, 0))) ∧
        IsManifoldTransverseAt 4
          (fun x : Euc2 => (G h.1).stage.torusMap h.2 (extLinkingAnnulus4D ε α_ext ρ_ext
            (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])))))
          (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_h) := fun h => by
    have hSB_inter : ((G h.1).childB h.2).stage.toThickened.thickening ∩ (G h.1).stage.toThickened.thickening =
        Set.range ((G h.1).stage.toThickened.basisB h.2).map := by
      rw [← step1_height1_bodyCarrier_eq_thickening ((G h.1).childB h.2)]
      exact (G h.1).childB_inter_stage h.2
    have hGA_disj_SB : Disjoint (SmoothModelGrope4D.bodyCarrier ((G h.1).childA h.2))
        ((G h.1).childB h.2).stage.toThickened.thickening := by
      rw [← step1_height1_bodyCarrier_eq_thickening ((G h.1).childB h.2)]
      exact (G h.1).child_body_pw (show (Sum.inl h.2 : Fin _ ⊕ Fin _) ≠ Sum.inr h.2 from Sum.inl_ne_inr)
    have hGA_ocaps : Disjoint (SmoothModelGrope4D.openCapsCarrier ((G h.1).childA h.2))
        ((G h.1).stage.toThickened.thickening ∪ SmoothModelGrope4D.bodyCarrier ((G h.1).childA h.2)) :=
      ((G h.1).child_openCaps_disj_body (Sum.inl h.2)).mono_right
        (union_subset (subset_union_left.trans subset_union_left)
          ((subset_iUnion (fun j => SmoothModelGrope4D.bodyCarrier ((G h.1).childA j)) h.2).trans
            (subset_union_right.trans subset_union_left)))
    obtain ⟨ε, δ_B', b_ext, G_kept, T_ext, D_ext, hε0, -, hε8, hδB'0, hδB'4, -,
        hGk_b, hGk_c, hGk_o, hT_b, hT_c, hT_o, hT_Gk, hT_S, hT_SB, hT_D, hD_inj, hD_sub, hD_Gk, hD_SB, hD_eq, hD_hits⟩ :=
      step1_exterior_TMinus_with_kept_GA (G h.1).stage h.2 ((G h.1).childA h.2) ((G h.1).childB h.2).stage
        (hA_bds h.1 h.2).1 (hA_bds h.1 h.2).2.1 (hA_bds h.1 h.2).2.2.1 (hA_bds h.1 h.2).2.2.2
        (hB_bds h.1 h.2).1 (hB_bds h.1 h.2).2.1 (hB_bds h.1 h.2).2.2.1 (hB_bds h.1 h.2).2.2.2
        (hGA_col h.1 h.2) (hSB_col h.1 h.2) ((G h.1).childA_inter_stage h.2) hSB_inter
        hGA_disj_SB hGA_ocaps (by norm_num : (0 : ℝ) < 1 / 8) hα0 le_rfl hρ0 le_rfl
        (V_ext h) (hVext_open h) (hVext_tor h)
        ((hW_K h.1).mono_left ((hVext_sub h).trans sdiff_subset))
        (Set.disjoint_left.mpr fun y hyV hyO => (hVext_sub h hyV).2 (Or.inl (mem_iUnion.mpr ⟨h.1,
          Or.inl (mem_iUnion.mpr ⟨h.2, step1_grope_openCaps_sub_caps _ hyO⟩)⟩)))
        (OthAll h) (hOth_cl h) (hTor_disj_Oth h).symm
    refine ⟨ε, δ_B', b_ext, G_kept, T_ext, D_ext, hε0, hε8, hδB'0, by linarith [(hB_bds h.1 h.2).2.1],
      hGk_b, hGk_c, hGk_o, hT_b, hT_c, hT_o, hT_Gk, hT_S, hT_SB, hT_D, hD_inj, hD_sub, hD_Gk,
      fun l => hD_SB.mono_right ((subset_iUnion (fun l' =>
        ((G h.1).childB h.2).stage.torusMap l' '' modelPuncturedTorus4D) l).trans subset_union_right),
      hD_eq, fun s hs hv => by
        have h := hD_hits s hs
        exact h⟩
  choose ε δ_B' b_ext G_kept T_ext D_ext hε0 hε8 hδB'0 hδB'32
    hGk_b hGk_c hGk_o hT_b hT_c hT_o hT_Gk hT_S hT_SB hT_D hD_inj hD_sub hD_Gk hD_tor hD_eq hD_hits using hExt_ex
  have hChildA_sub_W (h : H) : SmoothModelGrope4D.bodyCarrier ((G h.1).childA h.2) ⊆ W h.1 := fun y hy => by
    have hnotb : y ∉ Set.range (b h.1).map := fun hb => by
      have hm : y ∈ SmoothModelGrope4D.bodyCarrier ((G h.1).childA h.2) ∩
          (G h.1).stage.toThickened.thickening := ⟨hy, (G h.1).stage.toThickened.bdry_subset hb⟩
      rw [(G h.1).childA_inter_stage h.2] at hm
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy (G h.1).stage h.2)
        ((G h.1).stage.basisA_subset_bdry h.2 hm).1 hb
    exact hBody_sub h.1 ⟨subset_union_left (subset_union_right (mem_iUnion.mpr ⟨h.2, hy⟩)), hnotb⟩
  have hT_sub_W (h : H) : SmoothModelGrope4D.bodyCarrier (T_ext h) ⊆ W h.1 := fun y hy =>
    (hT_b h hy).elim (fun hyA => hChildA_sub_W h hyA) fun hV => (hVext_sub h hV.1).1
  have hD_sub_W (h : H) : Set.range (D_ext h).disc.framing ⊆ W h.1 := fun y hy =>
    (hVext_sub h (hD_sub h hy).1).1
  have hChildA_pw : Pairwise fun h₁ h₂ : H =>
      Disjoint (SmoothModelGrope4D.bodyCarrier ((G h₁.1).childA h₁.2))
        (SmoothModelGrope4D.bodyCarrier ((G h₂.1).childA h₂.2)) := by
    intro h₁ h₂ hne
    by_cases hk : h₁.1 = h₂.1
    · rcases h₁ with ⟨k₁, j₁⟩; rcases h₂ with ⟨k₂, j₂⟩; dsimp only at hk; subst hk
      exact (G k₁).child_body_pw (show (Sum.inl j₁ : Fin _ ⊕ Fin _) ≠ Sum.inl j₂ from
        fun h => hne (by cases h; rfl))
    · exact (hBody_pw hk).mono
        ((subset_iUnion (fun j => SmoothModelGrope4D.bodyCarrier ((G h₁.1).childA j)) h₁.2).trans
          (subset_union_right.trans subset_union_left))
        ((subset_iUnion (fun j => SmoothModelGrope4D.bodyCarrier ((G h₂.1).childA j)) h₂.2).trans
          (subset_union_right.trans subset_union_left))
  have hChildA_disj_Oth_V (h₁ h₂ : H) (hne : h₁ ≠ h₂) :
      Disjoint (SmoothModelGrope4D.bodyCarrier ((G h₁.1).childA h₁.2)) (V_ext h₂) := by
    rw [Set.disjoint_left]; intro y hyA hyV
    apply (hVext_sub h₂ hyV).2; right
    by_cases hk : h₁.1 = h₂.1
    · right; rcases h₁ with ⟨k₁, j₁⟩; rcases h₂ with ⟨k₂, j₂⟩; dsimp only at hk; subst hk
      refine mem_iUnion.mpr ⟨j₁, ?_⟩
      rw [ite_eq_right_iff.mpr fun h => absurd (by subst h; rfl) hne]; exact Or.inl hyA
    · left; refine mem_iUnion.mpr ⟨h₁.1, ?_⟩; rw [ite_eq_right_iff.mpr fun h => absurd h hk]
      exact subset_union_left (subset_union_right (mem_iUnion.mpr ⟨h₁.2, hyA⟩))
  refine ⟨ε, δ_B', b_ext, G_kept, T_ext, D_ext,
    fun h => ⟨hε0 h, hε8 h, hδB'0 h, hδB'32 h⟩,
    fun h => ⟨hGk_b h, hGk_c h, hGk_o h⟩,
    fun h => ⟨hT_sub_W h, hT_c h, hT_o h, (hW_Z h.1).mono_left (hT_sub_W h)⟩,
    ?_, ?_, ?_, ?_, hT_D, ?_,
    fun h => ⟨hD_inj h, hD_sub_W h, (hW_Z h.1).mono_left (hD_sub_W h)⟩,
    fun h₁ h₂ hne => (hVext_pw hne).mono ((hD_sub h₁).trans sdiff_subset) ((hD_sub h₂).trans sdiff_subset),
    ?_, ?_, ?_, hD_tor, ?_, ?_, hD_eq, hD_hits⟩
  · intro h₁ h₂ hne
    refine (Disjoint.union_left
      (Disjoint.union_right (hChildA_pw hne) (hChildA_disj_Oth_V h₁ h₂ hne))
      (Disjoint.union_right (hChildA_disj_Oth_V h₂ h₁ hne.symm).symm (hVext_pw hne))).mono
      ((hT_b h₁).trans (union_subset_union_right _ sdiff_subset))
      ((hT_b h₂).trans (union_subset_union_right _ sdiff_subset))
  · intro h₁ h₂
    by_cases heq : h₁ = h₂
    · subst heq; exact hT_Gk h₁
    · exact (Disjoint.union_left (hChildA_pw heq) (hChildA_disj_Oth_V h₂ h₁ (Ne.symm heq)).symm).mono
        ((hT_b h₁).trans (union_subset_union_right _ sdiff_subset)) (hGk_b h₂)
  · intro h k
    by_cases hk : k = h.1
    · subst hk; exact hT_S h
    · refine Set.disjoint_left.mpr fun y hyT hyS => ?_
      rcases hT_b h hyT with hyA | hyV
      · exact Set.disjoint_left.mp (hBody_pw (Ne.symm hk))
          (subset_union_left (subset_union_right (mem_iUnion.mpr ⟨h.2, hyA⟩)))
          (subset_union_left (subset_union_left hyS))
      · exact hyV.2 (Or.inr (Or.inl (mem_iUnion.mpr ⟨k, by rw [ite_eq_right_iff.mpr fun h1 => absurd h1 hk]; exact subset_union_left (subset_union_left hyS)⟩)))
  · intro h₁ h₂
    by_cases heq : h₁ = h₂
    · subst heq; exact hT_SB h₁
    · refine Set.disjoint_left.mpr fun y hyT hySB => ?_
      have hyB2 : y ∈ SmoothModelGrope4D.bodyCarrier ((G h₂.1).childB h₂.2) := by
        rw [step1_height1_bodyCarrier_eq_thickening]; exact hySB
      rcases hT_b h₁ hyT with hyA | hyV
      · by_cases hk : h₁.1 = h₂.1
        · rcases h₁ with ⟨k₁, j₁⟩; rcases h₂ with ⟨k₂, j₂⟩; dsimp only at hk; subst hk
          exact Set.disjoint_left.mp ((G k₁).child_body_pw (Sum.inl_ne_inr)) hyA hyB2
        · exact Set.disjoint_left.mp (hBody_pw hk)
            (subset_union_left (subset_union_right (mem_iUnion.mpr ⟨h₁.2, hyA⟩)))
            (subset_union_right (mem_iUnion.mpr ⟨h₂.2, hyB2⟩))
      · apply hyV.2; right
        by_cases hk : h₂.1 = h₁.1
        · right; rcases h₁ with ⟨k₁, j₁⟩; rcases h₂ with ⟨k₂, j₂⟩; dsimp only at hk; subst hk
          refine mem_iUnion.mpr ⟨j₂, ?_⟩
          rw [ite_eq_right_iff.mpr fun h => absurd (by subst h; rfl) heq]; exact Or.inr hyB2
        · left; refine mem_iUnion.mpr ⟨h₂.1, ?_⟩; rw [ite_eq_right_iff.mpr fun h => absurd h hk]
          exact subset_union_right (mem_iUnion.mpr ⟨h₂.2, hyB2⟩)
  · intro h₁ h₂ hne
    exact (Disjoint.union_left (hChildA_disj_Oth_V h₁ h₂ hne) (hVext_pw hne)).mono
      ((hT_b h₁).trans (union_subset_union_right _ sdiff_subset)) ((hD_sub h₂).trans sdiff_subset)
  · intro h₁ h₂
    by_cases heq : h₁ = h₂
    · subst heq; exact hD_Gk h₁
    · exact (hChildA_disj_Oth_V h₂ h₁ (Ne.symm heq)).symm.mono ((hD_sub h₁).trans sdiff_subset) (hGk_b h₂)
  · intro h k
    by_cases hk : k = h.1
    · subst hk; exact Set.disjoint_left.mpr fun y hyD hyS => (hD_sub h hyD).2 (Or.inl hyS)
    · exact Set.disjoint_left.mpr fun y hyD hyS =>
        (hD_sub h hyD).2 (Or.inr (Or.inl (mem_iUnion.mpr ⟨k, by rw [ite_eq_right_iff.mpr fun h1 => absurd h1 hk]; exact subset_union_left (subset_union_left hyS)⟩)))
  · intro h₁ h₂ hne
    refine Set.disjoint_left.mpr fun y hyD hySB => ?_
    have hyB2 : y ∈ SmoothModelGrope4D.bodyCarrier ((G h₂.1).childB h₂.2) := by
      rw [step1_height1_bodyCarrier_eq_thickening]; exact hySB
    apply (hD_sub h₁ hyD).2; right
    by_cases hk : h₂.1 = h₁.1
    · right; rcases h₁ with ⟨k₁, j₁⟩; rcases h₂ with ⟨k₂, j₂⟩; dsimp only at hk; subst hk
      refine mem_iUnion.mpr ⟨j₂, ?_⟩
      rw [ite_eq_right_iff.mpr fun h => absurd (by subst h; rfl) hne]; exact Or.inr hyB2
    · left; refine mem_iUnion.mpr ⟨h₂.1, ?_⟩; rw [ite_eq_right_iff.mpr fun h => absurd h hk]
      exact subset_union_right (mem_iUnion.mpr ⟨h₂.2, hyB2⟩)
  · intro h k
    exact Set.disjoint_left.mpr fun y hyD hyC => (hVext_sub h (hD_sub h hyD).1).2 (Or.inl (mem_iUnion.mpr ⟨k, hyC⟩))
  · intro h k
    refine Set.disjoint_left.mpr fun y hyT hyO => ?_
    rcases hT_b h hyT with hyA | hyV
    · exact Set.disjoint_left.mp (hOpenCaps_disj k h.1) hyO
        (subset_union_left (subset_union_right (mem_iUnion.mpr ⟨h.2, hyA⟩)))
    · apply (hVext_sub h hyV.1).2; left
      refine mem_iUnion.mpr ⟨k, ?_⟩
      rcases hyO with hA | hB
      · rcases mem_iUnion.mp hA with ⟨j, hj⟩
        exact Or.inl (mem_iUnion.mpr ⟨j, step1_grope_openCaps_sub_caps _ hj⟩)
      · rcases mem_iUnion.mp hB with ⟨j, hj⟩
        exact Or.inr (mem_iUnion.mpr ⟨j, step1_grope_openCaps_sub_caps _ hj⟩)

end Poincare4DModern.Core
