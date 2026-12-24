import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_SymPushOff_Multi4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18AsymContract4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 2f): Arbitrary-Height Multi-Grope Contraction & Push-Off
(`OAI_SwarmP1BDirect_Step1_SymPushOff_Grope4D`)

Proves `step1_multiGrope_contract_and_pushOff` by induction on `a : ℕ`:
simultaneously contracts any locally-finite countable family of pairwise body-disjoint height-`(a + 1)`
smooth model capped gropes `G α : SmoothModelGrope4D (b_G α) (a + 1)` into caps `Δ α : SmoothCap4D (b_G α)`
(0-hop support strictly inside `W_G α`!) while pushing any locally-finite countable family of external
caps `D β : SmoothCap4D (b_D β)` completely off `⋃ α, Set.range (Δ α).disc.framing` (FULL framing
disjointness!) with **exact 1-hop support** (independent of `a`!), avoiding any closed obstacle `Z_avoid`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

section MultiGropeContractPushOff

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

lemma step1_isCompact_gropeBody :
    ∀ {K : Set M} {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      IsCompact G.bodyCarrier
  | _, 0, b, _ => step1_isCompact_bdy b
  | _, _ + 1, _, G =>
    ((step1_isCompact_surfaceThickening G.stage).union
      (isCompact_iUnion fun j => step1_isCompact_gropeBody (G.childA j))).union
      (isCompact_iUnion fun j => step1_isCompact_gropeBody (G.childB j))

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Helper: `LocallyFinite` of a 1-hop enlarged family when every room hits only finitely many `β`. -/
private lemma step1_locallyFinite_oneHop
    {A B : Type} {V_D bD_rng : B → Set M} {RoomG W_G : A → Set M}
    (hLF_D : LocallyFinite (fun β => V_D β ∪ bD_rng β))
    (hLF_G : LocallyFinite RoomG)
    (hWG_sub : ∀ α, W_G α ⊆ RoomG α)
    (hFin_hit : ∀ α, {β : B | (V_D β ∩ RoomG α).Nonempty}.Finite) :
    LocallyFinite (fun β : B =>
      (V_D β ∪ bD_rng β) ∪ ⋃ (α : A) (_ : (V_D β ∩ RoomG α).Nonempty), W_G α) := by
  intro x
  obtain ⟨U₁, hU₁_nhds, hU₁_fin⟩ := hLF_D x
  obtain ⟨U₂, hU₂_nhds, hU₂_fin⟩ := hLF_G x
  refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁_nhds hU₂_nhds, ?_⟩
  have hS_fin : ({β : B | ((V_D β ∪ bD_rng β) ∩ U₁).Nonempty} ∪
      ⋃ α ∈ {α : A | (RoomG α ∩ U₂).Nonempty}, {β : B | (V_D β ∩ RoomG α).Nonempty}).Finite :=
    hU₁_fin.union (hU₂_fin.biUnion fun α _ => hFin_hit α)
  refine hS_fin.subset ?_
  rintro β ⟨y, hy1 | hy2, hyU₁, hyU₂⟩
  · exact Or.inl ⟨y, hy1, hyU₁⟩
  · rcases mem_iUnion₂.mp hy2 with ⟨α, hαov, hyW⟩
    exact Or.inr (mem_iUnion₂.mpr ⟨α, ⟨y, hWG_sub α hyW, hyU₂⟩, hαov⟩)

set_option maxHeartbeats 800000 in
/-- **Arbitrary-Height Multi-Grope Simultaneous Contraction & Clean Push-Off (`step1_multiGrope_contract_and_pushOff`)**:
For any height `a + 1`, contracts every `G α : SmoothModelGrope4D (b_G α) (a + 1)` into a smooth cap
`Δ α : SmoothCap4D (b_G α)` inside `W_G α` (0-hop!) while pushing every external cap `D β : SmoothCap4D (b_D β)`
completely off `⋃ α, Set.range (Δ α).disc.framing` with **exact 1-hop support** independent of `a`! -/
theorem step1_multiGrope_contract_and_pushOff
    (orient : SmoothOrientation4D M) {K : Set M} :
    ∀ (a : ℕ) {Z_avoid : Set M}, IsClosed Z_avoid →
      ∀ {A B : Type} [Countable A] [Countable B]
      {b_G : A → FramedDiskBoundary M K} (G : ∀ α : A, SmoothModelGrope4D (b_G α) (a + 1))
      (W_G : A → Set M),
      (∀ α, IsOpen (W_G α)) →
      (∀ α, (G α).bodyCarrier \ Set.range (b_G α).map ⊆ W_G α) →
      (∀ α, (G α).openCapsCarrier ⊆ W_G α) →
      (∀ α, Disjoint (W_G α) K) →
      (∀ α, Disjoint (W_G α) Z_avoid) →
      (Pairwise fun α₁ α₂ => Disjoint (G α₁).bodyCarrier (G α₂).bodyCarrier) →
      (∀ α α', Disjoint (G α).openCapsCarrier (G α').bodyCarrier) →
      ∀ {b_D : B → FramedDiskBoundary M K} (D : ∀ β : B, SmoothCap4D (b_D β))
      (V_D : B → Set M),
      (∀ β, IsOpen (V_D β)) →
      (∀ β, (D β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_D β) →
      (∀ β, Disjoint (V_D β) K) →
      (∀ β, Disjoint (V_D β) Z_avoid) →
      (∀ β α, Disjoint (V_D β) (G α).bodyCarrier) →
      (∀ α β, Disjoint (W_G α) (Set.range (b_D β).map)) →
      (∀ β β', Disjoint (V_D β) (Set.range (b_D β').map)) →
      (Pairwise fun β₁ β₂ => Disjoint (Set.range (b_D β₁).map) (Set.range (b_D β₂).map)) →
      (∀ β α, Disjoint (Set.range (b_D β).map) (G α).bodyCarrier) →
      LocallyFinite (fun α : A => (G α).bodyCarrier ∪ W_G α) →
      LocallyFinite (fun β : B => V_D β ∪ Set.range (b_D β).map) →
      (∀ α : A, {β : B | (V_D β ∩ ((G α).bodyCarrier ∪ W_G α)).Nonempty}.Finite) →
      ∃ (Δ : ∀ α : A, SmoothCap4D (b_G α)) (D' : ∀ β : B, SmoothCap4D (b_D β)),
        (∀ α, (Δ α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ W_G α) ∧
        (∀ α, Set.range (Δ α).disc.framing ⊆ (G α).bodyCarrier ∪ W_G α) ∧
        (∀ α, Disjoint ((Δ α).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z_avoid) ∧
        (∀ β, (D' β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
          V_D β ∪ ⋃ (α : A) (_ : (V_D β ∩ ((G α).bodyCarrier ∪ W_G α)).Nonempty), W_G α) ∧
        (∀ β, Disjoint ((D' β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z_avoid) ∧
        (∀ β β', Disjoint ((D' β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (Set.range (b_D β').map)) ∧
        (∀ β α, Disjoint (Set.range (D' β).disc.framing) (Set.range (Δ α).disc.framing)) := by
  intro a
  induction a with
  | zero =>
    intro Z_avoid hZ_cl A B _ _ b_G G W_G hWG_open hWG_body hWG_caps hWG_K hWG_Z hG_pw hG_caps_body
      b_D D V_D hVD_open hVD_sub hVD_K hVD_Z hVD_G hWG_bdyD hVD_bdyD hDbdy_pw hDbdy_G hLF_G hLF_D _
    let S : ∀ α : A, SmoothModelSurfaceStage4D (b_G α) := fun α => (G α).stage
    have hS_sub_body : ∀ α, (S α).toThickened.thickening ⊆ (G α).bodyCarrier := fun α =>
      subset_union_left.trans subset_union_left
    have hAllBodies_cl : IsClosed (⋃ α : A, (G α).bodyCarrier) :=
      (hLF_G.subset fun α => subset_union_left).isClosed_iUnion fun α => (step1_isCompact_gropeBody (G α)).isClosed
    let C_cap : ∀ (α : A) (j : Fin (S α).toThickened.genus) (s : Bool),
        SmoothCap4D (if s = true then (S α).toThickened.basisB j else (S α).toThickened.basisA j) :=
      fun α j s => match s with | false => (G α).childA j | true => (G α).childB j
    let V_C : ∀ α : A, Fin (S α).toThickened.genus → Bool → Set M :=
      fun α _ _ => W_G α \ ⋃ α' : A, (G α').bodyCarrier
    have hVC_sub_WG : ∀ α j s, V_C α j s ⊆ W_G α := fun _ _ _ => sdiff_subset
    have hRoom_sub : ∀ α, (S α).toThickened.thickening ∪ W_G α ∪
        ⋃ (j : Fin (S α).toThickened.genus) (s : Bool), V_C α j s ⊆ (G α).bodyCarrier ∪ W_G α := by
      intro α y hy
      rcases hy with (hS | hW) | hVC
      · exact Or.inl (hS_sub_body α hS)
      · exact Or.inr hW
      · rcases mem_iUnion₂.mp hVC with ⟨j, s, h⟩; exact Or.inr (hVC_sub_WG α j s h)
    have hCcap_open_sub_caps : ∀ α j s, (C_cap α j s).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (G α).openCapsCarrier := fun α j s => by
      cases s
      · exact (subset_iUnion (fun l => ((G α).childA l).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) j).trans subset_union_left
      · exact (subset_iUnion (fun l => ((G α).childB l).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) j).trans subset_union_right
    obtain ⟨Δ, D', hΔ_open, hΔ_rng, hΔ_Z, -, hD'_open, hD'_Z, hD'_bdy, hD'_Δ⟩ :=
      step1_multiSurface_symContract_and_pushOff orient hZ_cl S C_cap W_G hWG_open
        (fun α j y hy => hWG_body α ⟨hS_sub_body α (by rw [(S α).thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hy⟩)),
          Set.disjoint_left.mp (step1_torus_disjoint_bdy (S α) j) hy⟩)
        hWG_K hWG_Z
        (fun α => (hWG_Z α).mono_left ((sdiff_subset_sdiff_left (hS_sub_body α)).trans (hWG_body α)))
        V_C (fun α _ _ => (hWG_open α).sdiff hAllBodies_cl)
        (fun α j s y hy => ⟨hWG_caps α (hCcap_open_sub_caps α j s hy), fun hU => by
          rcases mem_iUnion.mp hU with ⟨α', hα'⟩
          exact Set.disjoint_left.mp (hG_caps_body α α') (hCcap_open_sub_caps α j s hy) hα'⟩)
        (fun α j s => (hWG_K α).mono_left (hVC_sub_WG α j s))
        (fun α j s => (hWG_Z α).mono_left (hVC_sub_WG α j s))
        (fun α _ _ α' => Set.disjoint_left.mpr fun _ hy hS => hy.2 (mem_iUnion.mpr ⟨α', hS_sub_body α' hS⟩))
        D V_D hVD_open hVD_sub hVD_K hVD_Z
        (fun β α => (hVD_G β α).mono_right (hS_sub_body α))
        (fun α j s β => (hWG_bdyD α β).mono_left (hVC_sub_WG α j s))
        hVD_bdyD
        (fun α₁ α₂ hne => (hG_pw hne).mono (hS_sub_body α₁) (hS_sub_body α₂))
        hDbdy_pw
        (fun β α => (hDbdy_G β α).mono_right (hS_sub_body α))
        (hLF_G.subset hRoom_sub) hLF_D
    refine ⟨Δ, D', ?_, fun α => (hΔ_rng α).trans (hRoom_sub α), hΔ_Z, ?_, hD'_Z, hD'_bdy, hD'_Δ⟩
    · intro α y hy
      rcases hΔ_open α hy with (hS | hW) | hVC
      · exact hWG_body α ⟨hS_sub_body α hS.1, hS.2⟩
      · exact hW
      · rcases mem_iUnion₂.mp hVC with ⟨j, s, h⟩; exact hVC_sub_WG α j s h
    · intro β y hy
      rcases hD'_open β hy with hVD | hU
      · exact Or.inl hVD
      · rcases mem_iUnion₂.mp hU with ⟨α, hov, hW | hVC⟩
        · exact Or.inr (mem_iUnion₂.mpr ⟨α, hov.mono (inter_subset_inter_right _ (hRoom_sub α)), hW⟩)
        · rcases mem_iUnion₂.mp hVC with ⟨j, s, h⟩
          exact Or.inr (mem_iUnion₂.mpr ⟨α, hov.mono (inter_subset_inter_right _ (hRoom_sub α)), hVC_sub_WG α j s h⟩)
  | succ a ih =>
    intro Z_avoid hZ_cl A B _ _ b_G G W_G hWG_open hWG_body hWG_caps hWG_K hWG_Z hG_pw hG_caps_body
      b_D D V_D hVD_open hVD_sub hVD_K hVD_Z hVD_G hWG_bdyD hVD_bdyD hDbdy_pw hDbdy_G hLF_G hLF_D hFin_hit
    -- Recurse on child height-`(a + 1)` gropes `G_ch` while protecting all root stages `AllRoot` in `Z_ch`!
    let A_ch := Σ α : A, Fin (G α).stage.toThickened.genus × Bool
    let b_ch : A_ch → FramedDiskBoundary M K := fun c =>
      if c.2.2 = true then (G c.1).stage.toThickened.basisB c.2.1 else (G c.1).stage.toThickened.basisA c.2.1
    let G_ch : ∀ c : A_ch, SmoothModelGrope4D (b_ch c) (a + 1) := fun ⟨α, j, s⟩ =>
      match s with | false => (G α).childA j | true => (G α).childB j
    have hS_sub_body : ∀ α, (G α).stage.toThickened.thickening ⊆ (G α).bodyCarrier := fun α =>
      subset_union_left.trans subset_union_left
    have hGch_sub_body : ∀ c : A_ch, (G_ch c).bodyCarrier ⊆ (G c.1).bodyCarrier := fun ⟨α, j, s⟩ => by
      cases s
      · exact (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((G α).childA l)) j).trans (subset_union_right.trans subset_union_left)
      · exact (subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier ((G α).childB l)) j).trans subset_union_right
    have hGch_open_sub : ∀ c : A_ch, (G_ch c).openCapsCarrier ⊆ (G c.1).openCapsCarrier := fun ⟨α, j, s⟩ => by
      cases s
      · exact (subset_iUnion (fun l => SmoothModelGrope4D.openCapsCarrier ((G α).childA l)) j).trans subset_union_left
      · exact (subset_iUnion (fun l => SmoothModelGrope4D.openCapsCarrier ((G α).childB l)) j).trans subset_union_right
    let AllRoot : Set M := ⋃ α : A, (G α).stage.toThickened.thickening
    have hAllRoot_cl : IsClosed AllRoot :=
      (hLF_G.subset fun α => (hS_sub_body α).trans subset_union_left).isClosed_iUnion
        fun α => (step1_isCompact_surfaceThickening (G α).stage).isClosed
    let Z_ch : Set M := Z_avoid ∪ AllRoot
    have hZch_cl : IsClosed Z_ch := hZ_cl.union hAllRoot_cl
    let W_ch : A_ch → Set M := fun c => W_G c.1 \ AllRoot
    have hRoom_ch_sub : ∀ c : A_ch, (G_ch c).bodyCarrier ∪ W_ch c ⊆ (G c.1).bodyCarrier ∪ W_G c.1 :=
      fun c => union_subset_union (hGch_sub_body c) sdiff_subset
    have hLF_ch : LocallyFinite (fun c : A_ch => (G_ch c).bodyCarrier ∪ W_ch c) := by
      intro x
      obtain ⟨U, hU_nhds, hU_fin⟩ := hLF_G x
      refine ⟨U, hU_nhds, ?_⟩
      refine (hU_fin.biUnion fun α _ =>
        (Set.finite_univ : (Set.univ : Set (Fin (G α).stage.toThickened.genus × Bool)).Finite).image
          (fun p => (⟨α, p⟩ : A_ch))).subset ?_
      rintro ⟨α, j, s⟩ ⟨y, hy, hyU⟩
      exact mem_iUnion₂.mpr ⟨α, ⟨y, hRoom_ch_sub ⟨α, j, s⟩ hy, hyU⟩, (j, s), trivial, rfl⟩
    have hGch_pw : Pairwise fun c₁ c₂ : A_ch => Disjoint (G_ch c₁).bodyCarrier (G_ch c₂).bodyCarrier := by
      rintro ⟨α₁, j₁, s₁⟩ ⟨α₂, j₂, s₂⟩ hne
      by_cases hα : α₁ = α₂
      · subst hα
        have hjs : (j₁, s₁) ≠ (j₂, s₂) := fun h => hne (by cases h; rfl)
        cases s₁ <;> cases s₂
        · exact (G α₁).child_body_pw (i := Sum.inl j₁) (j := Sum.inl j₂) (fun h => hjs (by cases h; rfl))
        · exact (G α₁).child_body_pw (i := Sum.inl j₁) (j := Sum.inr j₂) Sum.inl_ne_inr
        · exact (G α₁).child_body_pw (i := Sum.inr j₁) (j := Sum.inl j₂) Sum.inr_ne_inl
        · exact (G α₁).child_body_pw (i := Sum.inr j₁) (j := Sum.inr j₂) (fun h => hjs (by cases h; rfl))
      · exact (hG_pw hα).mono (hGch_sub_body ⟨α₁, j₁, s₁⟩) (hGch_sub_body ⟨α₂, j₂, s₂⟩)
    obtain ⟨Δ_ch, D', hΔch_open, -, hΔch_Z, hD'_open, hD'_Z, hD'_bdy, hD'_Δch⟩ :=
      ih hZch_cl G_ch W_ch (fun c => (hWG_open c.1).sdiff hAllRoot_cl)
        (fun ⟨α, j, s⟩ y ⟨hyB, hyNb⟩ => by
          have hy_not_root : y ∉ (G α).stage.toThickened.thickening := fun hR => by
            cases s
            · exact hyNb ((G α).childA_inter_stage j ▸ ⟨hyB, hR⟩)
            · exact hyNb ((G α).childB_inter_stage j ▸ ⟨hyB, hR⟩)
          refine ⟨hWG_body α ⟨hGch_sub_body ⟨α, j, s⟩ hyB, fun hb => hy_not_root ((G α).stage.toThickened.bdry_subset hb)⟩, ?_⟩
          intro hU; rcases mem_iUnion.mp hU with ⟨α', hα'⟩
          by_cases hα : α' = α
          · subst hα; exact hy_not_root hα'
          · exact Set.disjoint_left.mp (hG_pw hα) (hS_sub_body α' hα') (hGch_sub_body ⟨α, j, s⟩ hyB))
        (fun c y hy => ⟨hWG_caps c.1 (hGch_open_sub c hy), fun hU => by
          rcases mem_iUnion.mp hU with ⟨α', hα'⟩
          exact Set.disjoint_left.mp (hG_caps_body c.1 α') (hGch_open_sub c hy) (hS_sub_body α' hα')⟩)
        (fun c => (hWG_K c.1).mono_left sdiff_subset)
        (fun c => (hWG_Z c.1).mono_left sdiff_subset |>.union_right disjoint_sdiff_self_left)
        hGch_pw
        (fun c₁ c₂ => (hG_caps_body c₁.1 c₂.1).mono (hGch_open_sub c₁) (hGch_sub_body c₂))
        D V_D hVD_open hVD_sub hVD_K
        (fun β => (hVD_Z β).union_right (disjoint_iUnion_right.mpr fun α => (hVD_G β α).mono_right (hS_sub_body α)))
        (fun β c => (hVD_G β c.1).mono_right (hGch_sub_body c))
        (fun c β => (hWG_bdyD c.1 β).mono_left sdiff_subset)
        hVD_bdyD hDbdy_pw
        (fun β c => (hDbdy_G β c.1).mono_right (hGch_sub_body c))
        hLF_ch hLF_D
        (fun c => (hFin_hit c.1).subset fun β hov => hov.mono (inter_subset_inter_right _ (hRoom_ch_sub c)))
    -- Lift 1-hop bound on `D' β` from `A_ch` to `A` and deduce `IsClosed (⋃ β, Set.range (D' β).disc.framing)`!
    have hD'_open_A : ∀ β : B, (D' β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        V_D β ∪ ⋃ (α : A) (_ : (V_D β ∩ ((G α).bodyCarrier ∪ W_G α)).Nonempty), W_G α := fun β y hy => by
      rcases hD'_open β hy with hV | hU
      · exact Or.inl hV
      · rcases mem_iUnion₂.mp hU with ⟨c, hov, hW⟩
        exact Or.inr (mem_iUnion₂.mpr ⟨c.1, hov.mono (inter_subset_inter_right _ (hRoom_ch_sub c)), hW.1⟩)
    let AllD' : Set M := ⋃ β : B, Set.range (D' β).disc.framing
    have hAllD'_cl : IsClosed AllD' := by
      have hLF_D' : LocallyFinite (fun β : B => Set.range (D' β).disc.framing) :=
        (step1_locallyFinite_oneHop hLF_D hLF_G (fun _ => subset_union_right) hFin_hit).subset fun β y hy => by
          rcases step1_cap_range_subset_open_union_bdy (D' β) hy with hO | hB
          · rcases hD'_open_A β hO with hV | hW
            · exact Or.inl (Or.inl hV)
            · exact Or.inr hW
          · exact Or.inl (Or.inr hB)
      exact hLF_D'.isClosed_iUnion fun β => (step1_isCompact_capRange (D' β)).isClosed
    have hRoot_disj_D' : ∀ α β, Disjoint ((G α).stage.toThickened.thickening) (Set.range (D' β).disc.framing) := fun α β =>
      Disjoint.mono_right (step1_cap_range_subset_open_union_bdy (D' β)) (Disjoint.union_right
        ((hD'_Z β).symm.mono_left (subset_union_right.trans' (subset_iUnion (fun α' => (G α').stage.toThickened.thickening) α)))
        ((hDbdy_G β α).symm.mono_left (hS_sub_body α)))
    -- Contract every root stage `(G α).stage` asymmetrically along A-caps `Δ_ch ⟨α, j, false⟩` inside `W_G α \ AllD'`!
    have hΔ_ex : ∀ α : A, ∃ Δ_α : SmoothCap4D (b_G α),
        Δ_α.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ W_G α ∧
        Set.range Δ_α.disc.framing ⊆ (G α).bodyCarrier ∪ W_G α ∧
        Disjoint (Set.range Δ_α.disc.framing) AllD' := fun α => by
      let V_amb : Set M := W_G α \ AllD'
      have hVamb_tor : ∀ j, (G α).stage.torusMap j '' modelPuncturedTorus4D ⊆ V_amb := fun j y hy =>
        ⟨hWG_body α ⟨hS_sub_body α (by rw [(G α).stage.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hy⟩)),
            Set.disjoint_left.mp (step1_torus_disjoint_bdy (G α).stage j) hy⟩,
          fun hD => by
            rcases mem_iUnion.mp hD with ⟨β, hβ⟩
            exact Set.disjoint_left.mp (hRoot_disj_D' α β)
              (by rw [(G α).stage.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hy⟩)) hβ⟩
      obtain ⟨Δ_α, -, -, -, hΔ_rng, hΔ_open⟩ :=
        asymmetricContractSurfaceStageA (G α).stage (fun j => Δ_ch ⟨α, j, false⟩)
          (fun j => Set.disjoint_left.mpr fun _ hy hS => (hΔch_open ⟨α, j, false⟩ hy).2 (mem_iUnion.mpr ⟨α, hS⟩))
          V_amb ((hWG_open α).sdiff hAllD'_cl) hVamb_tor ((hWG_K α).mono_left sdiff_subset)
      refine ⟨Δ_α, ?_, ?_, ?_⟩
      · intro y hy
        rcases hΔ_open hy with (hS | hCA) | hV
        · exact hWG_body α ⟨hS_sub_body α hS.1, hS.2⟩
        · rcases mem_iUnion.mp hCA with ⟨j, hj⟩; exact (hΔch_open ⟨α, j, false⟩ hj).1
        · exact hV.1
      · intro y hy
        rcases hΔ_rng hy with (hS | hCA) | hV
        · exact Or.inl (hS_sub_body α hS)
        · rcases mem_iUnion.mp hCA with ⟨j, hj⟩
          rcases step1_cap_range_subset_open_union_bdy (Δ_ch ⟨α, j, false⟩) hj with hO | hB
          · exact Or.inr (hΔch_open ⟨α, j, false⟩ hO).1
          · exact Or.inl (hS_sub_body α ((G α).stage.toThickened.basisA_subset j hB))
        · exact Or.inr hV.1
      · refine Disjoint.mono_left hΔ_rng (Disjoint.union_left (Disjoint.union_left ?_ ?_) disjoint_sdiff_self_left)
        · exact disjoint_iUnion_right.mpr fun β => hRoot_disj_D' α β
        · exact disjoint_iUnion_left.mpr fun j => disjoint_iUnion_right.mpr fun β => (hD'_Δch β ⟨α, j, false⟩).symm
    choose Δ hΔ_open hΔ_rng hΔ_disj using hΔ_ex
    refine ⟨Δ, D', hΔ_open, hΔ_rng, fun α => (hWG_Z α).mono_left (hΔ_open α), hD'_open_A,
      fun β => (hD'_Z β).mono_right subset_union_left, hD'_bdy,
      fun β α => (hΔ_disj α).symm.mono_left (subset_iUnion (fun β' : B => Set.range (D' β').disc.framing) β)⟩

end MultiGropeContractPushOff

end Poincare4DModern.Core
