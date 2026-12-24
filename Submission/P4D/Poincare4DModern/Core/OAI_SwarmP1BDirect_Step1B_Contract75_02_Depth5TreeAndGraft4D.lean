import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1B_Contract75_01_Skeleton4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 1B — Depth-5 Sub-Grope Extraction & Height-5 Grafting
(`OAI_SwarmP1BDirect_Step1B_Contract75_02_Depth5TreeAndGraft4D`)

Unconditionally proves two of the four 2nd-level sublemmas from
`OAI_SwarmP1BDirect_Step1B_Contract75_01_Skeleton4D`:
1. **`p1bStep1B_sub1_depth5Extraction_proved : P1BStep1B_Sub1_Depth5Extraction`** —
   extracts the finite family of depth-5 height-2 sub-gropes of `H7.G7 k` with pairwise disjoint
   bodies, exact seams against `p1bStep1B_truncBody 2 5 (H7.G7 k)`, cap-body disjointness, and
   full containment in `H7.U k \ p1bStep1B_dualAll D`.
2. **`p1bStep1B_sub4_height5GraftAndClearance_proved : P1BStep1B_Sub4_Height5GraftAndClearance`** —
   grafts Stage-5 balanced caps `C5 k` onto the untouched levels 1–5 body of `H7.G7 k` via the
   cast-free `P1BStep1B_GraftedGrope` builder (`p1bStep1B_graftCaps`), assembling
   `P1BDirectHeight5GropeFamily D` with all 17 fields verified.

Complete proof; strictly standard Lean foundational axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology
open Poincare4DModern.DiffTop

/-! ## Section 1 — General Inductive Properties of `SmoothModelGrope4D` Depth-`d` Truncations -/

section GeneralDepthTree

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

lemma p1bStep1B_bdry_subset_bodyCarrier {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      Set.range b.map ⊆ SmoothModelGrope4D.bodyCarrier G
  | 0, _, _ => Subset.rfl
  | _ + 1, _, G => G.stage.toThickened.bdry_subset.trans (subset_union_left.trans subset_union_left)

lemma p1bStep1B_bdry_subset_truncBody {K : Set M} (m : ℕ) :
    ∀ (d : ℕ) {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b (m + d)),
      Set.range b.map ⊆ p1bStep1B_truncBody m d G
  | 0, _, _ => Subset.rfl
  | _ + 1, _, G => G.stage.toThickened.bdry_subset.trans (subset_union_left.trans subset_union_left)

lemma p1bStep1B_truncBody_subset_bodyCarrier {K : Set M} (m : ℕ) :
    ∀ (d : ℕ) {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b (m + d)),
      p1bStep1B_truncBody m d G ⊆ SmoothModelGrope4D.bodyCarrier G
  | 0, _, G => p1bStep1B_bdry_subset_bodyCarrier G
  | d + 1, _, G =>
      union_subset
        (union_subset (subset_union_left.trans subset_union_left)
          ((iUnion_mono fun j => p1bStep1B_truncBody_subset_bodyCarrier m d (G.childA j)).trans
            (subset_union_right.trans subset_union_left)))
        ((iUnion_mono fun j => p1bStep1B_truncBody_subset_bodyCarrier m d (G.childB j)).trans
          subset_union_right)

lemma p1bStep1B_depthSubGrope_body_subset {K : Set M} (m : ℕ) :
    ∀ (d : ℕ) {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b (m + d))
      (i : P1BStep1B_DepthIdx m d G),
      SmoothModelGrope4D.bodyCarrier (p1bStep1B_depthSubGrope m d G i) ⊆
        SmoothModelGrope4D.bodyCarrier G
  | 0, _, _, () => Subset.rfl
  | d + 1, _, G, ⟨j, Sum.inl i⟩ =>
      (p1bStep1B_depthSubGrope_body_subset m d (G.childA j) i).trans
        ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G.childA l)) j).trans
          (subset_union_right.trans subset_union_left))
  | d + 1, _, G, ⟨j, Sum.inr i⟩ =>
      (p1bStep1B_depthSubGrope_body_subset m d (G.childB j) i).trans
        ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G.childB l)) j).trans
          subset_union_right)

lemma p1bStep1B_depthSubGrope_caps_subset {K : Set M} (m : ℕ) :
    ∀ (d : ℕ) {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b (m + d))
      (i : P1BStep1B_DepthIdx m d G),
      SmoothModelGrope4D.capsCarrier (p1bStep1B_depthSubGrope m d G i) ⊆
        SmoothModelGrope4D.capsCarrier G
  | 0, _, _, () => Subset.rfl
  | d + 1, _, G, ⟨j, Sum.inl i⟩ =>
      (p1bStep1B_depthSubGrope_caps_subset m d (G.childA j) i).trans
        ((subset_iUnion (fun l => SmoothModelGrope4D.capsCarrier (G.childA l)) j).trans
          subset_union_left)
  | d + 1, _, G, ⟨j, Sum.inr i⟩ =>
      (p1bStep1B_depthSubGrope_caps_subset m d (G.childB j) i).trans
        ((subset_iUnion (fun l => SmoothModelGrope4D.capsCarrier (G.childB l)) j).trans
          subset_union_right)

lemma p1bStep1B_depthSubGrope_openCaps_subset {K : Set M} (m : ℕ) :
    ∀ (d : ℕ) {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b (m + d))
      (i : P1BStep1B_DepthIdx m d G),
      SmoothModelGrope4D.openCapsCarrier (p1bStep1B_depthSubGrope m d G i) ⊆
        SmoothModelGrope4D.openCapsCarrier G
  | 0, _, _, () => Subset.rfl
  | d + 1, _, G, ⟨j, Sum.inl i⟩ =>
      (p1bStep1B_depthSubGrope_openCaps_subset m d (G.childA j) i).trans
        ((subset_iUnion (fun l => SmoothModelGrope4D.openCapsCarrier (G.childA l)) j).trans
          subset_union_left)
  | d + 1, _, G, ⟨j, Sum.inr i⟩ =>
      (p1bStep1B_depthSubGrope_openCaps_subset m d (G.childB j) i).trans
        ((subset_iUnion (fun l => SmoothModelGrope4D.openCapsCarrier (G.childB l)) j).trans
          subset_union_right)

lemma p1bStep1B_depthSubGrope_carrier_subset {K : Set M} (m d : ℕ)
    {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b (m + d))
    (i : P1BStep1B_DepthIdx m d G) :
    SmoothModelGrope4D.carrier (p1bStep1B_depthSubGrope m d G i) ⊆
      SmoothModelGrope4D.carrier G :=
  union_subset_union
    (p1bStep1B_depthSubGrope_body_subset m d G i)
    (p1bStep1B_depthSubGrope_caps_subset m d G i)

lemma p1bStep1B_openCapsCarrier_disj_bodyCarrier {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      Disjoint (SmoothModelGrope4D.openCapsCarrier G) (SmoothModelGrope4D.bodyCarrier G)
  | 0, _, C => C.open_disj_bdy
  | _ + 1, _, G =>
      Disjoint.union_left
        (disjoint_iUnion_left.mpr fun j => G.child_openCaps_disj_body (Sum.inl j))
        (disjoint_iUnion_left.mpr fun j => G.child_openCaps_disj_body (Sum.inr j))

lemma p1bStep1B_capsCarrier_subset_open_union_body {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      SmoothModelGrope4D.capsCarrier G ⊆
        SmoothModelGrope4D.openCapsCarrier G ∪ SmoothModelGrope4D.bodyCarrier G
  | 0, _, C => step1_cap_range_subset_open_union_bdy C
  | _ + 1, _, G =>
      union_subset
        (iUnion_subset fun j =>
          (p1bStep1B_capsCarrier_subset_open_union_body (G.childA j)).trans
            (union_subset_union
              ((subset_iUnion (fun l => SmoothModelGrope4D.openCapsCarrier (G.childA l)) j).trans subset_union_left)
              ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G.childA l)) j).trans
                (subset_union_right.trans subset_union_left))))
        (iUnion_subset fun j =>
          (p1bStep1B_capsCarrier_subset_open_union_body (G.childB j)).trans
            (union_subset_union
              ((subset_iUnion (fun l => SmoothModelGrope4D.openCapsCarrier (G.childB l)) j).trans subset_union_right)
              ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G.childB l)) j).trans
                subset_union_right)))

lemma p1bStep1B_depthSubGrope_body_pw {K : Set M} (m : ℕ) :
    ∀ (d : ℕ) {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b (m + d)),
      Pairwise fun i₁ i₂ : P1BStep1B_DepthIdx m d G =>
        Disjoint
          (SmoothModelGrope4D.bodyCarrier (p1bStep1B_depthSubGrope m d G i₁))
          (SmoothModelGrope4D.bodyCarrier (p1bStep1B_depthSubGrope m d G i₂))
  | 0, _, _ => fun i₁ i₂ hne => by cases i₁; cases i₂; exact (hne rfl).elim
  | d + 1, _, G => by
      rintro ⟨j₁, s₁⟩ ⟨j₂, s₂⟩ hne
      cases s₁ with
      | inl i₁ =>
        cases s₂ with
        | inl i₂ =>
          by_cases hj : j₁ = j₂
          · subst hj
            exact p1bStep1B_depthSubGrope_body_pw m d (G.childA j₁) fun h => hne (by rw [h])
          · exact (G.child_body_pw (i := Sum.inl j₁) (j := Sum.inl j₂)
                (fun h => hj (Sum.inl.inj h))).mono
              (p1bStep1B_depthSubGrope_body_subset m d (G.childA j₁) i₁)
              (p1bStep1B_depthSubGrope_body_subset m d (G.childA j₂) i₂)
        | inr i₂ =>
          exact (G.child_body_pw (i := Sum.inl j₁) (j := Sum.inr j₂) Sum.inl_ne_inr).mono
            (p1bStep1B_depthSubGrope_body_subset m d (G.childA j₁) i₁)
            (p1bStep1B_depthSubGrope_body_subset m d (G.childB j₂) i₂)
      | inr i₁ =>
        cases s₂ with
        | inl i₂ =>
          exact (G.child_body_pw (i := Sum.inr j₁) (j := Sum.inl j₂) Sum.inr_ne_inl).mono
            (p1bStep1B_depthSubGrope_body_subset m d (G.childB j₁) i₁)
            (p1bStep1B_depthSubGrope_body_subset m d (G.childA j₂) i₂)
        | inr i₂ =>
          by_cases hj : j₁ = j₂
          · subst hj
            exact p1bStep1B_depthSubGrope_body_pw m d (G.childB j₁) fun h => hne (by rw [h])
          · exact (G.child_body_pw (i := Sum.inr j₁) (j := Sum.inr j₂)
                (fun h => hj (Sum.inr.inj h))).mono
              (p1bStep1B_depthSubGrope_body_subset m d (G.childB j₁) i₁)
              (p1bStep1B_depthSubGrope_body_subset m d (G.childB j₂) i₂)

lemma p1bStep1B_depthSubGrope_inter_truncBody {K : Set M} (m : ℕ) :
    ∀ (d : ℕ) {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b (m + d))
      (i : P1BStep1B_DepthIdx m d G),
      SmoothModelGrope4D.bodyCarrier (p1bStep1B_depthSubGrope m d G i) ∩
          p1bStep1B_truncBody m d G =
        Set.range (p1bStep1B_depthBdy m d G i).map
  | 0, _, G, () => inter_eq_right.mpr (p1bStep1B_bdry_subset_bodyCarrier G)
  | d + 1, _, G, ⟨j, Sum.inl i⟩ => by
      have hIH := p1bStep1B_depthSubGrope_inter_truncBody m d (G.childA j) i
      apply Subset.antisymm
      · rintro y ⟨hyH, (hyS | hyA) | hyB⟩
        · have hyA_bdy : y ∈ Set.range (G.stage.toThickened.basisA j).map :=
            G.childA_inter_stage j ▸ ⟨p1bStep1B_depthSubGrope_body_subset m d (G.childA j) i hyH, hyS⟩
          exact hIH ▸ ⟨hyH, p1bStep1B_bdry_subset_truncBody m d (G.childA j) hyA_bdy⟩
        · rcases mem_iUnion.mp hyA with ⟨l, hyl⟩
          by_cases hlj : l = j
          · subst hlj; exact hIH ▸ ⟨hyH, hyl⟩
          · exfalso
            exact Set.disjoint_left.mp
              (G.child_body_pw (i := Sum.inl j) (j := Sum.inl l) (fun h => hlj (Sum.inl.inj h).symm))
              (p1bStep1B_depthSubGrope_body_subset m d (G.childA j) i hyH)
              (p1bStep1B_truncBody_subset_bodyCarrier m d (G.childA l) hyl)
        · rcases mem_iUnion.mp hyB with ⟨l, hyl⟩
          exfalso
          exact Set.disjoint_left.mp
            (G.child_body_pw (i := Sum.inl j) (j := Sum.inr l) Sum.inl_ne_inr)
            (p1bStep1B_depthSubGrope_body_subset m d (G.childA j) i hyH)
            (p1bStep1B_truncBody_subset_bodyCarrier m d (G.childB l) hyl)
      · intro y hy
        have hmem : y ∈ SmoothModelGrope4D.bodyCarrier (p1bStep1B_depthSubGrope m d (G.childA j) i) ∩
            p1bStep1B_truncBody m d (G.childA j) := hIH.symm ▸ hy
        exact ⟨hmem.1, Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hmem.2⟩))⟩
  | d + 1, _, G, ⟨j, Sum.inr i⟩ => by
      have hIH := p1bStep1B_depthSubGrope_inter_truncBody m d (G.childB j) i
      apply Subset.antisymm
      · rintro y ⟨hyH, (hyS | hyA) | hyB⟩
        · have hyB_bdy : y ∈ Set.range (G.stage.toThickened.basisB j).map :=
            G.childB_inter_stage j ▸ ⟨p1bStep1B_depthSubGrope_body_subset m d (G.childB j) i hyH, hyS⟩
          exact hIH ▸ ⟨hyH, p1bStep1B_bdry_subset_truncBody m d (G.childB j) hyB_bdy⟩
        · rcases mem_iUnion.mp hyA with ⟨l, hyl⟩
          exfalso
          exact Set.disjoint_left.mp
            (G.child_body_pw (i := Sum.inr j) (j := Sum.inl l) Sum.inr_ne_inl)
            (p1bStep1B_depthSubGrope_body_subset m d (G.childB j) i hyH)
            (p1bStep1B_truncBody_subset_bodyCarrier m d (G.childA l) hyl)
        · rcases mem_iUnion.mp hyB with ⟨l, hyl⟩
          by_cases hlj : l = j
          · subst hlj; exact hIH ▸ ⟨hyH, hyl⟩
          · exfalso
            exact Set.disjoint_left.mp
              (G.child_body_pw (i := Sum.inr j) (j := Sum.inr l) (fun h => hlj (Sum.inr.inj h).symm))
              (p1bStep1B_depthSubGrope_body_subset m d (G.childB j) i hyH)
              (p1bStep1B_truncBody_subset_bodyCarrier m d (G.childB l) hyl)
      · intro y hy
        have hmem : y ∈ SmoothModelGrope4D.bodyCarrier (p1bStep1B_depthSubGrope m d (G.childB j) i) ∩
            p1bStep1B_truncBody m d (G.childB j) := hIH.symm ▸ hy
        exact ⟨hmem.1, Or.inr (mem_iUnion.mpr ⟨j, hmem.2⟩)⟩

lemma p1bStep1B_child_carrier_disj_bdy {K : Set M} {h : ℕ} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b (h + 1)) (j : Fin G.stage.toThickened.genus) :
    Disjoint (SmoothModelGrope4D.carrier (G.childA j)) (Set.range b.map) ∧
    Disjoint (SmoothModelGrope4D.carrier (G.childB j)) (Set.range b.map) := by
  have hb_th : Set.range b.map ⊆ G.stage.toThickened.thickening := G.stage.toThickened.bdry_subset
  have hb_body : Set.range b.map ⊆ SmoothModelGrope4D.bodyCarrier G :=
    p1bStep1B_bdry_subset_bodyCarrier G
  have hA_body : Disjoint (SmoothModelGrope4D.bodyCarrier (G.childA j)) (Set.range b.map) := by
    rw [Set.disjoint_left]
    intro y hyA hyb
    have hbas : y ∈ Set.range (G.stage.toThickened.basisA j).map :=
      G.childA_inter_stage j ▸ ⟨hyA, hb_th hyb⟩
    exact Set.disjoint_left.mp (step1_torus_disjoint_bdy G.stage j)
      (G.stage.basisA_subset_bdry j hbas).1 hyb
  have hB_body : Disjoint (SmoothModelGrope4D.bodyCarrier (G.childB j)) (Set.range b.map) := by
    rw [Set.disjoint_left]
    intro y hyB hyb
    have hbas : y ∈ Set.range (G.stage.toThickened.basisB j).map :=
      G.childB_inter_stage j ▸ ⟨hyB, hb_th hyb⟩
    exact Set.disjoint_left.mp (step1_torus_disjoint_bdy G.stage j)
      (G.stage.basisB_subset_bdry j hbas).1 hyb
  constructor
  · refine Disjoint.union_left hA_body ?_
    exact Disjoint.mono_left (p1bStep1B_capsCarrier_subset_open_union_body (G.childA j))
      (Disjoint.union_left ((G.child_openCaps_disj_body (Sum.inl j)).mono_right hb_body) hA_body)
  · refine Disjoint.union_left hB_body ?_
    exact Disjoint.mono_left (p1bStep1B_capsCarrier_subset_open_union_body (G.childB j))
      (Disjoint.union_left ((G.child_openCaps_disj_body (Sum.inr j)).mono_right hb_body) hB_body)

end GeneralDepthTree

/-! ## Section 2 — Unconditional Proof of Sublemma 1B.1 (`P1BStep1B_Sub1_Depth5Extraction`) -/

section Sublemma1Proof

/-- **UNCONDITIONAL**: 2nd-level Sublemma 1B.1 (`P1BStep1B_Sub1_Depth5Extraction`). -/
theorem p1bStep1B_sub1_depth5Extraction_proved : P1BStep1B_Sub1_Depth5Extraction := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H7 k
  have := p1bStep1B_finite_depthIdx 2 5 (H7.G7 k)
  let _ : Fintype (P1BStep1B_DepthIdx 2 5 (H7.G7 k)) :=
    Fintype.ofFinite (P1BStep1B_DepthIdx 2 5 (H7.G7 k))
  let e : Fin (Fintype.card (P1BStep1B_DepthIdx 2 5 (H7.G7 k))) ≃
      P1BStep1B_DepthIdx 2 5 (H7.G7 k) :=
    (Fintype.equivFin (P1BStep1B_DepthIdx 2 5 (H7.G7 k))).symm
  refine ⟨{
    N := Fintype.card (P1BStep1B_DepthIdx 2 5 (H7.G7 k))
    e := e
    body5_cpt := p1bStep1B_isCompact_truncBody 2 5 (H7.G7 k)
    body5_sub_body7 := p1bStep1B_truncBody_subset_bodyCarrier 2 5 (H7.G7 k)
    sub_body_pw := fun i₁ i₂ hne =>
      p1bStep1B_depthSubGrope_body_pw 2 5 (H7.G7 k) (e.injective.ne hne)
    sub_inter_body5 := fun i =>
      p1bStep1B_depthSubGrope_inter_truncBody 2 5 (H7.G7 k) (e i)
    sub_openCaps_disj_body := fun i =>
      (p1bStep1B_openCapsCarrier_disj_bodyCarrier (H7.G7 k)).mono
        (p1bStep1B_depthSubGrope_openCaps_subset 2 5 (H7.G7 k) (e i))
        (union_subset (p1bStep1B_truncBody_subset_bodyCarrier 2 5 (H7.G7 k))
          (iUnion_subset fun i' => p1bStep1B_depthSubGrope_body_subset 2 5 (H7.G7 k) (e i')))
    sub_carrier_sub := fun i => by
      have hsub_ch : ∃ j : Fin (H7.G7 k).stage.toThickened.genus,
          SmoothModelGrope4D.carrier (h := 2) (p1bStep1B_depthSubGrope 2 5 (H7.G7 k) (e i)) ⊆
            SmoothModelGrope4D.carrier (h := 6) ((H7.G7 k).childA j) ∪
            SmoothModelGrope4D.carrier (h := 6) ((H7.G7 k).childB j) := by
        rcases e i with ⟨j, i' | i'⟩
        · exact ⟨j, (p1bStep1B_depthSubGrope_carrier_subset 2 4 ((H7.G7 k).childA j) i').trans subset_union_left⟩
        · exact ⟨j, (p1bStep1B_depthSubGrope_carrier_subset 2 4 ((H7.G7 k).childB j) i').trans subset_union_right⟩
      obtain ⟨j, hj_sub⟩ := hsub_ch
      intro y hy
      have hy7 : y ∈ SmoothModelGrope4D.carrier (h := 7) (H7.G7 k) :=
        p1bStep1B_depthSubGrope_carrier_subset 2 5 (H7.G7 k) (e i) hy
      have hy_nb : y ∉ Set.range (OG.b_W k).map := by
        rcases hj_sub hy with hA | hB
        · exact Set.disjoint_left.mp (p1bStep1B_child_carrier_disj_bdy (H7.G7 k) j).1 hA
        · exact Set.disjoint_left.mp (p1bStep1B_child_carrier_disj_bdy (H7.G7 k) j).2 hB
      refine ⟨H7.carrier_sdiff_sub k ⟨hy7, hy_nb⟩, ?_⟩
      intro hD
      rcases mem_iUnion.mp hD with ⟨l, hl⟩
      by_cases hlk : l = k
      · subst hlk
        exact Set.disjoint_left.mp (H7.dual_higher_clear l j) hl (hj_sub hy)
      · exact Set.disjoint_left.mp (H7.dual_foreign_clear l k hlk) hl hy7 }⟩

end Sublemma1Proof

/-! ## Section 3 — Cast-Free Depth-`d` Grafting (`P1BStep1B_GraftedGrope`) & Sublemma 1B.4 -/

section GraftingAndSublemma4

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Cast-free recursive grafting output replacing all depth-`d` height-`m` sub-gropes of `G` with
caps `C i`, carrying an exact leaf-index equivalence `GropeLeafCapIndex grope ≃ DepthIdx m d G`
and framing/coreMap equalities with zero `▸` leakage. -/
structure P1BStep1B_GraftedGrope {K : Set M} (m d : ℕ) {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b (m + d))
    (C : ∀ i : P1BStep1B_DepthIdx m d G, SmoothCap4D (p1bStep1B_depthBdy m d G i)) where
  grope : SmoothModelGrope4D b d
  body_eq : SmoothModelGrope4D.bodyCarrier grope = p1bStep1B_truncBody m d G
  caps_eq : SmoothModelGrope4D.capsCarrier grope =
    ⋃ i : P1BStep1B_DepthIdx m d G, Set.range (C i).disc.framing
  openCaps_eq : SmoothModelGrope4D.openCapsCarrier grope =
    ⋃ i : P1BStep1B_DepthIdx m d G,
      (C i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
  leafEquiv : GropeLeafCapIndex grope ≃ P1BStep1B_DepthIdx m d G
  leaf_framing_eq : ∀ idx : GropeLeafCapIndex grope,
    (gropeLeafCap grope idx).disc.framing = (C (leafEquiv idx)).disc.framing
  leaf_extMap_eq : ∀ idx : GropeLeafCapIndex grope,
    (gropeLeafCap grope idx).disc.extMap = (C (leafEquiv idx)).disc.extMap

private lemma iUnion_sigma_sum_eq {J : Type*} {I₁ I₂ : J → Type*} {α : Type*}
    (F : (Σ j, I₁ j ⊕ I₂ j) → Set α) :
    (⋃ j, ⋃ i, F ⟨j, Sum.inl i⟩) ∪ (⋃ j, ⋃ i, F ⟨j, Sum.inr i⟩) = ⋃ x, F x := by
  ext y; constructor
  · rintro (h | h)
    · rcases mem_iUnion.mp h with ⟨j, hj⟩; rcases mem_iUnion.mp hj with ⟨i, hi⟩
      exact mem_iUnion.mpr ⟨⟨j, Sum.inl i⟩, hi⟩
    · rcases mem_iUnion.mp h with ⟨j, hj⟩; rcases mem_iUnion.mp hj with ⟨i, hi⟩
      exact mem_iUnion.mpr ⟨⟨j, Sum.inr i⟩, hi⟩
  · intro h; rcases mem_iUnion.mp h with ⟨⟨j, i | i⟩, hx⟩
    · exact Or.inl (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨i, hx⟩⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨i, hx⟩⟩)

/-- One-step assembly of `P1BStep1B_GraftedGrope m (d + 1)` from grafted children `recA, recB`. -/
private def p1bStep1B_graftStep {K : Set M} (m d : ℕ) {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b (m + (d + 1)))
    (C : ∀ i : P1BStep1B_DepthIdx m (d + 1) G, SmoothCap4D (p1bStep1B_depthBdy m (d + 1) G i))
    (hOpen : ∀ i : P1BStep1B_DepthIdx m (d + 1) G,
      Disjoint ((C i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (p1bStep1B_truncBody m (d + 1) G))
    (recA : ∀ j : Fin G.stage.toThickened.genus,
      P1BStep1B_GraftedGrope m d (G.childA j) (fun i => C ⟨j, Sum.inl i⟩))
    (recB : ∀ j : Fin G.stage.toThickened.genus,
      P1BStep1B_GraftedGrope m d (G.childB j) (fun i => C ⟨j, Sum.inr i⟩)) :
    P1BStep1B_GraftedGrope m (d + 1) G C :=
  let G' : SmoothModelGrope4D b (d + 1) :=
    { stage := G.stage
      childA := fun j => (recA j).grope
      childB := fun j => (recB j).grope
      childA_inter_stage := fun j => by
        change SmoothModelGrope4D.bodyCarrier (recA j).grope ∩ _ = _
        rw [(recA j).body_eq]
        apply Subset.antisymm
        · exact (inter_subset_inter_left _ (p1bStep1B_truncBody_subset_bodyCarrier m d (G.childA j))).trans
            (G.childA_inter_stage j).subset
        · exact subset_inter (p1bStep1B_bdry_subset_truncBody m d (G.childA j))
            (G.stage.toThickened.basisA_subset j)
      childB_inter_stage := fun j => by
        change SmoothModelGrope4D.bodyCarrier (recB j).grope ∩ _ = _
        rw [(recB j).body_eq]
        apply Subset.antisymm
        · exact (inter_subset_inter_left _ (p1bStep1B_truncBody_subset_bodyCarrier m d (G.childB j))).trans
            (G.childB_inter_stage j).subset
        · exact subset_inter (p1bStep1B_bdry_subset_truncBody m d (G.childB j))
            (G.stage.toThickened.basisB_subset j)
      child_body_pw := fun x y hxy => by
        have h0 := G.child_body_pw hxy
        cases x <;> cases y <;> simp only [Sum.elim_inl, Sum.elim_inr] at h0 ⊢
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (recA _).grope) (SmoothModelGrope4D.bodyCarrier (recA _).grope)
          rw [(recA _).body_eq, (recA _).body_eq]
          exact h0.mono (p1bStep1B_truncBody_subset_bodyCarrier m d _) (p1bStep1B_truncBody_subset_bodyCarrier m d _)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (recA _).grope) (SmoothModelGrope4D.bodyCarrier (recB _).grope)
          rw [(recA _).body_eq, (recB _).body_eq]
          exact h0.mono (p1bStep1B_truncBody_subset_bodyCarrier m d _) (p1bStep1B_truncBody_subset_bodyCarrier m d _)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (recB _).grope) (SmoothModelGrope4D.bodyCarrier (recA _).grope)
          rw [(recB _).body_eq, (recA _).body_eq]
          exact h0.mono (p1bStep1B_truncBody_subset_bodyCarrier m d _) (p1bStep1B_truncBody_subset_bodyCarrier m d _)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (recB _).grope) (SmoothModelGrope4D.bodyCarrier (recB _).grope)
          rw [(recB _).body_eq, (recB _).body_eq]
          exact h0.mono (p1bStep1B_truncBody_subset_bodyCarrier m d _) (p1bStep1B_truncBody_subset_bodyCarrier m d _)
      child_openCaps_disj_body := fun x => by
        have hBodyEq : G.stage.toThickened.thickening ∪
            (⋃ j, SmoothModelGrope4D.bodyCarrier (recA j).grope) ∪
            (⋃ j, SmoothModelGrope4D.bodyCarrier (recB j).grope) =
            p1bStep1B_truncBody m (d + 1) G := by
          change G.stage.toThickened.thickening ∪ _ ∪ _ = G.stage.toThickened.thickening ∪ _ ∪ _
          simp only [fun j => (recA j).body_eq, fun j => (recB j).body_eq]
        rw [hBodyEq]
        cases x with
        | inl j =>
          change Disjoint (SmoothModelGrope4D.openCapsCarrier (recA j).grope) _
          rw [(recA j).openCaps_eq]
          exact disjoint_iUnion_left.mpr fun i => hOpen ⟨j, Sum.inl i⟩
        | inr j =>
          change Disjoint (SmoothModelGrope4D.openCapsCarrier (recB j).grope) _
          rw [(recB j).openCaps_eq]
          exact disjoint_iUnion_left.mpr fun i => hOpen ⟨j, Sum.inr i⟩ }
  { grope := G'
    body_eq := by
      change G.stage.toThickened.thickening ∪
        (⋃ j, SmoothModelGrope4D.bodyCarrier (recA j).grope) ∪
        (⋃ j, SmoothModelGrope4D.bodyCarrier (recB j).grope) =
        G.stage.toThickened.thickening ∪
        (⋃ j, p1bStep1B_truncBody m d (G.childA j)) ∪
        (⋃ j, p1bStep1B_truncBody m d (G.childB j))
      simp only [fun j => (recA j).body_eq, fun j => (recB j).body_eq]
    caps_eq := by
      change (⋃ j, SmoothModelGrope4D.capsCarrier (recA j).grope) ∪
        (⋃ j, SmoothModelGrope4D.capsCarrier (recB j).grope) = _
      simp only [fun j => (recA j).caps_eq, fun j => (recB j).caps_eq]
      exact iUnion_sigma_sum_eq (fun i => Set.range (C i).disc.framing)
    openCaps_eq := by
      change (⋃ j, SmoothModelGrope4D.openCapsCarrier (recA j).grope) ∪
        (⋃ j, SmoothModelGrope4D.openCapsCarrier (recB j).grope) = _
      simp only [fun j => (recA j).openCaps_eq, fun j => (recB j).openCaps_eq]
      exact iUnion_sigma_sum_eq (fun i => (C i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
    leafEquiv :=
      Equiv.sigmaCongrRight fun j => Equiv.sumCongr (recA j).leafEquiv (recB j).leafEquiv
    leaf_framing_eq := fun ⟨j, s⟩ => by
      cases s with
      | inl idx => exact (recA j).leaf_framing_eq idx
      | inr idx => exact (recB j).leaf_framing_eq idx
    leaf_extMap_eq := fun ⟨j, s⟩ => by
      cases s with
      | inl idx => exact (recA j).leaf_extMap_eq idx
      | inr idx => exact (recB j).leaf_extMap_eq idx }

/-- Existence of a depth-`d` grafted grope `P1BStep1B_GraftedGrope m d G C` (parallel to
`SmoothModelGrope4D.replaceLeaves` from `OAI_SwarmP1BDirect_Step1_Depth1Prep4D`). -/
theorem p1bStep1B_exists_graftCaps {K : Set M} (m : ℕ) :
    ∀ (d : ℕ) {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b (m + d))
      (C : ∀ i : P1BStep1B_DepthIdx m d G, SmoothCap4D (p1bStep1B_depthBdy m d G i)),
      (∀ i : P1BStep1B_DepthIdx m d G,
        Disjoint ((C i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (p1bStep1B_truncBody m d G)) →
      Nonempty (P1BStep1B_GraftedGrope m d G C) := by
  intro d
  induction d with
  | zero =>
    intro b G C _
    exact ⟨{
      grope := C ()
      body_eq := rfl
      caps_eq := by
        ext y; constructor
        · intro hy; exact mem_iUnion.mpr ⟨(), hy⟩
        · intro hy; rcases mem_iUnion.mp hy with ⟨⟨⟩, hy⟩; exact hy
      openCaps_eq := by
        ext y; constructor
        · intro hy; exact mem_iUnion.mpr ⟨(), hy⟩
        · intro hy; rcases mem_iUnion.mp hy with ⟨⟨⟩, hy⟩; exact hy
      leafEquiv := Equiv.refl Unit
      leaf_framing_eq := fun _ => rfl
      leaf_extMap_eq := fun _ => rfl }⟩
  | succ d ih =>
    intro b G C hOpen
    have hA : ∀ j : Fin G.stage.toThickened.genus,
        Nonempty (P1BStep1B_GraftedGrope m d (G.childA j) (fun i => C ⟨j, Sum.inl i⟩)) := fun j =>
      ih (G.childA j) (fun i => C ⟨j, Sum.inl i⟩) fun i =>
        (hOpen ⟨j, Sum.inl i⟩).mono_right
          ((subset_iUnion (fun l => p1bStep1B_truncBody m d (G.childA l)) j).trans
            (subset_union_right.trans subset_union_left))
    have hB : ∀ j : Fin G.stage.toThickened.genus,
        Nonempty (P1BStep1B_GraftedGrope m d (G.childB j) (fun i => C ⟨j, Sum.inr i⟩)) := fun j =>
      ih (G.childB j) (fun i => C ⟨j, Sum.inr i⟩) fun i =>
        (hOpen ⟨j, Sum.inr i⟩).mono_right
          ((subset_iUnion (fun l => p1bStep1B_truncBody m d (G.childB l)) j).trans
            subset_union_right)
    exact ⟨p1bStep1B_graftStep m d G C hOpen
      (fun j => Classical.choice (hA j)) (fun j => Classical.choice (hB j))⟩

/-- **UNCONDITIONAL**: 2nd-level Sublemma 1B.4 (`P1BStep1B_Sub4_Height5GraftAndClearance`). -/
theorem p1bStep1B_sub4_height5GraftAndClearance_proved :
    P1BStep1B_Sub4_Height5GraftAndClearance := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H7 C5
  let recA : ∀ (k : OG.κ) (j : Fin (H7.G7 k).stage.toThickened.genus),
      P1BStep1B_GraftedGrope 2 4 ((H7.G7 k).childA j) (fun i => (C5 k).C5 ⟨j, Sum.inl i⟩) := fun k j =>
    Classical.choice (p1bStep1B_exists_graftCaps 2 4 ((H7.G7 k).childA j)
      (fun i => (C5 k).C5 ⟨j, Sum.inl i⟩) fun i =>
        ((C5 k).C5_open_disj_body5 ⟨j, Sum.inl i⟩).mono_right
          ((subset_iUnion (fun l => p1bStep1B_truncBody 2 4 ((H7.G7 k).childA l)) j).trans
            (subset_union_right.trans subset_union_left)))
  let recB : ∀ (k : OG.κ) (j : Fin (H7.G7 k).stage.toThickened.genus),
      P1BStep1B_GraftedGrope 2 4 ((H7.G7 k).childB j) (fun i => (C5 k).C5 ⟨j, Sum.inr i⟩) := fun k j =>
    Classical.choice (p1bStep1B_exists_graftCaps 2 4 ((H7.G7 k).childB j)
      (fun i => (C5 k).C5 ⟨j, Sum.inr i⟩) fun i =>
        ((C5 k).C5_open_disj_body5 ⟨j, Sum.inr i⟩).mono_right
          ((subset_iUnion (fun l => p1bStep1B_truncBody 2 4 ((H7.G7 k).childB l)) j).trans
            subset_union_right))
  let gr : ∀ k : OG.κ, P1BStep1B_GraftedGrope 2 5 (H7.G7 k) (C5 k).C5 := fun k =>
    p1bStep1B_graftStep 2 4 (H7.G7 k) (C5 k).C5 (C5 k).C5_open_disj_body5 (recA k) (recB k)
  have hLeafCore : ∀ k (idx : GropeLeafCapIndex (gr k).grope) (u : ClosedD2),
      (gropeLeafCap (gr k).grope idx).disc.core u =
        ((C5 k).C5 ((gr k).leafEquiv idx)).disc.core u := fun k idx u =>
    congrArg (fun f : C(StandardHandle, M) => f (u, ⟨0, mem_closedBall_self zero_le_one⟩))
      ((gr k).leaf_framing_eq idx)
  have hLeafCoreMap : ∀ k (idx : GropeLeafCapIndex (gr k).grope),
      discCoreMap4D (gropeLeafCap (gr k).grope idx).disc =
        discCoreMap4D ((C5 k).C5 ((gr k).leafEquiv idx)).disc := fun k idx => by
    funext u; exact congrArg (fun f : Euc4 → M => f (euc2ProdToEuc4 (u, 0))) ((gr k).leaf_extMap_eq idx)
  have hBody5_sub_G7 : ∀ k, SmoothModelGrope4D.bodyCarrier (h := 5) (gr k).grope ⊆
      SmoothModelGrope4D.carrier (h := 7) (H7.G7 k) := fun k => by
    rw [(gr k).body_eq]
    exact (p1bStep1B_truncBody_subset_bodyCarrier 2 5 (H7.G7 k)).trans subset_union_left
  have hCaps5_sub_U : ∀ k, SmoothModelGrope4D.capsCarrier (h := 5) (gr k).grope ⊆
      H7.U k \ p1bStep1B_dualAll D := fun k => by
    rw [(gr k).caps_eq]
    exact iUnion_subset fun i => (C5 k).C5_rng_sub i
  refine ⟨{
    G5 := fun k => (gr k).grope
    stage1_eq := fun k => H7.stage1_eq k
    U := H7.U
    U_open := H7.U_open
    U_pw := H7.U_pw
    U_sub_ext := H7.U_sub_ext
    U_small := H7.U_small
    U_lf := H7.U_lf
    carrier_sdiff_sub := fun k => by
      rintro y ⟨hyB | hyC, hynb⟩
      · exact H7.carrier_sdiff_sub k ⟨hBody5_sub_G7 k hyB, hynb⟩
      · exact (hCaps5_sub_U k hyC).1
    dual_outside_patch_clear := fun k => by
      refine Disjoint.union_right
        ((H7.dual_outside_patch_clear k).mono_right (hBody5_sub_G7 k)) ?_
      rw [Set.disjoint_left]
      intro y hyP hyC
      rcases hyP with ⟨p, _, rfl⟩
      exact (hCaps5_sub_U k hyC).2 (mem_iUnion.mpr ⟨k, p, rfl⟩)
    dual_higher_clear := fun k j => by
      change Disjoint (Set.range (D.Q.dual k).framing)
        ((SmoothModelGrope4D.bodyCarrier (recA k j).grope ∪ SmoothModelGrope4D.capsCarrier (recA k j).grope) ∪
         (SmoothModelGrope4D.bodyCarrier (recB k j).grope ∪ SmoothModelGrope4D.capsCarrier (recB k j).grope))
      rw [(recA k j).body_eq, (recA k j).caps_eq, (recB k j).body_eq, (recB k j).caps_eq]
      refine Disjoint.union_right (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ ?_)
      · exact (H7.dual_higher_clear k j).mono_right
          (((p1bStep1B_truncBody_subset_bodyCarrier 2 4 ((H7.G7 k).childA j)).trans subset_union_left).trans
            subset_union_left)
      · exact disjoint_iUnion_right.mpr fun i =>
          Set.disjoint_left.mpr fun _ hD hC => ((C5 k).C5_rng_sub ⟨j, Sum.inl i⟩ hC).2 (mem_iUnion.mpr ⟨k, hD⟩)
      · exact (H7.dual_higher_clear k j).mono_right
          (((p1bStep1B_truncBody_subset_bodyCarrier 2 4 ((H7.G7 k).childB j)).trans subset_union_left).trans
            subset_union_right)
      · exact disjoint_iUnion_right.mpr fun i =>
          Set.disjoint_left.mpr fun _ hD hC => ((C5 k).C5_rng_sub ⟨j, Sum.inr i⟩ hC).2 (mem_iUnion.mpr ⟨k, hD⟩)
    dual_foreign_clear := fun k l hne => by
      refine Disjoint.union_right
        ((H7.dual_foreign_clear k l hne).mono_right (hBody5_sub_G7 l)) ?_
      exact Set.disjoint_left.mpr fun _ hD hC => (hCaps5_sub_U l hC).2 (mem_iUnion.mpr ⟨k, hD⟩)
    cap_pw := by
      rintro ⟨k₁, idx₁⟩ ⟨k₂, idx₂⟩ hne
      dsimp only
      rw [(gr k₁).leaf_framing_eq idx₁, (gr k₂).leaf_framing_eq idx₂]
      by_cases hk : k₁ = k₂
      · subst hk
        have hi : idx₁ ≠ idx₂ := fun h => hne (by rw [h])
        exact (C5 k₁).C5_pw ((gr k₁).leafEquiv.injective.ne hi)
      · exact (H7.U_pw hk).mono
          (((C5 k₁).C5_rng_sub _).trans sdiff_subset)
          (((C5 k₂).C5_rng_sub _).trans sdiff_subset)
    cap_open_body := fun k idx l => by
      rw [(gr k).leaf_framing_eq idx]
      by_cases hkl : k = l
      · subst hkl
        rw [(gr k).body_eq]
        exact (C5 k).C5_open_disj_body5 _
      · exact (p1bStep1B_U_disj_foreign_G7 H7 hkl).mono
          ((image_subset_range _ _).trans (((C5 k).C5_rng_sub _).trans sdiff_subset))
          (hBody5_sub_G7 l)
    cap_self_transverse := fun k idx u hu v hv huv => by
      rw [hLeafCoreMap k idx]
      exact (C5 k).C5_self_transverse ((gr k).leafEquiv idx) u hu v hv huv
    cap_self_finite := fun k idx => by
      have hset : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
            (gropeLeafCap (gr k).grope idx).disc.core p.1 =
              (gropeLeafCap (gr k).grope idx).disc.core p.2} =
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
            ((C5 k).C5 ((gr k).leafEquiv idx)).disc.core p.1 =
              ((C5 k).C5 ((gr k).leafEquiv idx)).disc.core p.2} := by
        ext p; simp only [mem_ofPred_eq, hLeafCore]
      rw [hset]
      exact (C5 k).C5_self_finite ((gr k).leafEquiv idx)
    cap_no_triple := fun k idx u v w h1 h2 => by
      rw [hLeafCore, hLeafCore] at h1 h2
      exact (C5 k).C5_no_triple ((gr k).leafEquiv idx) u v w h1 h2
    cap_balanced := fun k idx => by
      unfold discSelfInterSignSum
      rw [(gr k).leaf_extMap_eq idx]
      exact (C5 k).C5_balanced ((gr k).leafEquiv idx) }⟩

end GraftingAndSublemma4

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep1B_sub1_depth5Extraction_proved
#print axioms Poincare4DModern.Core.p1bStep1B_sub4_height5GraftAndClearance_proved
