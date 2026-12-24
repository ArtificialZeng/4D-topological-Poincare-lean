import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_ExteriorMaster4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_BaseTube4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_CapPushOff4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_PushDownCore4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 5c): Depth-1 Push-Down Assembly Helpers
(`OAI_SwarmP1BDirect_Step1_Depth1Prep4D`)

Exports three core building blocks used by BKKPR Lemmas 17.4 and 17.5:
1. **Recursive Leaf-Cap Replacement** (`SmoothModelGrope4D.LeafIdx`, `leafBdy`, `leafCap`,
   `replaceLeaves`): replaces all top-stage caps of ANY height-`h` smooth model capped grope
   while preserving `stage` and `bodyCarrier` identically.
2. **Pinched SubDisc Grope Extension** (`step1_extendGropeSubDisc_to_thinNormal`): extends a
   height-`(a + 1)` grope attached to `(S_B.basis{A,B} l).subDisc 0 η_in` across `pinchThinCollar4D`
   onto `(S_B.thinNormal ρ ...).basis{A,B} l` avoiding any closed `A_cl`.
3. **Zero-Flow Parallel Exterior Copies** (`step1_exterior_parallelCopies`): extracts `m` pairwise
   framing-disjoint embedded meridian discs `D_e k` and `m` pairwise body-disjoint height-`(a + 1)`
   gropes `T_e k` from `(T_ext, D_ext)` hitting `S_B.coreSurface` uniquely & transversely at
   distinct points `u_e k ∈ strictRootPuncturedBase S_B.genus \ Z_forb`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-! ## Section 1 — Recursive Leaf-Cap Replacement for `SmoothModelGrope4D` -/

section GropeLeafReplacement

/-- Index type of top-stage leaf caps of a height-`h` smooth model capped grope. -/
def SmoothModelGrope4D.LeafIdx {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K}, SmoothModelGrope4D b h → Type
  | 0, _, _ => PUnit
  | _ + 1, _, G =>
      (Σ j : Fin G.stage.toThickened.genus, SmoothModelGrope4D.LeafIdx (G.childA j)) ⊕
      (Σ j : Fin G.stage.toThickened.genus, SmoothModelGrope4D.LeafIdx (G.childB j))

lemma SmoothModelGrope4D.finite_leafIdx {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      Finite (SmoothModelGrope4D.LeafIdx G)
  | 0, _, _ => inferInstanceAs (Finite PUnit)
  | _ + 1, _, G =>
      have : ∀ j, Finite (SmoothModelGrope4D.LeafIdx (G.childA j)) :=
        fun j => SmoothModelGrope4D.finite_leafIdx (G.childA j)
      have : ∀ j, Finite (SmoothModelGrope4D.LeafIdx (G.childB j)) :=
        fun j => SmoothModelGrope4D.finite_leafIdx (G.childB j)
      inferInstanceAs (Finite ((Σ j : Fin G.stage.toThickened.genus, SmoothModelGrope4D.LeafIdx (G.childA j)) ⊕
        (Σ j : Fin G.stage.toThickened.genus, SmoothModelGrope4D.LeafIdx (G.childB j))))

lemma SmoothModelGrope4D.countable_leafIdx {K : Set M}
    {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h) :
    Countable (SmoothModelGrope4D.LeafIdx G) :=
  have := SmoothModelGrope4D.finite_leafIdx G
  inferInstance

/-- Framed attaching boundary of leaf `ℓ` of `G`. -/
def SmoothModelGrope4D.leafBdy {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      SmoothModelGrope4D.LeafIdx G → FramedDiskBoundary M K
  | 0, b, _, _ => b
  | _ + 1, _, G, Sum.inl ⟨j, ℓ⟩ => SmoothModelGrope4D.leafBdy (G.childA j) ℓ
  | _ + 1, _, G, Sum.inr ⟨j, ℓ⟩ => SmoothModelGrope4D.leafBdy (G.childB j) ℓ

/-- Top-stage cap at leaf `ℓ` of `G`. -/
def SmoothModelGrope4D.leafCap {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h)
      (ℓ : SmoothModelGrope4D.LeafIdx G), SmoothCap4D (SmoothModelGrope4D.leafBdy G ℓ)
  | 0, _, C, _ => C
  | _ + 1, _, G, Sum.inl ⟨j, ℓ⟩ => SmoothModelGrope4D.leafCap (G.childA j) ℓ
  | _ + 1, _, G, Sum.inr ⟨j, ℓ⟩ => SmoothModelGrope4D.leafCap (G.childB j) ℓ

lemma SmoothModelGrope4D.leafBdy_subset_bodyCarrier {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h)
      (ℓ : SmoothModelGrope4D.LeafIdx G),
      Set.range (SmoothModelGrope4D.leafBdy G ℓ).map ⊆ SmoothModelGrope4D.bodyCarrier G
  | 0, _, _, _ => Subset.rfl
  | _ + 1, _, G, Sum.inl ⟨j, ℓ⟩ =>
      (SmoothModelGrope4D.leafBdy_subset_bodyCarrier (G.childA j) ℓ).trans
        (subset_union_of_subset_left (subset_union_of_subset_right
          (subset_iUnion (fun i => SmoothModelGrope4D.bodyCarrier (G.childA i)) j) _) _)
  | _ + 1, _, G, Sum.inr ⟨j, ℓ⟩ =>
      (SmoothModelGrope4D.leafBdy_subset_bodyCarrier (G.childB j) ℓ).trans
        (subset_union_of_subset_right (subset_iUnion (fun i => SmoothModelGrope4D.bodyCarrier (G.childB i)) j) _)

lemma SmoothModelGrope4D.leafBdy_pairwiseDisjoint {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      Pairwise fun ℓ₁ ℓ₂ : SmoothModelGrope4D.LeafIdx G =>
        Disjoint (Set.range (SmoothModelGrope4D.leafBdy G ℓ₁).map)
          (Set.range (SmoothModelGrope4D.leafBdy G ℓ₂).map)
  | 0, _, _ => fun ℓ₁ ℓ₂ hne => by
      cases ℓ₁; cases ℓ₂; exact absurd rfl hne
  | _ + 1, _, G => fun ℓ₁ ℓ₂ hne => by
      cases ℓ₁ with
      | inl p₁ =>
        cases ℓ₂ with
        | inl p₂ =>
          rcases p₁ with ⟨j₁, l₁⟩; rcases p₂ with ⟨j₂, l₂⟩
          by_cases hj : j₁ = j₂
          · subst hj
            exact SmoothModelGrope4D.leafBdy_pairwiseDisjoint (G.childA j₁) fun h => hne (by rw [h])
          · have hpw := G.child_body_pw (show (Sum.inl j₁ : Fin _ ⊕ Fin _) ≠ Sum.inl j₂ from fun h => hj (Sum.inl.inj h))
            exact hpw.mono (SmoothModelGrope4D.leafBdy_subset_bodyCarrier (G.childA j₁) l₁)
              (SmoothModelGrope4D.leafBdy_subset_bodyCarrier (G.childA j₂) l₂)
        | inr p₂ =>
          rcases p₁ with ⟨j₁, l₁⟩; rcases p₂ with ⟨j₂, l₂⟩
          have hpw := G.child_body_pw (show (Sum.inl j₁ : Fin _ ⊕ Fin _) ≠ Sum.inr j₂ from Sum.inl_ne_inr)
          exact hpw.mono (SmoothModelGrope4D.leafBdy_subset_bodyCarrier (G.childA j₁) l₁)
            (SmoothModelGrope4D.leafBdy_subset_bodyCarrier (G.childB j₂) l₂)
      | inr p₁ =>
        cases ℓ₂ with
        | inl p₂ =>
          rcases p₁ with ⟨j₁, l₁⟩; rcases p₂ with ⟨j₂, l₂⟩
          have hpw := G.child_body_pw (show (Sum.inr j₁ : Fin _ ⊕ Fin _) ≠ Sum.inl j₂ from Sum.inr_ne_inl)
          exact hpw.mono (SmoothModelGrope4D.leafBdy_subset_bodyCarrier (G.childB j₁) l₁)
            (SmoothModelGrope4D.leafBdy_subset_bodyCarrier (G.childA j₂) l₂)
        | inr p₂ =>
          rcases p₁ with ⟨j₁, l₁⟩; rcases p₂ with ⟨j₂, l₂⟩
          by_cases hj : j₁ = j₂
          · subst hj
            exact SmoothModelGrope4D.leafBdy_pairwiseDisjoint (G.childB j₁) fun h => hne (by rw [h])
          · have hpw := G.child_body_pw (show (Sum.inr j₁ : Fin _ ⊕ Fin _) ≠ Sum.inr j₂ from fun h => hj (Sum.inr.inj h))
            exact hpw.mono (SmoothModelGrope4D.leafBdy_subset_bodyCarrier (G.childB j₁) l₁)
              (SmoothModelGrope4D.leafBdy_subset_bodyCarrier (G.childB j₂) l₂)

private lemma iUnion_sum_sigma {J : Type*} {I₁ I₂ : J → Type*} {α : Type*}
    (F : (Σ j, I₁ j) ⊕ (Σ j, I₂ j) → Set α) :
    (⋃ j, ⋃ i, F (Sum.inl ⟨j, i⟩)) ∪ (⋃ j, ⋃ i, F (Sum.inr ⟨j, i⟩)) = ⋃ x, F x := by
  ext y; constructor
  · rintro (h | h)
    · rcases mem_iUnion.mp h with ⟨j, hj⟩; rcases mem_iUnion.mp hj with ⟨i, hi⟩
      exact mem_iUnion.mpr ⟨Sum.inl ⟨j, i⟩, hi⟩
    · rcases mem_iUnion.mp h with ⟨j, hj⟩; rcases mem_iUnion.mp hj with ⟨i, hi⟩
      exact mem_iUnion.mpr ⟨Sum.inr ⟨j, i⟩, hi⟩
  · intro h; rcases mem_iUnion.mp h with ⟨x, hx⟩
    cases x with
    | inl p => exact Or.inl (mem_iUnion.mpr ⟨p.1, mem_iUnion.mpr ⟨p.2, hx⟩⟩)
    | inr p => exact Or.inr (mem_iUnion.mpr ⟨p.1, mem_iUnion.mpr ⟨p.2, hx⟩⟩)

lemma SmoothModelGrope4D.capsCarrier_eq_iUnion_leafCap {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      SmoothModelGrope4D.capsCarrier G =
        ⋃ ℓ : SmoothModelGrope4D.LeafIdx G, Set.range (SmoothModelGrope4D.leafCap G ℓ).disc.framing
  | 0, _, _ => by ext y; exact ⟨fun hy => mem_iUnion.mpr ⟨PUnit.unit, hy⟩, fun hy => by rcases mem_iUnion.mp hy with ⟨⟨⟩, hy⟩; exact hy⟩
  | _ + 1, _, G => by
      change (⋃ j, SmoothModelGrope4D.capsCarrier (G.childA j)) ∪ (⋃ j, SmoothModelGrope4D.capsCarrier (G.childB j)) = _
      simp only [fun j => SmoothModelGrope4D.capsCarrier_eq_iUnion_leafCap (G.childA j),
        fun j => SmoothModelGrope4D.capsCarrier_eq_iUnion_leafCap (G.childB j)]
      exact iUnion_sum_sigma (fun ℓ => Set.range (SmoothModelGrope4D.leafCap G ℓ).disc.framing)

lemma SmoothModelGrope4D.openCapsCarrier_eq_iUnion_leafCap {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h),
      SmoothModelGrope4D.openCapsCarrier G =
        ⋃ ℓ : SmoothModelGrope4D.LeafIdx G,
          (SmoothModelGrope4D.leafCap G ℓ).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
  | 0, _, _ => by ext y; exact ⟨fun hy => mem_iUnion.mpr ⟨PUnit.unit, hy⟩, fun hy => by rcases mem_iUnion.mp hy with ⟨⟨⟩, hy⟩; exact hy⟩
  | _ + 1, _, G => by
      change (⋃ j, SmoothModelGrope4D.openCapsCarrier (G.childA j)) ∪ (⋃ j, SmoothModelGrope4D.openCapsCarrier (G.childB j)) = _
      simp only [fun j => SmoothModelGrope4D.openCapsCarrier_eq_iUnion_leafCap (G.childA j),
        fun j => SmoothModelGrope4D.openCapsCarrier_eq_iUnion_leafCap (G.childB j)]
      exact iUnion_sum_sigma (fun ℓ => (SmoothModelGrope4D.leafCap G ℓ).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})

/-- Replaces every leaf cap `G.leafCap ℓ` with a new `C' ℓ : SmoothCap4D (G.leafBdy ℓ)` whose open
interior is disjoint from `G.bodyCarrier`, preserving `bodyCarrier` (and `stage` for `h ≥ 1`)
identically! -/
def SmoothModelGrope4D.replaceLeaves {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h)
      (C' : ∀ ℓ : SmoothModelGrope4D.LeafIdx G, SmoothCap4D (SmoothModelGrope4D.leafBdy G ℓ))
      (_hOpenDisj : ∀ ℓ : SmoothModelGrope4D.LeafIdx G,
        Disjoint ((C' ℓ).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          (SmoothModelGrope4D.bodyCarrier G)),
      { G' : SmoothModelGrope4D b h //
        SmoothModelGrope4D.bodyCarrier G' = SmoothModelGrope4D.bodyCarrier G ∧
        SmoothModelGrope4D.capsCarrier G' =
          ⋃ ℓ : SmoothModelGrope4D.LeafIdx G, Set.range (C' ℓ).disc.framing ∧
        SmoothModelGrope4D.openCapsCarrier G' =
          ⋃ ℓ : SmoothModelGrope4D.LeafIdx G,
            (C' ℓ).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} }
  | 0, _, _, C', _ =>
      ⟨C' PUnit.unit, rfl,
        by
          ext y; constructor
          · intro hy; exact mem_iUnion.mpr ⟨PUnit.unit, hy⟩
          · intro hy; rcases mem_iUnion.mp hy with ⟨⟨⟩, hy⟩; exact hy,
        by
          ext y; constructor
          · intro hy; exact mem_iUnion.mpr ⟨PUnit.unit, hy⟩
          · intro hy; rcases mem_iUnion.mp hy with ⟨⟨⟩, hy⟩; exact hy⟩
  | h + 1, b, G, C', hOpenDisj =>
      let recA := fun j : Fin G.stage.toThickened.genus =>
        SmoothModelGrope4D.replaceLeaves (G.childA j) (fun ℓ => C' (Sum.inl ⟨j, ℓ⟩))
          (fun ℓ => (hOpenDisj (Sum.inl ⟨j, ℓ⟩)).mono_right
            (subset_union_of_subset_left (subset_union_of_subset_right
              (subset_iUnion (fun i => SmoothModelGrope4D.bodyCarrier (G.childA i)) j) _) _))
      let recB := fun j : Fin G.stage.toThickened.genus =>
        SmoothModelGrope4D.replaceLeaves (G.childB j) (fun ℓ => C' (Sum.inr ⟨j, ℓ⟩))
          (fun ℓ => (hOpenDisj (Sum.inr ⟨j, ℓ⟩)).mono_right
            (subset_union_of_subset_right (subset_iUnion (fun i => SmoothModelGrope4D.bodyCarrier (G.childB i)) j) _))
      let G' : SmoothModelGrope4D b (h + 1) :=
        { stage := G.stage
          childA := fun j => (recA j).1
          childB := fun j => (recB j).1
          childA_inter_stage := fun j => by
            change SmoothModelGrope4D.bodyCarrier (recA j).1 ∩ _ = _
            rw [(recA j).2.1]; exact G.childA_inter_stage j
          childB_inter_stage := fun j => by
            change SmoothModelGrope4D.bodyCarrier (recB j).1 ∩ _ = _
            rw [(recB j).2.1]; exact G.childB_inter_stage j
          child_body_pw := fun x y hxy => by
            have h0 := G.child_body_pw hxy
            cases x <;> cases y <;> simp only [Sum.elim_inl, Sum.elim_inr] at h0 ⊢
            · change Disjoint (SmoothModelGrope4D.bodyCarrier (recA _).1) (SmoothModelGrope4D.bodyCarrier (recA _).1)
              rw [(recA _).2.1, (recA _).2.1]; exact h0
            · change Disjoint (SmoothModelGrope4D.bodyCarrier (recA _).1) (SmoothModelGrope4D.bodyCarrier (recB _).1)
              rw [(recA _).2.1, (recB _).2.1]; exact h0
            · change Disjoint (SmoothModelGrope4D.bodyCarrier (recB _).1) (SmoothModelGrope4D.bodyCarrier (recA _).1)
              rw [(recB _).2.1, (recA _).2.1]; exact h0
            · change Disjoint (SmoothModelGrope4D.bodyCarrier (recB _).1) (SmoothModelGrope4D.bodyCarrier (recB _).1)
              rw [(recB _).2.1, (recB _).2.1]; exact h0
          child_openCaps_disj_body := fun x => by
            have hBodyEq : G.stage.toThickened.thickening ∪
                (⋃ j, SmoothModelGrope4D.bodyCarrier (recA j).1) ∪
                (⋃ j, SmoothModelGrope4D.bodyCarrier (recB j).1) = SmoothModelGrope4D.bodyCarrier G := by
              change G.stage.toThickened.thickening ∪ _ ∪ _ = G.stage.toThickened.thickening ∪ _ ∪ _
              simp only [fun j => (recA j).2.1, fun j => (recB j).2.1]
            rw [hBodyEq]
            cases x with
            | inl j =>
              change Disjoint (SmoothModelGrope4D.openCapsCarrier (recA j).1) (SmoothModelGrope4D.bodyCarrier G)
              rw [(recA j).2.2.2]
              exact disjoint_iUnion_left.mpr fun ℓ => hOpenDisj (Sum.inl ⟨j, ℓ⟩)
            | inr j =>
              change Disjoint (SmoothModelGrope4D.openCapsCarrier (recB j).1) (SmoothModelGrope4D.bodyCarrier G)
              rw [(recB j).2.2.2]
              exact disjoint_iUnion_left.mpr fun ℓ => hOpenDisj (Sum.inr ⟨j, ℓ⟩) }
      ⟨G',
        by
          change G.stage.toThickened.thickening ∪
            (⋃ j, SmoothModelGrope4D.bodyCarrier (recA j).1) ∪
            (⋃ j, SmoothModelGrope4D.bodyCarrier (recB j).1) =
            G.stage.toThickened.thickening ∪
            (⋃ j, SmoothModelGrope4D.bodyCarrier (G.childA j)) ∪
            (⋃ j, SmoothModelGrope4D.bodyCarrier (G.childB j))
          simp only [fun j => (recA j).2.1, fun j => (recB j).2.1],
        by
          change (⋃ j, SmoothModelGrope4D.capsCarrier (recA j).1) ∪ (⋃ j, SmoothModelGrope4D.capsCarrier (recB j).1) = _
          simp only [fun j => (recA j).2.2.1, fun j => (recB j).2.2.1]
          exact iUnion_sum_sigma (fun ℓ => Set.range (C' ℓ).disc.framing),
        by
          change (⋃ j, SmoothModelGrope4D.openCapsCarrier (recA j).1) ∪ (⋃ j, SmoothModelGrope4D.openCapsCarrier (recB j).1) = _
          simp only [fun j => (recA j).2.2.2, fun j => (recB j).2.2.2]
          exact iUnion_sum_sigma (fun ℓ => (C' ℓ).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})⟩

lemma SmoothModelGrope4D.replaceLeaves_stage {K : Set M} {h : ℕ} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b (h + 1))
    (C' : ∀ ℓ : SmoothModelGrope4D.LeafIdx G, SmoothCap4D (SmoothModelGrope4D.leafBdy G ℓ))
    (hOpenDisj : ∀ ℓ : SmoothModelGrope4D.LeafIdx G,
      Disjoint ((C' ℓ).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (SmoothModelGrope4D.bodyCarrier G)) :
    (SmoothModelGrope4D.replaceLeaves G C' hOpenDisj).1.stage = G.stage := rfl

end GropeLeafReplacement

/-! ## Section 2 — Pinched SubDisc Grope Extension onto `S_B.thinNormal` -/

section ExtendGropeSubDiscThinNormal

private lemma step1_exists_pinch_eta_subDisc
    {K : Set M} {b_B : FramedDiskBoundary M K}
    (S_B : SmoothModelSurfaceStage4D b_B) (l : Fin S_B.toThickened.genus) (side : Bool)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ_lt1 : ρ < 1)
    (A_cl : Set M) (hA_closed : IsClosed A_cl)
    (hA_disj_core : Disjoint
      (S_B.torusMap l '' (thinCollarModel4D ρ side ''
        {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ (euc4ToEuc2Prod z).2 = 0})) A_cl) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 32 ∧
      Disjoint (S_B.torusMap l '' (thinCollarModel4D ρ side ''
        {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ η})) A_cl := by
  let U_dom : Set Euc4 := thinCollarDom ρ ∩ thinCollarModel4D ρ side ⁻¹' S_B.torusOpenDom l
  have hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (S_B.torusMap l ∘ thinCollarModel4D ρ side) U_dom :=
    (S_B.contMDiffOn_torusMap l).comp ((thinCollarModel4D_contDiffOn ρ side).mono inter_subset_left).contMDiffOn fun _ hz => hz.2
  have hUdom_open : IsOpen U_dom :=
    (thinCollarModel4D_contDiffOn ρ side).continuousOn.isOpen_inter_preimage (isOpen_thinCollarDom ρ) (S_B.isOpen_torusOpenDom l)
  let U_ok : Set Euc4 := U_dom ∩ (S_B.torusMap l ∘ thinCollarModel4D ρ side) ⁻¹' A_clᶜ
  have hUok_open : IsOpen U_ok := hF_cd.continuousOn.isOpen_inter_preimage hUdom_open hA_closed.isOpen_compl
  let K_core : Set Euc4 :=
    {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ (euc4ToEuc2Prod z).2 = 0}
  have hKcore_cl : IsClosed K_core :=
    (isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
      ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_eq euc4SndCLM.continuous continuous_const))
  have hKcore_cpt : IsCompact K_core :=
    (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset hKcore_cl fun z hz => by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, euc2_norm_sq_expand, Fin.sum_univ_four]
        have h2 : (euc4ToEuc2Prod z).2 0 = 0 ∧ (euc4ToEuc2Prod z).2 1 = 0 := by rw [hz.2.2]; exact ⟨rfl, rfl⟩
        simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs] at h2 ⊢; rw [h2.1, h2.2]; ring
      nlinarith only [hsq, hz.1, hz.2.1, norm_nonneg z]
  have hKcore_sub : K_core ⊆ U_ok := fun z hz => by
    have hw : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := by rw [hz.2.2, norm_zero]; norm_num
    refine ⟨⟨thinCollarDom_of_band hρ0 hρ_lt1 hz.1 hz.2.1 hw,
      S_B.torus_subset_dom l (thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hz.1 hz.2.1 hw)⟩, ?_⟩
    exact Set.disjoint_left.mp hA_disj_core ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  obtain ⟨r_c, hrc_pos, hrc_sub⟩ := hKcore_cpt.exists_thickening_subset_open hUok_open hKcore_sub
  refine ⟨min (1 / 32) (r_c / 2), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  rw [Set.disjoint_left]; rintro _ ⟨_, ⟨z, ⟨h1, h2, hw⟩, rfl⟩, rfl⟩ hA
  let z0 : Euc4 := euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)
  have hz0_mem : z0 ∈ K_core := ⟨by simpa [z0] using h1, by simpa [z0] using h2, by simp [z0]⟩
  have hdist : dist z z0 < r_c := by
    rw [dist_eq_norm]
    have hsq : ‖z - z0‖ ^ 2 = ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, euc2_norm_sq_expand, Fin.sum_univ_four]
      simp [z0, euc2ProdToEuc4, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]
    have hle : ‖(euc4ToEuc2Prod z).2‖ ≤ r_c / 2 := hw.trans (min_le_right _ _)
    nlinarith only [hsq, hle, hrc_pos, norm_nonneg (z - z0), norm_nonneg (euc4ToEuc2Prod z).2]
  exact (hrc_sub (Metric.mem_thickening_iff.mpr ⟨z0, hz0_mem, hdist⟩)).2 hA

/-- Pinched extension of a height-`(a + 1)` grope `G` attached to `(S_B.basis{A,B} l).subDisc 0 η_in`
onto full-width `(S_B.thinNormal ρ ...).basis{A,B} l` across `pinchThinCollar4D` (for Lemma 17.5). -/
theorem step1_extendGropeSubDisc_to_thinNormal
    {K : Set M} {b_B : FramedDiskBoundary M K} {a : ℕ}
    (S_B : SmoothModelSurfaceStage4D b_B) (l : Fin S_B.toThickened.genus) (side : Bool)
    {δ_col ρ η_in : ℝ} (hδ0 : 0 < δ_col) (hδ8 : δ_col ≤ 1 / 8)
    (hρ0 : 0 < ρ) (hρ_half : ρ ≤ 1 / 2)
    (hηin0 : 0 < η_in) (hηin32 : η_in ≤ 1 / 32)
    (G : SmoothModelGrope4D ((if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l).subDisc
      (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hηin0 hηin32) (a + 1))
    (hG_inter_SB : SmoothModelGrope4D.bodyCarrier G ∩ S_B.toThickened.thickening =
      Set.range ((if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l).subDisc
        (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hηin0 hηin32).map)
    (hG_caps_disj_SB : Disjoint (SmoothModelGrope4D.capsCarrier G) S_B.toThickened.thickening)
    (A_cl : Set M) (hA_closed : IsClosed A_cl)
    (hA_disj_Gbody : Disjoint (SmoothModelGrope4D.bodyCarrier G) A_cl)
    (hA_disj_2ρ : Disjoint (S_B.torusMap l '' {z ∈ modelPuncturedTorus4D | ‖torusThickInvV z‖ ≤ 2 * ρ}) A_cl)
    (hA_disj_colCore : Disjoint
      (S_B.torusMap l '' (thinCollarModel4D ρ side ''
        {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ (euc4ToEuc2Prod z).2 = 0})) A_cl)
    (V_clear : Set M) (hVclear_open : IsOpen V_clear)
    (hVclear_tor : S_B.torusMap l '' modelPuncturedTorus4D ⊆ V_clear)
    (hVclear_K : Disjoint V_clear K) :
    let S_thin := S_B.thinNormal ρ hρ0 (by linarith)
      (step1_collarFixedThinScalar δ_col ρ) (contDiff_step1_collarFixedThinScalar δ_col ρ)
      (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).1)
      (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).2)
      (step1_collarFixedThinScalar_bdy hδ0 (by linarith))
      (step1_collarFixedThinScalar_seam S_B.genus_pos hδ0 hδ8)
    let b_thin := if side then S_thin.toThickened.basisB l else S_thin.toThickened.basisA l
    ∃ G_ext : SmoothModelGrope4D b_thin (a + 1),
      SmoothModelGrope4D.bodyCarrier G_ext ⊆
        SmoothModelGrope4D.bodyCarrier G ∪
          (S_B.torusMap l '' (thinCollarModel4D ρ side ''
            {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})) ∪
          V_clear ∧
      SmoothModelGrope4D.capsCarrier G_ext ⊆ SmoothModelGrope4D.capsCarrier G ∧
      SmoothModelGrope4D.openCapsCarrier G_ext ⊆ SmoothModelGrope4D.openCapsCarrier G ∧
      SmoothModelGrope4D.bodyCarrier G_ext ∩ S_thin.toThickened.thickening = Set.range b_thin.map ∧
      Disjoint (SmoothModelGrope4D.bodyCarrier G_ext) A_cl := by
  classical
  have hρ_lt1 : ρ < 1 := by linarith
  let S_thin := S_B.thinNormal ρ hρ0 (by linarith)
    (step1_collarFixedThinScalar δ_col ρ) (contDiff_step1_collarFixedThinScalar δ_col ρ)
    (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).1)
    (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).2)
    (step1_collarFixedThinScalar_bdy hδ0 (by linarith))
    (step1_collarFixedThinScalar_seam S_B.genus_pos hδ0 hδ8)
  let b_thin := if side then S_thin.toThickened.basisB l else S_thin.toThickened.basisA l
  let b_orig := if side then S_B.toThickened.basisB l else S_B.toThickened.basisA l
  let b_in := b_orig.subDisc (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hηin0 hηin32
  obtain ⟨η_col, hηcol0, hηcol32, hηcol_disj⟩ :=
    step1_exists_pinch_eta_subDisc S_B l side hρ0 hρ_lt1 A_cl hA_closed hA_disj_colCore
  let η_ratio : ℝ := min (1 / 32) (η_col / η_in)
  have hηr0 : 0 < η_ratio := lt_min (by norm_num) (div_pos hηcol0 hηin0)
  have hηr32 : η_ratio ≤ 1 / 32 := min_le_left _ _
  let η : ℝ := η_in * η_ratio
  have hη0 : 0 < η := mul_pos hηin0 hηr0
  have hη_le_col : η ≤ η_col := by
    have h1 : η_ratio ≤ η_col / η_in := min_le_right _ _
    have h2 := (le_div_iff₀ hηin0).mp h1; dsimp only [η]; linarith
  have hη32 : η ≤ 1 / 32 := hη_le_col.trans hηcol32
  have hη1 : η ≤ 1 := by linarith
  have hη_disj : Disjoint (S_B.torusMap l '' (thinCollarModel4D ρ side ''
      {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ η})) A_cl :=
    hηcol_disj.mono_left (by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨_, ⟨z, ⟨hz.1, hz.2.1, hz.2.2.trans hη_le_col⟩, rfl⟩, rfl⟩)
  let δ_p : ℝ := min (1 / 16) (ρ / 4)
  have hδp0 : 0 < δ_p := lt_min (by norm_num) (by positivity)
  have hδp4 : δ_p ≤ 1 / 4 := (min_le_left _ _).trans (by norm_num)
  let F_col : Euc4 → M := S_B.torusMap l ∘ pinchThinCollar4D ρ η δ_p side
  let U_pre : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩ pinchPre4D η δ_p ⁻¹' thinCollarDom ρ
  have hUpre_open : IsOpen U_pre :=
    (contDiffOn_pinchPre4D η δ_p).continuousOn.isOpen_inter_preimage (isOpen_ne.preimage euc4FstCLM.continuous) (isOpen_thinCollarDom ρ)
  let U_col : Set Euc4 := U_pre ∩ pinchThinCollar4D ρ η δ_p side ⁻¹' S_B.torusOpenDom l
  have hPtc_cd : ContDiffOn ℝ ∞ (pinchThinCollar4D ρ η δ_p side) U_pre :=
    (thinCollarModel4D_contDiffOn ρ side).comp ((contDiffOn_pinchPre4D η δ_p).mono inter_subset_left) fun _ hz => hz.2
  have hUcol_open : IsOpen U_col :=
    hPtc_cd.continuousOn.isOpen_inter_preimage hUpre_open (S_B.isOpen_torusOpenDom l)
  have hFcol_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_col U_col :=
    (S_B.contMDiffOn_torusMap l).comp (hPtc_cd.mono inter_subset_left).contMDiffOn fun _ hz => hz.2
  have hFcol_bij : ∀ z ∈ U_col, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_col z) ∘ F_col) z) := fun z hz => by
    have hT_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_col z) ∘ S_B.torusMap l) (pinchThinCollar4D ρ η δ_p side z) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := F_col z)).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (pinchThinCollar4D ρ η δ_p side z)
        ((S_B.contMDiffOn_torusMap l).contMDiffAt ((S_B.isOpen_torusOpenDom l).mem_nhds hz.2))
    have hT_diff : DifferentiableAt ℝ (chartAt Euc4 (F_col z) ∘ S_B.torusMap l) (thinCollarModel4D ρ side (pinchPre4D η δ_p z)) :=
      (contMDiffAt_iff_contDiffAt.mp hT_cd).differentiableAt (by simp)
    have hM_diff := ((thinCollarModel4D_contDiffOn ρ side).contDiffAt ((isOpen_thinCollarDom ρ).mem_nhds hz.1.2)).differentiableAt (by simp)
    have hP_diff := ((contDiffOn_pinchPre4D η δ_p).contDiffAt ((isOpen_ne.preimage euc4FstCLM.continuous).mem_nhds hz.1.1)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_col z) ∘ S_B.torusMap l) ∘ (thinCollarModel4D ρ side ∘ pinchPre4D η δ_p)) z)
    rw [fderiv_comp z hT_diff (hM_diff.comp z hP_diff), fderiv_comp z hM_diff hP_diff]
    exact (S_B.bij_fderiv_torusMap l _ hz.2).comp ((thinCollarModel4D_bijective_fderiv hρ_lt1 side hz.1.2).comp
      (pinchPre4D_bijective_fderiv hη0 hη1 hz.1.1))
  let c : Fin 1 → Euc2 := fun _ => 0
  let r : Fin 1 → ℝ := fun _ => 1 / 2
  let P_base : Set StandardHandle := {p : StandardHandle | ∀ k : Fin 1, r k ≤ ‖(p.1 : Euc2) - c k‖}
  have hP_pre_bd : ∀ p ∈ P_base,
      1 ≤ ‖(euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 p))).1‖ ∧
      ‖(euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 p))).1‖ ≤ 5 / 4 ∧
      ‖(euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 p))).2‖ ≤ 1 := fun p hp => by
    have hlo : 1 / 2 ≤ ‖(p.1 : Euc2)‖ := by simpa [P_base, c, r] using hp 0
    have hnz : (euc4ToEuc2Prod (handleToEuc4 p)).1 ≠ 0 := by
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; intro h0; rw [h0, norm_zero] at hlo; linarith
    rw [pinchPre4D_norm_fst hnz]
    refine ⟨by simp [handleToEuc4]; linarith, by simp [handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.1.2], ?_⟩
    unfold pinchPre4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs]
    have hbd := step1_collarFixedThinScalar_bounds (δ := δ_p) hη1 (euc4ToEuc2Prod (handleToEuc4 p)).1
    rw [abs_of_pos (by linarith [hbd.1, hη0])]
    have hp2 : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by simpa [handleToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    nlinarith [hbd.2, hp2, norm_nonneg (euc4ToEuc2Prod (handleToEuc4 p)).2]
  have hFcol_dom : handleToEuc4 '' P_base ⊆ U_col := by
    rintro _ ⟨p, hp, rfl⟩
    have hlo : 1 / 2 ≤ ‖(p.1 : Euc2)‖ := by simpa [P_base, c, r] using hp 0
    have hb := hP_pre_bd p hp
    refine ⟨⟨by change (euc4ToEuc2Prod (handleToEuc4 p)).1 ≠ 0; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; intro h0; rw [h0, norm_zero] at hlo; linarith,
      thinCollarDom_of_band hρ0 hρ_lt1 hb.1 hb.2.1 hb.2.2⟩,
      S_B.torus_subset_dom l (thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb.1 hb.2.1 hb.2.2)⟩
  have hFcol_inj : Set.InjOn F_col (handleToEuc4 '' P_base) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    have hb₁ := hP_pre_bd p₁ hp₁; have hb₂ := hP_pre_bd p₂ hp₂
    have h1 := S_B.injOn_torus l (thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb₁.1 hb₁.2.1 hb₁.2.2)
      (thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb₂.1 hb₂.2.1 hb₂.2.2) hEq
    have h2 := thinCollarModel4D_injOn hρ_lt1 side (thinCollarDom_of_band hρ0 hρ_lt1 hb₁.1 hb₁.2.1 hb₁.2.2)
      (thinCollarDom_of_band hρ0 hρ_lt1 hb₂.1 hb₂.2.1 hb₂.2.2) h1
    have hnz₁ : (euc4ToEuc2Prod (handleToEuc4 p₁)).1 ≠ 0 := (hFcol_dom ⟨p₁, hp₁, rfl⟩).1.1
    have hnz₂ : (euc4ToEuc2Prod (handleToEuc4 p₂)).1 ≠ 0 := (hFcol_dom ⟨p₂, hp₂, rfl⟩).1.1
    have h3 := congrArg (pinchPreInv4D η δ_p) h2
    rwa [pinchPre4D_leftInv hη0 hη1 hnz₁, pinchPre4D_leftInv hη0 hη1 hnz₂] at h3
  have hFcol_disj_A : Disjoint (F_col '' (handleToEuc4 '' P_base)) A_cl := by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ hA
    have hb := hP_pre_bd p hp
    by_cases hhi : 1 - 2 * δ_p ≤ ‖(p.1 : Euc2)‖
    · have hmem_tor := thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb.1 hb.2.1 hb.2.2
      have hinv := thinCollarModel4D_invCoords hρ_lt1 side (thinCollarDom_of_band hρ0 hρ_lt1 hb.1 hb.2.1 hb.2.2)
      have hnv : ‖torusThickInvV (pinchThinCollar4D ρ η δ_p side (handleToEuc4 p))‖ ≤ 2 * ρ := by
        unfold pinchThinCollar4D; rw [hinv.2.2.2.2.2, norm_smul, Real.norm_eq_abs, abs_of_pos hinv.1]
        have hrot1 : ‖rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 p))).2 1)
            (if side then torusAntiE0 else torusBaseE0)‖ = 1 := by
          cases side <;> simp [norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0]
        rw [hrot1, mul_one, pinchPre4D_norm_fst (hFcol_dom ⟨p, hp, rfl⟩).1.1]
        have hδp_ρ : δ_p ≤ ρ / 4 := min_le_right _ _
        simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; nlinarith
      exact Set.disjoint_left.mp hA_disj_2ρ ⟨_, ⟨hmem_tor, hnv⟩, rfl⟩ hA
    · push Not at hhi
      have hsc : step1_collarFixedThinScalar δ_p η (p.1 : Euc2) = η :=
        step1_collarFixedThinScalar_eq_rho hδp0 hδp4 hhi.le
      have hwη : ‖(euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 p))).2‖ ≤ η := by
        unfold pinchPre4D; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hsc]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]
      exact Set.disjoint_left.mp hη_disj ⟨_, ⟨pinchPre4D η δ_p (handleToEuc4 p), ⟨hb.1, hb.2.1, hwη⟩, rfl⟩, rfl⟩ hA
  have hFcol_sub_SB : F_col '' (handleToEuc4 '' P_base) ⊆ S_B.toThickened.thickening := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hb := hP_pre_bd p hp
    rw [S_B.thickening_eq]
    exact Or.inr (mem_iUnion.mpr ⟨l, _, thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb.1 hb.2.1 hb.2.2, rfl⟩)
  have hFcol_K : Disjoint (F_col '' (handleToEuc4 '' P_base)) K :=
    S_B.toThickened.disjoint_K.mono_left hFcol_sub_SB
  have hFcol_b : ∀ p : attachingRegion, F_col (handleToEuc4 p.1) = b_thin.map p := fun p => by
    change S_B.torusMap l (pinchThinCollar4D ρ η δ_p side (handleToEuc4 p.1)) = _
    rw [pinchThinCollar4D_at_one hδp0 hδp4 side p]
    cases side <;> rfl
  have h0_le : |(0 : ℝ)| ≤ gropeShiftBound (a + 1) := by rw [abs_zero]; unfold gropeShiftBound; positivity
  let G_sub := SmoothModelGrope4D.subGrope G h0_le hηr0 hηr32
  let b_sub := b_in.subDisc ((h0_le.trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)) hηr0 hηr32
  have hb_sub_eq : b_sub = b_orig.subDisc (by norm_num : |(0 : ℝ)| ≤ 1 / 16) hη0 hη32 :=
    step1_subDisc_zero_comp b_orig hηin0 hηin32 hηr0 hηr32
  have hb_sub_match : ∀ (k : Fin 1) (p : attachingRegion),
      b_sub.map p = F_col (affDisc4D (c k) (r k) (handleToEuc4 p.1)) := fun _ p => by
    rw [hb_sub_eq]
    change b_orig.map _ = S_B.torusMap l (pinchThinCollar4D ρ η δ_p side (affDisc4D 0 (1 / 2) (handleToEuc4 p.1)))
    rw [pinchThinCollar4D_at_half hδp0 hδp4 hη0 hη32 side p]
    cases side <;> simp [b_orig, S_B.basisA_eq, S_B.basisB_eq]
  have hGsub_inter_Fcol : SmoothModelGrope4D.bodyCarrier G_sub.1 ∩ (F_col '' (handleToEuc4 '' P_base)) =
      Set.range b_sub.map := by
    apply Subset.antisymm
    · intro y ⟨hyG, hyF⟩
      have hy0 : y ∈ SmoothModelGrope4D.bodyCarrier G ∩ S_B.toThickened.thickening := ⟨G_sub.2.1 hyG, hFcol_sub_SB hyF⟩
      rw [hG_inter_SB] at hy0
      have hy1 : y ∈ SmoothModelGrope4D.bodyCarrier G_sub.1 ∩ Set.range b_in.map := ⟨hyG, hy0⟩
      rwa [G_sub.2.2.2.2] at hy1
    · rintro y ⟨p, rfl⟩
      refine ⟨SmoothModelGrope4D.bdry_subset_bodyCarrier G_sub.1 ⟨p, rfl⟩, ?_⟩
      let q : StandardHandle := (⟨(1 / 2 : ℝ) • p.1.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]; norm_num)⟩, p.1.2)
      have hq_mem : q ∈ P_base := fun _ => by
        change (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℝ) • (p.1.1 : Euc2) - 0‖
        rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]; norm_num
      have hq_eq : affDisc4D (c 0) (r 0) (handleToEuc4 p.1) = handleToEuc4 q := by simp [affDisc4D, handleToEuc4, c, r, q]
      exact ⟨handleToEuc4 q, ⟨q, hq_mem, rfl⟩, by rw [← hq_eq, ← hb_sub_match 0 p]⟩
  let V_seam : Set M := V_clear \ (A_cl ∪ S_thin.toThickened.thickening ∪ SmoothModelGrope4D.capsCarrier G)
  have hVseam_open : IsOpen V_seam :=
    hVclear_open.sdiff (((hA_closed.union S_thin.toThickened.isCompact_thickening.isClosed).union
      (step1_isCompact_gropeCaps G).isClosed))
  have hOrig_disj_thin : Disjoint (Set.range b_orig.map) S_thin.toThickened.thickening := by
    cases side
    · exact S_B.thinNormal_origBasisA_disjoint ρ hρ0 hρ_lt1 _ _ _ _ _ _ l
    · exact S_B.thinNormal_origBasisB_disjoint ρ hρ0 hρ_lt1 _ _ _ _ _ _ l
  have hbin_sub_orig : Set.range b_in.map ⊆ Set.range b_orig.map :=
    Set.range_comp_subset_range _ b_orig.map
  have hbsub_sub_orig : Set.range b_sub.map ⊆ Set.range b_orig.map := by
    rw [hb_sub_eq]; exact Set.range_comp_subset_range _ b_orig.map
  have hVseam_seam : ∀ _k : Fin 1, Set.range b_sub.map ⊆ V_seam := fun _ y hy => by
    rcases hy with ⟨p, rfl⟩
    let q : StandardHandle := (⟨(1 / 2 : ℝ) • p.1.1.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]; norm_num)⟩, p.1.2)
    have hq_mem : q ∈ P_base := fun _ => by
      change (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℝ) • (p.1.1 : Euc2) - 0‖
      rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]; norm_num
    have hq_eq : affDisc4D (c 0) (r 0) (handleToEuc4 p.1) = handleToEuc4 q := by simp [affDisc4D, handleToEuc4, c, r, q]
    have hEq := hb_sub_match 0 p
    rw [hq_eq] at hEq
    have hb := hP_pre_bd q hq_mem
    have hmem_Fcol : F_col (handleToEuc4 q) ∈ F_col '' (handleToEuc4 '' P_base) := ⟨_, ⟨q, hq_mem, rfl⟩, rfl⟩
    refine ⟨hVclear_tor ⟨_, thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb.1 hb.2.1 hb.2.2, hEq.symm⟩, ?_⟩
    rintro ((hA | hTh) | hCaps)
    · exact Set.disjoint_left.mp hFcol_disj_A (hEq ▸ hmem_Fcol) hA
    · exact Set.disjoint_left.mp hOrig_disj_thin (hbsub_sub_orig ⟨p, rfl⟩) hTh
    · exact Set.disjoint_left.mp hG_caps_disj_SB hCaps (hFcol_sub_SB (hEq ▸ hmem_Fcol))
  have hOpen_sub_caps : SmoothModelGrope4D.openCapsCarrier G ⊆ SmoothModelGrope4D.capsCarrier G :=
    step1_grope_openCaps_sub_caps G
  obtain ⟨G_ext, hGext_body, hGext_caps, hGext_open⟩ := attachHeightAGropesToBase (a := a) (m := 1) le_rfl
    c r (fun _ => by norm_num) (fun _ => by simp [c, r]; norm_num)
    (fun k₁ k₂ hne => absurd (Subsingleton.elim k₁ k₂) hne)
    F_col U_col hUcol_open hFcol_cd hFcol_bij hFcol_dom hFcol_inj hFcol_K hFcol_b
    (fun _ => b_sub) hb_sub_match (fun _ => G_sub.1)
    (fun _ => hGsub_inter_Fcol)
    (fun k₁ k₂ hne => absurd (Subsingleton.elim k₁ k₂) hne)
    (fun _ => (hG_caps_disj_SB.mono_left (G_sub.2.2.2.1.trans hOpen_sub_caps)).mono_right hFcol_sub_SB)
    (fun _ _ => step1_grope_openCaps_disj_body G_sub.1)
    V_seam hVseam_open hVseam_seam (hVclear_K.mono_left sdiff_subset)
    (fun _ => by
      rw [Set.disjoint_left]; intro y hyV hyO
      exact hyV.2 (Or.inr (hOpen_sub_caps (G_sub.2.2.2.1 hyO))))
  refine ⟨G_ext, ?_, ?_, ?_, ?_, ?_⟩
  · refine hGext_body.trans (union_subset (union_subset ?_ (iUnion_subset fun _ => G_sub.2.1.trans (subset_union_of_subset_left subset_union_left _))) (sdiff_subset.trans subset_union_right))
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hb := hP_pre_bd p hp
    exact Or.inl (Or.inr ⟨_, ⟨pinchPre4D η δ_p (handleToEuc4 p), hb, rfl⟩, rfl⟩)
  · rw [hGext_caps]; exact iUnion_subset fun _ => G_sub.2.2.1
  · rw [hGext_open]; exact iUnion_subset fun _ => G_sub.2.2.2.1
  · apply Subset.antisymm
    · rintro y ⟨hyG, hyTh⟩
      rcases hGext_body hyG with (hF | hGs) | hV
      · rcases hF with ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        have hb := hP_pre_bd p hp
        by_cases hp1 : ‖(p.1 : Euc2)‖ = 1
        · let pa : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
          exact ⟨pa, (hFcol_b pa).symm⟩
        · have hlt1 : ‖(p.1 : Euc2)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) hp1
          have hnorm_lt : ‖(euc4ToEuc2Prod (pinchPre4D η δ_p (handleToEuc4 p))).1‖ < 5 / 4 := by
            rw [pinchPre4D_norm_fst (hFcol_dom ⟨p, hp, rfl⟩).1.1]
            simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith
          have hgt := thinCollarModel4D_normV_gt_of_lt hρ0 hρ_lt1 side hb.1 hnorm_lt hb.2.2
          have hmem_tor := thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hb.1 hb.2.1 hb.2.2
          rcases hmem_tor with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpunc, -⟩, htw⟩
          dsimp only at htw
          have hinv_v := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
            (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
          have hvgt : ρ < ‖(v : Euc2)‖ := by rw [← hinv_v.2.2, htw]; exact hgt
          have hnot := S_B.thinNormal_exposedShell_notMem ρ hρ0 hρ_lt1.le
            (step1_collarFixedThinScalar δ_col ρ) (contDiff_step1_collarFixedThinScalar δ_col ρ)
            (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).1)
            (fun u => (step1_collarFixedThinScalar_bounds (by linarith) u).2)
            (step1_collarFixedThinScalar_bdy hδ0 (by linarith))
            (step1_collarFixedThinScalar_seam S_B.genus_pos hδ0 hδ8)
            l hpunc hvgt (mem_closedBall_zero_iff.mp v.2)
          rw [htw] at hnot
          exact absurd hyTh hnot
      · rcases mem_iUnion.mp hGs with ⟨_, hyGs⟩
        have hySB : y ∈ S_B.toThickened.thickening := S_B.thinNormal_thickening_subset ρ hρ0 hρ_lt1.le _ _ _ _ _ _ hyTh
        have hyIn : y ∈ Set.range b_in.map := by rw [← hG_inter_SB]; exact ⟨G_sub.2.1 hyGs, hySB⟩
        exact absurd hyTh (Set.disjoint_left.mp hOrig_disj_thin (hbin_sub_orig hyIn))
      · exact absurd hyTh (fun h => hV.2 (Or.inl (Or.inr h)))
    · exact subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier G_ext)
        (by cases side; exact S_thin.toThickened.basisA_subset l; exact S_thin.toThickened.basisB_subset l)
  · refine Disjoint.mono_left hGext_body (Disjoint.union_left (Disjoint.union_left hFcol_disj_A ?_) ?_)
    · exact disjoint_iUnion_left.mpr fun _ => hA_disj_Gbody.mono_left G_sub.2.1
    · rw [Set.disjoint_left]; intro y hyV hA; exact hyV.2 (Or.inl (Or.inl hA))

end ExtendGropeSubDiscThinNormal

/-! ## Section 3 — Zero-Flow Parallel Exterior Copies (`step1_exterior_parallelCopies`) -/

section ParallelExteriorCopies

private lemma step1_norm_zero_s_le1 {s : ℝ} (hs : |s| ≤ 1 / 8) :
    ‖(WithLp.toLp 2 ![0, s] : Euc2)‖ ≤ 1 := by
  have hsq : ‖(WithLp.toLp 2 ![0, s] : Euc2)‖ ^ 2 = s ^ 2 := by
    rw [euc2_norm_sq_expand]; simp
  have ⟨hlo, hhi⟩ := abs_le.mp hs
  nlinarith only [hsq, hlo, hhi, norm_nonneg (WithLp.toLp 2 ![0, s] : Euc2)]

private lemma extMeridHitPt_injective {ε Λ_B ρ : ℝ} (hε0 : 0 < ε) (hΛB0 : 0 < Λ_B) (hρ0 : 0 < ρ) :
    Function.Injective (fun s : ℝ => extMeridHitPt ε Λ_B ρ s) := by
  intro s₁ s₂ hEq
  have h1 : extMeridHitRadius ε Λ_B ρ s₁ = extMeridHitRadius ε Λ_B ρ s₂ := by
    have hnorm := congrArg (fun v : Euc2 => v 0) hEq
    simpa [extMeridHitPt, torusAntiE0] using hnorm
  dsimp only [extMeridHitRadius] at h1
  have hc : 0 < ε / (2 * Λ_B) := div_pos hε0 (by linarith)
  have h2 : 1 - (1 / 2 : ℝ) * ρ * s₁ = 1 - (1 / 2 : ℝ) * ρ * s₂ := mul_left_cancel₀ hc.ne' (by linarith)
  nlinarith

/-- Extracts `m` pairwise framing-disjoint embedded meridian discs `D_e k := D_ext.subCap` and `m`
pairwise body-disjoint height-`(a + 1)` gropes `T_e k := (T_ext.subGrope).1` from `(T_ext, D_ext)`
hitting `S_B.coreSurface` uniquely & 4D-transversely at distinct points
`u_e k ∈ strictRootPuncturedBase S_B.genus \ Z_forb`! -/
theorem step1_exterior_parallelCopies
    {K : Set M} {b_S : FramedDiskBoundary M K} {a : ℕ}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus)
    (S_B : SmoothModelSurfaceStage4D (S.toThickened.basisB j))
    {ε Λ_B α ρ δ_B' : ℝ}
    (hε0 : 0 < ε) (hΛB0 : 0 < Λ_B) (hρ0 : 0 < ρ)
    (hδB'32 : δ_B' ≤ 1 / 32)
    {b_ext : FramedDiskBoundary M K}
    (T_ext : SmoothModelGrope4D b_ext (a + 1))
    (D_ext : SmoothCap4D b_ext)
    (hT_inter_D : T_ext.bodyCarrier ∩ Set.range D_ext.disc.framing = Set.range b_ext.map)
    (hD_inj : Set.InjOn D_ext.disc.framing Set.univ)
    (hD_eq : ∀ p : StandardHandle,
      D_ext.disc.framing p = S.torusMap j (extLinkingAnnulus4D ε α ρ (extAffMerid (handleToEuc4 p))))
    (hD_hits : ∀ (s : ℝ) (_hs : |s| ≤ 1 / 8) (hv : WithLp.toLp 2 ![0, s] ∈ ClosedD2),
      let u_h := extMeridHitPt ε Λ_B ρ s
      let v_s : ClosedD2 := ⟨WithLp.toLp 2 ![0, s], hv⟩
      1 - δ_B' < ‖u_h‖ ∧ ‖u_h‖ < 1 ∧
      D_ext.disc.framing (⟨0, mem_closedBall_self zero_le_one⟩, v_s) =
        S_B.baseMap (euc2ProdToEuc4 (u_h, 0)) ∧
      (∀ (x : ClosedD2) (y : M), y ∈ S_B.toThickened.coreSurface →
        D_ext.disc.framing (x, v_s) = y →
        x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ y = S_B.baseMap (euc2ProdToEuc4 (u_h, 0))) ∧
      IsManifoldTransverseAt 4
        (fun x : Euc2 => S.torusMap j (extLinkingAnnulus4D ε α ρ
          (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, s])))))
        (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 u_h)
    (m : ℕ) {Z_forb : Set Euc2} (hZ_fin : Z_forb.Finite) :
    ∃ (α_c : Fin m → ℝ) (ρ_c : ℝ)
      (hα_c : ∀ k, |α_c k| ≤ gropeShiftBound (a + 1))
      (hρc0 : 0 < ρ_c) (hρc32 : ρ_c ≤ 1 / 32)
      (u_e : Fin m → Euc2),
      let hα16 : ∀ k, |α_c k| ≤ 1 / 16 := fun k => ((hα_c k).trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)
      let b_e : Fin m → FramedDiskBoundary M K := fun k => b_ext.subDisc (hα16 k) hρc0 hρc32
      let D_e : ∀ k : Fin m, SmoothCap4D (b_e k) := fun k => D_ext.subCap (hα16 k) hρc0 hρc32
      let T_e : ∀ k : Fin m, SmoothModelGrope4D (b_e k) (a + 1) :=
        fun k => (SmoothModelGrope4D.subGrope T_ext (hα_c k) hρc0 hρc32).1
      (∀ k, u_e k ∈ strictRootPuncturedBase S_B.toThickened.genus) ∧
      Function.Injective u_e ∧
      (∀ k, u_e k ∉ Z_forb) ∧
      (∀ k, (D_e k).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ = S_B.baseMap (euc2ProdToEuc4 (u_e k, 0))) ∧
      (∀ k (x : ClosedD2), (D_e k).disc.core x ∈ S_B.toThickened.coreSurface →
        x = ⟨0, mem_closedBall_self zero_le_one⟩) ∧
      (∀ k, IsManifoldTransverseAt 4 (discCoreMap4D (D_e k).disc)
        (fun u : Euc2 => S_B.baseMap (euc2ProdToEuc4 (u, 0))) 0 (u_e k)) ∧
      (∀ k, Set.InjOn (D_e k).disc.framing Set.univ) ∧
      (Pairwise fun k₁ k₂ => Disjoint (Set.range (D_e k₁).disc.framing) (Set.range (D_e k₂).disc.framing)) ∧
      (Pairwise fun k₁ k₂ => Disjoint (T_e k₁).bodyCarrier (T_e k₂).bodyCarrier) ∧
      (∀ k, (T_e k).bodyCarrier ∩ Set.range (D_e k).disc.framing = Set.range (b_e k).map) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (T_e k₁).bodyCarrier (Set.range (D_e k₂).disc.framing)) := by
  classical
  let B : ℝ := gropeShiftBound (a + 1)
  have hB0 : 0 < B := by dsimp only [B, gropeShiftBound]; positivity
  have hB200 : B ≤ 1 / 200 := gropeShiftBound_le_200 (a + 1)
  let M_tot : ℕ := m + hZ_fin.toFinset.card + 1
  have hMpos : (0 : ℝ) < (M_tot : ℝ) := by positivity
  let α_all : Fin M_tot → ℝ := fun idx => (B / (M_tot : ℝ)) * (idx.1 : ℝ)
  have hα_all_bd : ∀ idx : Fin M_tot, |α_all idx| ≤ B := fun idx => by
    have hnn : 0 ≤ α_all idx := mul_nonneg (div_nonneg hB0.le hMpos.le) (Nat.cast_nonneg _)
    rw [abs_of_nonneg hnn]
    have hle : (idx.1 : ℝ) ≤ (M_tot : ℝ) := by exact_mod_cast idx.2.le
    calc (B / (M_tot : ℝ)) * (idx.1 : ℝ) ≤ (B / (M_tot : ℝ)) * (M_tot : ℝ) :=
          mul_le_mul_of_nonneg_left hle (div_nonneg hB0.le hMpos.le)
      _ = B := div_mul_cancel₀ B hMpos.ne'
  have hα_all_sep : ∀ idx₁ idx₂ : Fin M_tot, idx₁ ≠ idx₂ → B / (M_tot : ℝ) ≤ |α_all idx₁ - α_all idx₂| := fun idx₁ idx₂ hne => by
    have hdiff : α_all idx₁ - α_all idx₂ = (B / (M_tot : ℝ)) * ((idx₁.1 : ℝ) - (idx₂.1 : ℝ)) := by
      dsimp only [α_all]; ring
    rw [hdiff, abs_mul, abs_of_pos (div_pos hB0 hMpos)]
    have h1 : (1 : ℝ) ≤ |(idx₁.1 : ℝ) - (idx₂.1 : ℝ)| := by
      have hne_nat : idx₁.1 ≠ idx₂.1 := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_nat with hlt | hgt
      · have hle : (idx₁.1 : ℝ) + 1 ≤ (idx₂.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have hle : (idx₂.1 : ℝ) + 1 ≤ (idx₁.1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    nlinarith [div_pos hB0 hMpos]
  let u_all : Fin M_tot → Euc2 := fun idx => extMeridHitPt ε Λ_B ρ (Real.sin (α_all idx))
  have hu_all_inj : Function.Injective u_all := fun i₁ i₂ hEq => by
    have hsin : Real.sin (α_all i₁) = Real.sin (α_all i₂) := extMeridHitPt_injective hε0 hΛB0 hρ0 hEq
    have h1 : α_all i₁ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have hab := (hα_all_bd i₁).trans hB200
      have ⟨hlo, hhi⟩ := abs_le.mp hab
      exact ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
    have h2 : α_all i₂ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      have hab := (hα_all_bd i₂).trans hB200
      have ⟨hlo, hhi⟩ := abs_le.mp hab
      exact ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
    have hαEq : α_all i₁ = α_all i₂ := Real.strictMonoOn_sin.injOn h1 h2 hsin
    by_contra hne
    have hsep := hα_all_sep i₁ i₂ hne
    rw [hαEq, sub_self, abs_zero] at hsep
    linarith [div_pos hB0 hMpos]
  let S_good : Finset (Fin M_tot) := Finset.univ.filter fun idx => u_all idx ∉ Z_forb
  have hS_card : m ≤ S_good.card := by
    let S_bad : Finset (Fin M_tot) := Finset.univ.filter fun idx => u_all idx ∈ Z_forb
    have hpart : S_bad.card + S_good.card = M_tot := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M_tot)))
        (p := fun idx => u_all idx ∈ Z_forb)
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    have hbad_le : S_bad.card ≤ hZ_fin.toFinset.card := by
      have himg : S_bad.image u_all ⊆ hZ_fin.toFinset := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨idx, hidx, rfl⟩
        exact hZ_fin.mem_toFinset.mpr (Finset.mem_filter.mp hidx).2
      calc S_bad.card = (S_bad.image u_all).card := (Finset.card_image_of_injective S_bad hu_all_inj).symm
        _ ≤ hZ_fin.toFinset.card := Finset.card_le_card himg
    dsimp only [M_tot] at hpart; omega
  obtain ⟨T_fin, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hS_card
  let eT : Fin m ≃ T_fin := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT_card])).symm
  let ι : Fin m → Fin M_tot := fun k => (eT k).1
  have hι_inj : Function.Injective ι := fun k₁ k₂ h => eT.injective (Subtype.ext h)
  let α_c : Fin m → ℝ := fun k => α_all (ι k)
  let ρ_c : ℝ := min (1 / 32) (B / (5 * (M_tot : ℝ)))
  have hα_c : ∀ k, |α_c k| ≤ gropeShiftBound (a + 1) := fun k => hα_all_bd (ι k)
  have hρc0 : 0 < ρ_c := lt_min (by norm_num) (div_pos hB0 (by positivity))
  have hρc32 : ρ_c ≤ 1 / 32 := min_le_left _ _
  have hsep_c : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ → 5 * ρ_c ≤ |α_c k₁ - α_c k₂| := fun k₁ k₂ hne => by
    have h1 : 5 * ρ_c ≤ B / (M_tot : ℝ) := by
      have hle : ρ_c ≤ B / (5 * (M_tot : ℝ)) := min_le_right _ _
      have h5 : 5 * ρ_c ≤ 5 * (B / (5 * (M_tot : ℝ))) := by linarith
      calc 5 * ρ_c ≤ 5 * (B / (5 * (M_tot : ℝ))) := h5
        _ = B / (M_tot : ℝ) := by field_simp [hMpos.ne']
    exact h1.trans (hα_all_sep (ι k₁) (ι k₂) fun h => hne (hι_inj h))
  let hα16 : ∀ k, |α_c k| ≤ 1 / 16 := fun k => ((hα_c k).trans (gropeShiftBound_le_200 (a + 1))).trans (by norm_num)
  let b_e : Fin m → FramedDiskBoundary M K := fun k => b_ext.subDisc (hα16 k) hρc0 hρc32
  let D_e : ∀ k : Fin m, SmoothCap4D (b_e k) := fun k => D_ext.subCap (hα16 k) hρc0 hρc32
  let T_e : ∀ k : Fin m, SmoothModelGrope4D (b_e k) (a + 1) :=
    fun k => (SmoothModelGrope4D.subGrope T_ext (hα_c k) hρc0 hρc32).1
  let u_e : Fin m → Euc2 := fun k => u_all (ι k)
  have hsin_le8 : ∀ k, |Real.sin (α_c k)| ≤ 1 / 8 := fun k =>
    (Real.abs_sin_le_abs).trans (((hα_c k).trans hB200).trans (by norm_num))
  have hvs_mem : ∀ k, WithLp.toLp 2 ![0, Real.sin (α_c k)] ∈ ClosedD2 := fun k =>
    mem_closedBall_zero_iff.mpr (step1_norm_zero_s_le1 (hsin_le8 k))
  have hDe_core_eq : ∀ (k : Fin m) (x : ClosedD2),
      (D_e k).disc.core x = D_ext.disc.framing (x, ⟨WithLp.toLp 2 ![0, Real.sin (α_c k)], hvs_mem k⟩) := fun k x => by
    change D_ext.disc.framing (x, _) = D_ext.disc.framing (x, _)
    congr 1; refine Prod.ext rfl (Subtype.ext ?_); ext i; fin_cases i <;> simp
  have hDe_pw : Pairwise fun k₁ k₂ => Disjoint (Set.range (D_e k₁).disc.framing) (Set.range (D_e k₂).disc.framing) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
    have hEqH := hD_inj (mem_univ _) (mem_univ _) hEq.symm
    have hy : Real.sin (α_c k₁) + ρ_c * (p₁.2 : Euc2) 1 = Real.sin (α_c k₂) + ρ_c * (p₂.2 : Euc2) 1 := by
      have h2 := congrArg (fun q : StandardHandle => (q.2 : Euc2) 1) hEqH
      simpa [Matrix.cons_val_one] using h2
    have hw1 : |(p₁.2 : Euc2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₁.2.1 1).trans (mem_closedBall_zero_iff.mp p₁.2.2)
    have hw2 : |(p₂.2 : Euc2) 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p₂.2.1 1).trans (mem_closedBall_zero_iff.mp p₂.2.2)
    have h1 : |(Real.sin (α_c k₁) + ρ_c * (p₁.2 : Euc2) 1) - Real.sin (α_c k₁)| ≤ 2 * ρ_c := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hρc0]; nlinarith
    have h2 : |(Real.sin (α_c k₂) + ρ_c * (p₂.2 : Euc2) 1) - Real.sin (α_c k₂)| ≤ 2 * ρ_c := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hρc0]; nlinarith
    exact sin_band_disjoint (hα16 k₁) (hα16 k₂) hρc0 (hsep_c k₁ k₂ hne) h1 (hy ▸ h2)
  refine ⟨α_c, ρ_c, hα_c, hρc0, hρc32, u_e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hDe_pw, ?_, ?_, ?_⟩
  · intro k
    have hhit := hD_hits (Real.sin (α_c k)) (hsin_le8 k) (hvs_mem k)
    refine ⟨hhit.2.1, fun l => ?_⟩
    by_contra hle; push Not at hle
    have hq := punctureBall_norm_lt_quarter S_B.genus_pos l hle
    have hlo : 31 / 32 < ‖u_e k‖ := by linarith [hhit.1, hδB'32]
    linarith
  · exact hu_all_inj.comp hι_inj
  · intro k
    exact (Finset.mem_filter.mp (hT_sub (eT k).2)).2
  · intro k
    rw [hDe_core_eq]
    exact (hD_hits (Real.sin (α_c k)) (hsin_le8 k) (hvs_mem k)).2.2.1
  · intro k x hx
    rw [hDe_core_eq] at hx
    exact ((hD_hits (Real.sin (α_c k)) (hsin_le8 k) (hvs_mem k)).2.2.2.1 x _ hx rfl).1
  · intro k
    have htr := (hD_hits (Real.sin (α_c k)) (hsin_le8 k) (hvs_mem k)).2.2.2.2
    have hev : discCoreMap4D (D_e k).disc =ᶠ[𝓝 (0 : Euc2)]
        (fun x : Euc2 => S.torusMap j (extLinkingAnnulus4D ε α ρ
          (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, Real.sin (α_c k)]))))) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (zero_lt_one : (0 : ℝ) < 1))] with x hx
      have hx1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp hx).le
      let xC : ClosedD2 := ⟨x, mem_closedBall_zero_iff.mpr hx1⟩
      have h0 : discCoreMap4D (D_e k).disc x = (D_e k).disc.core xC := by
        change (D_e k).disc.extMap (handleToEuc4 (xC, ⟨0, mem_closedBall_self zero_le_one⟩)) =
          (D_e k).disc.framing (xC, ⟨0, mem_closedBall_self zero_le_one⟩)
        exact (D_e k).disc.extMap_eq _
      rw [h0, hDe_core_eq k xC, hD_eq]; rfl
    intro hEq
    have h0eq : discCoreMap4D (D_e k).disc 0 =
        S.torusMap j (extLinkingAnnulus4D ε α ρ (extAffMerid (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, Real.sin (α_c k)])))) :=
      hev.self_of_nhds
    have htr' := htr (h0eq.symm.trans hEq)
    have hcomp_ev : (chartAt Euc4 (discCoreMap4D (D_e k).disc 0) ∘ discCoreMap4D (D_e k).disc) =ᶠ[𝓝 (0 : Euc2)]
        (chartAt Euc4 (S.torusMap j (extLinkingAnnulus4D ε α ρ (extAffMerid (euc2ProdToEuc4 (0, WithLp.toLp 2 ![0, Real.sin (α_c k)]))))) ∘
          fun x : Euc2 => S.torusMap j (extLinkingAnnulus4D ε α ρ (extAffMerid (euc2ProdToEuc4 (x, WithLp.toLp 2 ![0, Real.sin (α_c k)]))))) := by
      rw [h0eq]
      exact hev.mono fun x hx => congrArg _ hx
    dsimp only [D_e, u_e] at hEq h0eq hcomp_ev ⊢
    change LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D (D_e k).disc 0) ∘ discCoreMap4D (D_e k).disc) 0).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D (D_e k).disc 0) ∘ fun u => S_B.baseMap (euc2ProdToEuc4 (u, 0))) (u_e k)).toLinearMap = ⊤
    rw [hcomp_ev.fderiv_eq, h0eq]
    exact htr'
  · intro k p₁ _ p₂ _ hEq
    have hEqH := hD_inj (mem_univ _) (mem_univ _) hEq
    dsimp only at hEqH
    have hp1 : p₁.1 = p₂.1 := (Prod.mk.inj hEqH).1
    have hvEq : (WithLp.toLp 2 ![ρ_c * (p₁.2 : Euc2) 0, Real.sin (α_c k) + ρ_c * (p₁.2 : Euc2) 1] : Euc2) =
        WithLp.toLp 2 ![ρ_c * (p₂.2 : Euc2) 0, Real.sin (α_c k) + ρ_c * (p₂.2 : Euc2) 1] :=
      Subtype.ext_iff.mp (Prod.mk.inj hEqH).2
    have hv : p₁.2 = p₂.2 := Subtype.ext <| by
      ext i; fin_cases i
      · have h0 := congrArg (fun v : Euc2 => v 0) hvEq
        simp only [Matrix.cons_val_zero] at h0
        exact mul_left_cancel₀ hρc0.ne' h0
      · have h1 := congrArg (fun v : Euc2 => v 1) hvEq
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
        exact mul_left_cancel₀ hρc0.ne' (add_left_cancel h1)
    exact Prod.ext hp1 hv
  · intro k₁ k₂ hne
    exact SmoothModelGrope4D.subGrope_body_disjoint T_ext (hα_c k₁) (hα_c k₂) hρc0 hρc32 (hsep_c k₁ k₂ hne)
  · intro k
    apply Subset.antisymm
    · intro y ⟨hyT, hyD⟩
      let hsub := SmoothModelGrope4D.subGrope T_ext (hα_c k) hρc0 hρc32
      have hy0 : y ∈ T_ext.bodyCarrier ∩ Set.range D_ext.disc.framing :=
        ⟨hsub.2.1 hyT, D_ext.subCap_range_subset (hα16 k) hρc0 hρc32 hyD⟩
      rw [hT_inter_D] at hy0
      have hy1 : y ∈ hsub.1.bodyCarrier ∩ Set.range b_ext.map := ⟨hyT, hy0⟩
      rwa [hsub.2.2.2.2] at hy1
    · exact subset_inter (SmoothModelGrope4D.bdry_subset_bodyCarrier (T_e k))
        (by rintro _ ⟨p, rfl⟩; exact ⟨p.1, (D_e k).disc.agrees_boundary p⟩)
  · intro k₁ k₂ hne
    rw [Set.disjoint_left]; intro y hyT hyD
    let hsub := SmoothModelGrope4D.subGrope T_ext (hα_c k₁) hρc0 hρc32
    have hy0 : y ∈ T_ext.bodyCarrier ∩ Set.range D_ext.disc.framing :=
      ⟨hsub.2.1 hyT, D_ext.subCap_range_subset (hα16 k₂) hρc0 hρc32 hyD⟩
    rw [hT_inter_D] at hy0
    have hyb : y ∈ Set.range (b_e k₁).map := by
      have hy1 : y ∈ hsub.1.bodyCarrier ∩ Set.range b_ext.map := ⟨hyT, hy0⟩
      rwa [hsub.2.2.2.2] at hy1
    rcases hyb with ⟨p, rfl⟩
    exact Set.disjoint_left.mp (hDe_pw hne) ⟨p.1, (D_e k₁).disc.agrees_boundary p⟩ hyD

end ParallelExteriorCopies

end Poincare4DModern.Core
