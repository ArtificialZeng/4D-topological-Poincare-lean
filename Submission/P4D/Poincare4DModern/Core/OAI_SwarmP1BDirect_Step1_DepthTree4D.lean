import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Sub1Init4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1A — Height-Polymorphic Depth-Tree Push-Off & Finite Sequential Separation
(`OAI_SwarmP1BDirect_Step1_DepthTree4D`)

Shared height-polymorphic grope contraction & carrier-separation utilities used by
`OAI_SwarmP1BDirect_Step1_Sub6ShellSep4D`:
- `step1_build_graftTopStage` & `step1_replaceLeaves_top_child_sub`
- `step1_partition_contract_and_pushOff`: simultaneous contraction `(m+1)+(d+1) → d+1` pushing
  an external height-`(hB+1)` family into `step1_oneHop WA (VB l)` with 100% carrier disjointness
- `step1_finite_seq_contract_separate`: finite sequential separation inside an open room `Room`
- `step1_locallyFinite_union_pair`, `step1_stage1_anchor`, `step1_carrier_sdiff_of_stage_and_children`,
  `step1_carrier_disj_of_sdiff_disj`.

Zero `sorry`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

/-! ## Section 2 — Height-Polymorphic Grafting, Partitioned Push-Off & Finite Sequential Separation -/

section PolymorphicSep

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma step1_locallyFinite_union_pair {α : Type*} {A B : α → Set M}
    (hA : LocallyFinite A) (hB : LocallyFinite B) :
    LocallyFinite (fun i => A i ∪ B i) := by
  intro x
  obtain ⟨U₁, hU₁, hF₁⟩ := hA x
  obtain ⟨U₂, hU₂, hF₂⟩ := hB x
  refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, (hF₁.union hF₂).subset ?_⟩
  rintro i ⟨y, hy1 | hy2, hyU₁, hyU₂⟩
  · exact Or.inl ⟨y, hy1, hyU₁⟩
  · exact Or.inr ⟨y, hy2, hyU₂⟩

private lemma iUnion_sigma_sum_s6 {J : Type*} {I₁ I₂ : J → Type*} {α : Type*}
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

/-- Top-level stage-preserving depth-`(d + 1)` grafting output. -/
private structure Step1TopGrafted {K : Set M} (m d : ℕ) {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b (m + (d + 1)))
    (C : ∀ i : P1BStep1B_DepthIdx m (d + 1) G, SmoothCap4D (p1bStep1B_depthBdy m (d + 1) G i)) where
  grope : SmoothModelGrope4D b (d + 1)
  stage_eq : grope.stage = G.stage
  body_eq : SmoothModelGrope4D.bodyCarrier grope = p1bStep1B_truncBody m (d + 1) G
  caps_eq : SmoothModelGrope4D.capsCarrier grope =
    ⋃ i : P1BStep1B_DepthIdx m (d + 1) G, Set.range (C i).disc.framing
  openCaps_eq : SmoothModelGrope4D.openCapsCarrier grope =
    ⋃ i : P1BStep1B_DepthIdx m (d + 1) G,
      (C i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
  child_sub : ∀ (S : Set M),
    (∀ j, SmoothModelGrope4D.carrier (G.childA j) ⊆ S) →
    (∀ j, SmoothModelGrope4D.carrier (G.childB j) ⊆ S) →
    (∀ i, Set.range (C i).disc.framing ⊆ S) →
    (∀ j, SmoothModelGrope4D.carrier (grope.childA j) ⊆ S) ∧
    (∀ j, SmoothModelGrope4D.carrier (grope.childB j) ⊆ S)

private def step1_build_graftTopStage {K : Set M} (m d : ℕ) {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b (m + (d + 1)))
    (C : ∀ i : P1BStep1B_DepthIdx m (d + 1) G, SmoothCap4D (p1bStep1B_depthBdy m (d + 1) G i))
    (hOpen : ∀ i : P1BStep1B_DepthIdx m (d + 1) G,
      Disjoint ((C i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (p1bStep1B_truncBody m (d + 1) G)) :
    Step1TopGrafted m d G C :=
  let recA : ∀ j : Fin G.stage.toThickened.genus,
      P1BStep1B_GraftedGrope m d (G.childA j) (fun i => C ⟨j, Sum.inl i⟩) := fun j =>
    Classical.choice (p1bStep1B_exists_graftCaps m d (G.childA j) (fun i => C ⟨j, Sum.inl i⟩)
      fun i => (hOpen ⟨j, Sum.inl i⟩).mono_right
        ((subset_iUnion (fun l => p1bStep1B_truncBody m d (G.childA l)) j).trans
          (subset_union_right.trans subset_union_left)))
  let recB : ∀ j : Fin G.stage.toThickened.genus,
      P1BStep1B_GraftedGrope m d (G.childB j) (fun i => C ⟨j, Sum.inr i⟩) := fun j =>
    Classical.choice (p1bStep1B_exists_graftCaps m d (G.childB j) (fun i => C ⟨j, Sum.inr i⟩)
      fun i => (hOpen ⟨j, Sum.inr i⟩).mono_right
        ((subset_iUnion (fun l => p1bStep1B_truncBody m d (G.childB l)) j).trans
          subset_union_right))
  let G' : SmoothModelGrope4D b (d + 1) :=
    { stage := G.stage
      childA := fun j => (recA j).grope
      childB := fun j => (recB j).grope
      childA_inter_stage := fun j => by
        change SmoothModelGrope4D.bodyCarrier (recA j).grope ∩ _ = _
        rw [(recA j).body_eq]
        exact Subset.antisymm
          ((inter_subset_inter_left _ (p1bStep1B_truncBody_subset_bodyCarrier m d (G.childA j))).trans
            (G.childA_inter_stage j).subset)
          (subset_inter (p1bStep1B_bdry_subset_truncBody m d (G.childA j))
            (G.stage.toThickened.basisA_subset j))
      childB_inter_stage := fun j => by
        change SmoothModelGrope4D.bodyCarrier (recB j).grope ∩ _ = _
        rw [(recB j).body_eq]
        exact Subset.antisymm
          ((inter_subset_inter_left _ (p1bStep1B_truncBody_subset_bodyCarrier m d (G.childB j))).trans
            (G.childB_inter_stage j).subset)
          (subset_inter (p1bStep1B_bdry_subset_truncBody m d (G.childB j))
            (G.stage.toThickened.basisB_subset j))
      child_body_pw := fun x y hxy => by
        have h0 := G.child_body_pw hxy
        cases x <;> cases y <;> simp only [Sum.elim_inl, Sum.elim_inr] at h0 ⊢
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (recA _).grope)
            (SmoothModelGrope4D.bodyCarrier (recA _).grope)
          rw [(recA _).body_eq, (recA _).body_eq]
          exact h0.mono (p1bStep1B_truncBody_subset_bodyCarrier m d _)
            (p1bStep1B_truncBody_subset_bodyCarrier m d _)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (recA _).grope)
            (SmoothModelGrope4D.bodyCarrier (recB _).grope)
          rw [(recA _).body_eq, (recB _).body_eq]
          exact h0.mono (p1bStep1B_truncBody_subset_bodyCarrier m d _)
            (p1bStep1B_truncBody_subset_bodyCarrier m d _)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (recB _).grope)
            (SmoothModelGrope4D.bodyCarrier (recA _).grope)
          rw [(recB _).body_eq, (recA _).body_eq]
          exact h0.mono (p1bStep1B_truncBody_subset_bodyCarrier m d _)
            (p1bStep1B_truncBody_subset_bodyCarrier m d _)
        · change Disjoint (SmoothModelGrope4D.bodyCarrier (recB _).grope)
            (SmoothModelGrope4D.bodyCarrier (recB _).grope)
          rw [(recB _).body_eq, (recB _).body_eq]
          exact h0.mono (p1bStep1B_truncBody_subset_bodyCarrier m d _)
            (p1bStep1B_truncBody_subset_bodyCarrier m d _)
      child_openCaps_disj_body := fun x => by
        have hBeq : G.stage.toThickened.thickening ∪
            (⋃ j, SmoothModelGrope4D.bodyCarrier (recA j).grope) ∪
            (⋃ j, SmoothModelGrope4D.bodyCarrier (recB j).grope) =
            p1bStep1B_truncBody m (d + 1) G := by
          change G.stage.toThickened.thickening ∪ _ ∪ _ = G.stage.toThickened.thickening ∪ _ ∪ _
          simp only [fun j => (recA j).body_eq, fun j => (recB j).body_eq]
        rw [hBeq]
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
    stage_eq := rfl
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
      exact iUnion_sigma_sum_s6 (fun i => Set.range (C i).disc.framing)
    openCaps_eq := by
      change (⋃ j, SmoothModelGrope4D.openCapsCarrier (recA j).grope) ∪
        (⋃ j, SmoothModelGrope4D.openCapsCarrier (recB j).grope) = _
      simp only [fun j => (recA j).openCaps_eq, fun j => (recB j).openCaps_eq]
      exact iUnion_sigma_sum_s6 (fun i =>
        (C i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
    child_sub := fun S hA hB hC =>
      ⟨fun j => by
        change SmoothModelGrope4D.bodyCarrier (recA j).grope ∪
          SmoothModelGrope4D.capsCarrier (recA j).grope ⊆ S
        rw [(recA j).body_eq, (recA j).caps_eq]
        exact union_subset
          ((p1bStep1B_truncBody_subset_bodyCarrier m d (G.childA j)).trans
            (subset_union_left.trans (hA j)))
          (iUnion_subset fun i => hC ⟨j, Sum.inl i⟩),
       fun j => by
        change SmoothModelGrope4D.bodyCarrier (recB j).grope ∪
          SmoothModelGrope4D.capsCarrier (recB j).grope ⊆ S
        rw [(recB j).body_eq, (recB j).caps_eq]
        exact union_subset
          ((p1bStep1B_truncBody_subset_bodyCarrier m d (G.childB j)).trans
            (subset_union_left.trans (hB j)))
          (iUnion_subset fun i => hC ⟨j, Sum.inr i⟩)⟩ }

private lemma step1_replaceLeaves_top_child_sub {K : Set M} {h : ℕ} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b (h + 1))
    (C' : ∀ ℓ : SmoothModelGrope4D.LeafIdx G, SmoothCap4D (SmoothModelGrope4D.leafBdy G ℓ))
    (hOpen : ∀ ℓ : SmoothModelGrope4D.LeafIdx G,
      Disjoint ((C' ℓ).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (SmoothModelGrope4D.bodyCarrier G))
    (S : Set M)
    (hA : ∀ j, SmoothModelGrope4D.carrier (G.childA j) ⊆ S)
    (hB : ∀ j, SmoothModelGrope4D.carrier (G.childB j) ⊆ S)
    (hC : ∀ ℓ, Set.range (C' ℓ).disc.framing ⊆ S) :
    (∀ j, SmoothModelGrope4D.carrier ((SmoothModelGrope4D.replaceLeaves G C' hOpen).1.childA j) ⊆ S) ∧
    (∀ j, SmoothModelGrope4D.carrier ((SmoothModelGrope4D.replaceLeaves G C' hOpen).1.childB j) ⊆ S) := by
  constructor <;> intro j
  · dsimp only [SmoothModelGrope4D.replaceLeaves]
    refine union_subset ?_ ?_
    · exact ((SmoothModelGrope4D.replaceLeaves (G.childA j) _ _).2.1).subset.trans
        (subset_union_left.trans (hA j))
    · exact ((SmoothModelGrope4D.replaceLeaves (G.childA j) _ _).2.2.1).subset.trans
        (iUnion_subset fun ℓ => hC (Sum.inl ⟨j, ℓ⟩))
  · dsimp only [SmoothModelGrope4D.replaceLeaves]
    refine union_subset ?_ ?_
    · exact ((SmoothModelGrope4D.replaceLeaves (G.childB j) _ _).2.1).subset.trans
        (subset_union_left.trans (hB j))
    · exact ((SmoothModelGrope4D.replaceLeaves (G.childB j) _ _).2.2.1).subset.trans
        (iUnion_subset fun ℓ => hC (Sum.inr ⟨j, ℓ⟩))

private lemma step1_grope_openCaps_sub_carrier {K : Set M} {h : ℕ} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b h) :
    SmoothModelGrope4D.openCapsCarrier G ⊆ SmoothModelGrope4D.carrier G := by
  intro y hy; right
  rw [SmoothModelGrope4D.openCapsCarrier_eq_iUnion_leafCap] at hy
  rw [SmoothModelGrope4D.capsCarrier_eq_iUnion_leafCap]
  rcases mem_iUnion.mp hy with ⟨ℓ, p, _, rfl⟩
  exact mem_iUnion.mpr ⟨ℓ, p, rfl⟩

lemma step1_grope_child_carrier_sub_carrier {K : Set M} {h : ℕ} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b (h + 1)) (j : Fin G.stage.toThickened.genus) :
    SmoothModelGrope4D.carrier (G.childA j) ⊆ SmoothModelGrope4D.carrier G ∧
    SmoothModelGrope4D.carrier (G.childB j) ⊆ SmoothModelGrope4D.carrier G :=
  ⟨union_subset
    ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G.childA l)) j).trans
      ((subset_union_right.trans subset_union_left).trans subset_union_left))
    ((subset_iUnion (fun l => SmoothModelGrope4D.capsCarrier (G.childA l)) j).trans
      (subset_union_left.trans subset_union_right)),
   union_subset
    ((subset_iUnion (fun l => SmoothModelGrope4D.bodyCarrier (G.childB l)) j).trans
      (subset_union_right.trans subset_union_left))
    ((subset_iUnion (fun l => SmoothModelGrope4D.capsCarrier (G.childB l)) j).trans
      (subset_union_right.trans subset_union_right))⟩

set_option maxHeartbeats 800000 in
/-- Height-polymorphic partitioned contraction & push-off: contracts `GA` from `(m + 1) + (d + 1)`
to `d + 1` inside `WA` while pushing `GB` leaf caps into `step1_oneHop WA (VB l)`, yielding
**100% carrier-disjointness** between every `GA' k` and every `GB' l`! -/
theorem step1_partition_contract_and_pushOff
    (orient : SmoothOrientation4D M) {K Z₀ : Set M} (hZ₀_cl : IsClosed Z₀)
    (m d hB : ℕ)
    {κA κB : Type} [Countable κA] [Countable κB]
    {bA : κA → FramedDiskBoundary M K}
    (GA : ∀ k : κA, SmoothModelGrope4D (bA k) ((m + 1) + (d + 1)))
    (WA : κA → Set M)
    (hWA_open : ∀ k, IsOpen (WA k))
    (hWA_K : ∀ k, Disjoint (WA k) K)
    (hWA_Z₀ : ∀ k, Disjoint (WA k) Z₀)
    (hGA_ch : ∀ k j, SmoothModelGrope4D.carrier ((GA k).childA j) ⊆ WA k ∧
      SmoothModelGrope4D.carrier ((GA k).childB j) ⊆ WA k)
    {bB : κB → FramedDiskBoundary M K}
    (GB : ∀ l : κB, SmoothModelGrope4D (bB l) (hB + 1))
    (VB : κB → Set M)
    (hVB_open : ∀ l, IsOpen (VB l))
    (hVB_K : ∀ l, Disjoint (VB l) K)
    (hVB_Z₀ : ∀ l, Disjoint (VB l) Z₀)
    (hGB_ch : ∀ l j, SmoothModelGrope4D.carrier ((GB l).childA j) ⊆ VB l ∧
      SmoothModelGrope4D.carrier ((GB l).childB j) ⊆ VB l)
    (hA_pw : Pairwise fun k₁ k₂ =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (GA k₁)) (SmoothModelGrope4D.bodyCarrier (GA k₂)))
    (hB_pw : Pairwise fun l₁ l₂ =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (GB l₁)) (SmoothModelGrope4D.bodyCarrier (GB l₂)))
    (hAB_body : ∀ k l,
      Disjoint (SmoothModelGrope4D.bodyCarrier (GA k)) (SmoothModelGrope4D.bodyCarrier (GB l)))
    (hA_open_A : ∀ k₁ k₂,
      Disjoint (SmoothModelGrope4D.openCapsCarrier (GA k₁)) (SmoothModelGrope4D.bodyCarrier (GA k₂)))
    (hA_open_B : ∀ k l,
      Disjoint (SmoothModelGrope4D.openCapsCarrier (GA k)) (SmoothModelGrope4D.bodyCarrier (GB l)))
    (hB_open_A : ∀ l k,
      Disjoint (SmoothModelGrope4D.openCapsCarrier (GB l)) (SmoothModelGrope4D.bodyCarrier (GA k)))
    (hB_open_B : ∀ l₁ l₂,
      Disjoint (SmoothModelGrope4D.openCapsCarrier (GB l₁)) (SmoothModelGrope4D.bodyCarrier (GB l₂)))
    (hLF_WA : LocallyFinite WA) (hLF_VB : LocallyFinite VB)
    (hLF_stA : LocallyFinite (fun k => (GA k).stage.toThickened.thickening))
    (hLF_stB : LocallyFinite (fun l => (GB l).stage.toThickened.thickening))
    (hFin_hit : ∀ k : κA, {l : κB | (VB l ∩ WA k).Nonempty}.Finite) :
    ∃ (GA' : ∀ k : κA, SmoothModelGrope4D (bA k) (d + 1))
      (GB' : ∀ l : κB, SmoothModelGrope4D (bB l) (hB + 1)),
      (∀ k, (GA' k).stage = (GA k).stage) ∧
      (∀ k, SmoothModelGrope4D.bodyCarrier (GA' k) ⊆ SmoothModelGrope4D.bodyCarrier (GA k)) ∧
      (∀ k j, SmoothModelGrope4D.carrier ((GA' k).childA j) ⊆ WA k ∧
        SmoothModelGrope4D.carrier ((GA' k).childB j) ⊆ WA k) ∧
      (∀ k₁ k₂, Disjoint (SmoothModelGrope4D.openCapsCarrier (GA' k₁))
        (SmoothModelGrope4D.bodyCarrier (GA' k₂))) ∧
      (∀ l, (GB' l).stage = (GB l).stage) ∧
      (∀ l, SmoothModelGrope4D.bodyCarrier (GB' l) = SmoothModelGrope4D.bodyCarrier (GB l)) ∧
      (∀ l j, SmoothModelGrope4D.carrier ((GB' l).childA j) ⊆ step1_oneHop WA (VB l) ∧
        SmoothModelGrope4D.carrier ((GB' l).childB j) ⊆ step1_oneHop WA (VB l)) ∧
      (∀ l₁ l₂, Disjoint (SmoothModelGrope4D.openCapsCarrier (GB' l₁))
        (SmoothModelGrope4D.bodyCarrier (GB' l₂))) ∧
      (∀ k l, Disjoint (SmoothModelGrope4D.carrier (GA' k)) (SmoothModelGrope4D.carrier (GB' l))) := by
  let A := Σ k : κA, P1BStep1B_DepthIdx (m + 1) (d + 1) (GA k)
  let B := Σ l : κB, SmoothModelGrope4D.LeafIdx (GB l)
  have hA_fin : ∀ k, Finite (P1BStep1B_DepthIdx (m + 1) (d + 1) (GA k)) :=
    fun k => p1bStep1B_finite_depthIdx (m + 1) (d + 1) (GA k)
  have hB_fin : ∀ l, Finite (SmoothModelGrope4D.LeafIdx (GB l)) :=
    fun l => SmoothModelGrope4D.finite_leafIdx (GB l)
  have : ∀ k, Countable (P1BStep1B_DepthIdx (m + 1) (d + 1) (GA k)) :=
    fun k => let _ := hA_fin k; inferInstance
  have : ∀ l, Countable (SmoothModelGrope4D.LeafIdx (GB l)) :=
    fun l => let _ := hB_fin l; inferInstance
  let b_G : A → FramedDiskBoundary M K := fun ⟨k, i⟩ => p1bStep1B_depthBdy (m + 1) (d + 1) (GA k) i
  let G_sub : ∀ α : A, SmoothModelGrope4D (b_G α) (m + 1) :=
    fun ⟨k, i⟩ => p1bStep1B_depthSubGrope (m + 1) (d + 1) (GA k) i
  let b_D : B → FramedDiskBoundary M K := fun ⟨l, ℓ⟩ => SmoothModelGrope4D.leafBdy (GB l) ℓ
  let D_cap : ∀ β : B, SmoothCap4D (b_D β) := fun ⟨l, ℓ⟩ => SmoothModelGrope4D.leafCap (GB l) ℓ
  -- Containment of every depth-(d+1) sub-grope inside `WA k` and every leaf cap inside `VB l`.
  have hGsub_sub_WA : ∀ α : A, SmoothModelGrope4D.carrier (G_sub α) ⊆ WA α.1 := fun ⟨k, j, s⟩ => by
    cases s with
    | inl i =>
      exact (p1bStep1B_depthSubGrope_carrier_subset (m + 1) d ((GA k).childA j) i).trans (hGA_ch k j).1
    | inr i =>
      exact (p1bStep1B_depthSubGrope_carrier_subset (m + 1) d ((GA k).childB j) i).trans (hGA_ch k j).2
  have hDcap_sub_VB : ∀ β : B, Set.range (D_cap β).disc.framing ⊆ VB β.1 := fun ⟨l, ℓ⟩ => by
    cases ℓ with
    | inl p =>
      intro y hy
      refine (hGB_ch l p.1).1 (Or.inr ?_)
      rw [SmoothModelGrope4D.capsCarrier_eq_iUnion_leafCap]
      exact mem_iUnion.mpr ⟨p.2, hy⟩
    | inr p =>
      intro y hy
      refine (hGB_ch l p.1).2 (Or.inr ?_)
      rw [SmoothModelGrope4D.capsCarrier_eq_iUnion_leafCap]
      exact mem_iUnion.mpr ⟨p.2, hy⟩
  have hbD_sub_VB : ∀ β : B, Set.range (b_D β).map ⊆ VB β.1 := fun ⟨l, ℓ⟩ => by
    cases ℓ with
    | inl p =>
      exact (SmoothModelGrope4D.leafBdy_subset_bodyCarrier ((GB l).childA p.1) p.2).trans
        (subset_union_left.trans (hGB_ch l p.1).1)
    | inr p =>
      exact (SmoothModelGrope4D.leafBdy_subset_bodyCarrier ((GB l).childB p.1) p.2).trans
        (subset_union_left.trans (hGB_ch l p.1).2)
  have hTruncA_sub : ∀ k,
      p1bStep1B_truncBody (m + 1) (d + 1) (GA k) ⊆ (GA k).stage.toThickened.thickening ∪ WA k :=
    fun k => union_subset
      (union_subset subset_union_left
        ((iUnion_subset fun j =>
          (p1bStep1B_truncBody_subset_bodyCarrier (m + 1) d ((GA k).childA j)).trans
            (subset_union_left.trans (hGA_ch k j).1)).trans subset_union_right))
      ((iUnion_subset fun j =>
        (p1bStep1B_truncBody_subset_bodyCarrier (m + 1) d ((GA k).childB j)).trans
          (subset_union_left.trans (hGA_ch k j).2)).trans subset_union_right)
  have hBodyB_sub : ∀ l,
      SmoothModelGrope4D.bodyCarrier (GB l) ⊆ (GB l).stage.toThickened.thickening ∪ VB l :=
    fun l => union_subset
      (union_subset subset_union_left
        ((iUnion_subset fun j => subset_union_left.trans (hGB_ch l j).1).trans subset_union_right))
      ((iUnion_subset fun j => subset_union_left.trans (hGB_ch l j).2).trans subset_union_right)
  let AllTrA : Set M := ⋃ k : κA, p1bStep1B_truncBody (m + 1) (d + 1) (GA k)
  let AllBdB : Set M := ⋃ l : κB, SmoothModelGrope4D.bodyCarrier (GB l)
  have hAllTrA_cl : IsClosed AllTrA :=
    ((step1_locallyFinite_union_pair hLF_stA hLF_WA).subset hTruncA_sub).isClosed_iUnion
      fun k => (p1bStep1B_isCompact_truncBody (m + 1) (d + 1) (GA k)).isClosed
  have hAllBdB_cl : IsClosed AllBdB :=
    ((step1_locallyFinite_union_pair hLF_stB hLF_VB).subset hBodyB_sub).isClosed_iUnion
      fun l => (step1_isCompact_gropeBody (GB l)).isClosed
  let Z_avoid : Set M := Z₀ ∪ AllTrA ∪ AllBdB
  have hZ_cl : IsClosed Z_avoid := (hZ₀_cl.union hAllTrA_cl).union hAllBdB_cl
  have hLF_A_sig : LocallyFinite (fun α : A => WA α.1) :=
    step1_locallyFinite_sigma_of_finite hLF_WA hA_fin
  have hLF_B_sig : LocallyFinite (fun β : B => VB β.1) :=
    step1_locallyFinite_sigma_of_finite hLF_VB hB_fin
  let AllSubA : Set M := ⋃ α : A, SmoothModelGrope4D.bodyCarrier (G_sub α)
  have hAllSubA_cl : IsClosed AllSubA :=
    (hLF_A_sig.subset fun α => subset_union_left.trans (hGsub_sub_WA α)).isClosed_iUnion
      fun α => (step1_isCompact_gropeBody (G_sub α)).isClosed
  let W_G : A → Set M := fun α => WA α.1 \ Z_avoid
  let V_D : B → Set M := fun β => VB β.1 \ (Z_avoid ∪ AllSubA)
  have hRoomA_sub : ∀ α : A, SmoothModelGrope4D.bodyCarrier (G_sub α) ∪ W_G α ⊆ WA α.1 :=
    fun α => union_subset (subset_union_left.trans (hGsub_sub_WA α)) sdiff_subset
  have hRoomB_sub : ∀ β : B, V_D β ∪ Set.range (b_D β).map ⊆ VB β.1 :=
    fun β => union_subset sdiff_subset (hbD_sub_VB β)
  have hDcap_open_GB : ∀ β : B,
      (D_cap β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        SmoothModelGrope4D.openCapsCarrier (GB β.1) := fun ⟨l, ℓ⟩ y hy => by
    rw [SmoothModelGrope4D.openCapsCarrier_eq_iUnion_leafCap]
    exact mem_iUnion.mpr ⟨ℓ, hy⟩
  have hbD_sub_Z : ∀ β : B, Set.range (b_D β).map ⊆ Z_avoid := fun ⟨l, ℓ⟩ =>
    (SmoothModelGrope4D.leafBdy_subset_bodyCarrier (GB l) ℓ).trans
      ((subset_iUnion (fun l' => SmoothModelGrope4D.bodyCarrier (GB l')) l).trans subset_union_right)
  obtain ⟨Δ, D', -, hΔ_rng, hΔ_Z, hD'_open, hD'_Z, -, hD'_Δ⟩ :=
    step1_multiGrope_contract_and_pushOff orient m hZ_cl G_sub W_G
      (fun α => (hWA_open α.1).sdiff hZ_cl)
      (fun ⟨k, i⟩ y ⟨hyB, hyNb⟩ => by
        have hyW : y ∈ WA k := hGsub_sub_WA ⟨k, i⟩ (Or.inl hyB)
        refine ⟨hyW, ?_⟩
        rintro ((hyZ | hyTr) | hyBd)
        · exact Set.disjoint_left.mp (hWA_Z₀ k) hyW hyZ
        · rcases mem_iUnion.mp hyTr with ⟨k', hyk'⟩
          by_cases hk : k' = k
          · subst hk
            exact hyNb (p1bStep1B_depthSubGrope_inter_truncBody (m + 1) (d + 1) (GA k') i ▸
              ⟨hyB, hyk'⟩)
          · exact Set.disjoint_left.mp (hA_pw hk)
              (p1bStep1B_truncBody_subset_bodyCarrier (m + 1) (d + 1) (GA k') hyk')
              (p1bStep1B_depthSubGrope_body_subset (m + 1) (d + 1) (GA k) i hyB)
        · rcases mem_iUnion.mp hyBd with ⟨l, hyl⟩
          exact Set.disjoint_left.mp (hAB_body k l)
            (p1bStep1B_depthSubGrope_body_subset (m + 1) (d + 1) (GA k) i hyB) hyl)
      (fun ⟨k, i⟩ y hy => by
        have hyW : y ∈ WA k := hGsub_sub_WA ⟨k, i⟩ (step1_grope_openCaps_sub_carrier (G_sub ⟨k, i⟩) hy)
        have hyO : y ∈ SmoothModelGrope4D.openCapsCarrier (GA k) :=
          p1bStep1B_depthSubGrope_openCaps_subset (m + 1) (d + 1) (GA k) i hy
        refine ⟨hyW, ?_⟩
        rintro ((hyZ | hyTr) | hyBd)
        · exact Set.disjoint_left.mp (hWA_Z₀ k) hyW hyZ
        · rcases mem_iUnion.mp hyTr with ⟨k', hyk'⟩
          exact Set.disjoint_left.mp (hA_open_A k k') hyO
            (p1bStep1B_truncBody_subset_bodyCarrier (m + 1) (d + 1) (GA k') hyk')
        · rcases mem_iUnion.mp hyBd with ⟨l, hyl⟩
          exact Set.disjoint_left.mp (hA_open_B k l) hyO hyl)
      (fun α => (hWA_K α.1).mono_left sdiff_subset)
      (fun _ => disjoint_sdiff_self_left)
      (by
        rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hne
        by_cases hk : k₁ = k₂
        · subst hk
          exact p1bStep1B_depthSubGrope_body_pw (m + 1) (d + 1) (GA k₁) fun h => hne (by subst h; rfl)
        · exact (hA_pw hk).mono
            (p1bStep1B_depthSubGrope_body_subset (m + 1) (d + 1) (GA k₁) i₁)
            (p1bStep1B_depthSubGrope_body_subset (m + 1) (d + 1) (GA k₂) i₂))
      (fun ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ => (hA_open_A k₁ k₂).mono
        (p1bStep1B_depthSubGrope_openCaps_subset (m + 1) (d + 1) (GA k₁) i₁)
        (p1bStep1B_depthSubGrope_body_subset (m + 1) (d + 1) (GA k₂) i₂))
      D_cap V_D
      (fun β => (hVB_open β.1).sdiff (hZ_cl.union hAllSubA_cl))
      (fun β y hy => by
        have hyV : y ∈ VB β.1 := hDcap_sub_VB β (image_subset_range _ _ hy)
        have hyO : y ∈ SmoothModelGrope4D.openCapsCarrier (GB β.1) := hDcap_open_GB β hy
        refine ⟨hyV, ?_⟩
        rintro (((hyZ | hyTr) | hyBd) | hySub)
        · exact Set.disjoint_left.mp (hVB_Z₀ β.1) hyV hyZ
        · rcases mem_iUnion.mp hyTr with ⟨k, hyk⟩
          exact Set.disjoint_left.mp (hB_open_A β.1 k) hyO
            (p1bStep1B_truncBody_subset_bodyCarrier (m + 1) (d + 1) (GA k) hyk)
        · rcases mem_iUnion.mp hyBd with ⟨l', hyl'⟩
          exact Set.disjoint_left.mp (hB_open_B β.1 l') hyO hyl'
        · rcases mem_iUnion.mp hySub with ⟨⟨k, i⟩, hyα⟩
          exact Set.disjoint_left.mp (hB_open_A β.1 k) hyO
            (p1bStep1B_depthSubGrope_body_subset (m + 1) (d + 1) (GA k) i hyα))
      (fun β => (hVB_K β.1).mono_left sdiff_subset)
      (fun _ => disjoint_sdiff_self_left.mono_right subset_union_left)
      (fun _ α => disjoint_sdiff_self_left.mono_right
        ((subset_iUnion (fun α' => SmoothModelGrope4D.bodyCarrier (G_sub α')) α).trans
          subset_union_right))
      (fun _ β => disjoint_sdiff_self_left.mono_right (hbD_sub_Z β))
      (fun _ β' => disjoint_sdiff_self_left.mono_right ((hbD_sub_Z β').trans subset_union_left))
      (by
        rintro ⟨l₁, ℓ₁⟩ ⟨l₂, ℓ₂⟩ hne
        by_cases hl : l₁ = l₂
        · subst hl
          exact SmoothModelGrope4D.leafBdy_pairwiseDisjoint (GB l₁) fun h => hne (by subst h; rfl)
        · exact (hB_pw hl).mono
            (SmoothModelGrope4D.leafBdy_subset_bodyCarrier (GB l₁) ℓ₁)
            (SmoothModelGrope4D.leafBdy_subset_bodyCarrier (GB l₂) ℓ₂))
      (fun ⟨l, ℓ⟩ ⟨k, i⟩ => (hAB_body k l).symm.mono
        (SmoothModelGrope4D.leafBdy_subset_bodyCarrier (GB l) ℓ)
        (p1bStep1B_depthSubGrope_body_subset (m + 1) (d + 1) (GA k) i))
      (hLF_A_sig.subset hRoomA_sub)
      (hLF_B_sig.subset hRoomB_sub)
      (fun α => by
        refine ((hFin_hit α.1).biUnion fun l _ =>
          (Set.finite_univ (α := SmoothModelGrope4D.LeafIdx (GB l))).image
            (fun ℓ => (⟨l, ℓ⟩ : B))).subset ?_
        rintro ⟨l, ℓ⟩ ⟨x, hxV, hxR⟩
        exact mem_iUnion₂.mpr ⟨l, ⟨x, hxV.1, hRoomA_sub α hxR⟩, ℓ, trivial, rfl⟩)
  -- Assemble `GA'` via `step1_build_graftTopStage` and `GB'` via `replaceLeaves`.
  have hTrA_sub_Z : ∀ k, p1bStep1B_truncBody (m + 1) (d + 1) (GA k) ⊆ Z_avoid := fun k =>
    (subset_iUnion (fun k' => p1bStep1B_truncBody (m + 1) (d + 1) (GA k')) k).trans
      (subset_union_right.trans subset_union_left)
  have hBdB_sub_Z : ∀ l, SmoothModelGrope4D.bodyCarrier (GB l) ⊆ Z_avoid := fun l =>
    (subset_iUnion (fun l' => SmoothModelGrope4D.bodyCarrier (GB l')) l).trans subset_union_right
  let grA : ∀ k : κA, Step1TopGrafted (m + 1) d (GA k) (fun i => Δ ⟨k, i⟩) := fun k =>
    step1_build_graftTopStage (m + 1) d (GA k) (fun i => Δ ⟨k, i⟩)
      fun i => (hΔ_Z ⟨k, i⟩).mono_right (hTrA_sub_Z k)
  let repB_open : ∀ (l : κB) (ℓ : SmoothModelGrope4D.LeafIdx (GB l)),
      Disjoint ((D' ⟨l, ℓ⟩).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (SmoothModelGrope4D.bodyCarrier (GB l)) :=
    fun l ℓ => (hD'_Z ⟨l, ℓ⟩).mono_right (hBdB_sub_Z l)
  let repB := fun l : κB => SmoothModelGrope4D.replaceLeaves (GB l) (fun ℓ => D' ⟨l, ℓ⟩) (repB_open l)
  have hD'_sub_oneHop : ∀ β : B, Set.range (D' β).disc.framing ⊆ step1_oneHop WA (VB β.1) :=
    fun β y hy => by
      rcases step1_cap_range_subset_open_union_bdy (D' β) hy with hO | hB
      · rcases hD'_open β hO with hV | hU
        · exact Or.inl hV.1
        · rcases mem_iUnion₂.mp hU with ⟨α, ⟨x, hxV, hxR⟩, hyW⟩
          exact Or.inr (mem_iUnion₂.mpr ⟨α.1, ⟨x, hxV.1, hRoomA_sub α hxR⟩, hyW.1⟩)
      · exact Or.inl (hbD_sub_VB β hB)
  refine ⟨fun k => (grA k).grope, fun l => (repB l).1,
    fun k => (grA k).stage_eq,
    fun k => by rw [(grA k).body_eq]; exact p1bStep1B_truncBody_subset_bodyCarrier (m + 1) (d + 1) (GA k),
    fun k j =>
      let hpair := (grA k).child_sub (WA k) (fun j' => (hGA_ch k j').1) (fun j' => (hGA_ch k j').2)
        (fun i => (hΔ_rng ⟨k, i⟩).trans (hRoomA_sub ⟨k, i⟩))
      ⟨hpair.1 j, hpair.2 j⟩,
    fun k₁ k₂ => by
      rw [(grA k₁).openCaps_eq, (grA k₂).body_eq]
      exact disjoint_iUnion_left.mpr fun i => (hΔ_Z ⟨k₁, i⟩).mono_right (hTrA_sub_Z k₂),
    fun _ => rfl,
    fun l => (repB l).2.1,
    fun l j =>
      let hpair := step1_replaceLeaves_top_child_sub (GB l) (fun ℓ => D' ⟨l, ℓ⟩) (repB_open l)
        (step1_oneHop WA (VB l))
        (fun j' => (hGB_ch l j').1.trans (step1_subset_oneHop WA (VB l)))
        (fun j' => (hGB_ch l j').2.trans (step1_subset_oneHop WA (VB l)))
        (fun ℓ => hD'_sub_oneHop ⟨l, ℓ⟩)
      ⟨hpair.1 j, hpair.2 j⟩,
    fun l₁ l₂ => by
      rw [(repB l₁).2.2.2, (repB l₂).2.1]
      exact disjoint_iUnion_left.mpr fun ℓ => (hD'_Z ⟨l₁, ℓ⟩).mono_right (hBdB_sub_Z l₂),
    fun k l => ?_⟩
  -- 100% carrier disjointness between `(grA k).grope` and `(repB l).1`!
  have hBB : Disjoint (SmoothModelGrope4D.bodyCarrier (grA k).grope)
      (SmoothModelGrope4D.bodyCarrier (repB l).1) := by
    rw [(grA k).body_eq, (repB l).2.1]
    exact (hAB_body k l).mono_left (p1bStep1B_truncBody_subset_bodyCarrier (m + 1) (d + 1) (GA k))
  have hCB : Disjoint (SmoothModelGrope4D.capsCarrier (grA k).grope)
      (SmoothModelGrope4D.bodyCarrier (repB l).1) := by
    refine Disjoint.mono_left (p1bStep1B_capsCarrier_subset_open_union_body (grA k).grope)
      (Disjoint.union_left ?_ hBB)
    rw [(grA k).openCaps_eq, (repB l).2.1]
    exact disjoint_iUnion_left.mpr fun i => (hΔ_Z ⟨k, i⟩).mono_right (hBdB_sub_Z l)
  have hBC : Disjoint (SmoothModelGrope4D.bodyCarrier (grA k).grope)
      (SmoothModelGrope4D.capsCarrier (repB l).1) := by
    refine Disjoint.mono_right (p1bStep1B_capsCarrier_subset_open_union_body (repB l).1)
      (Disjoint.union_right ?_ hBB)
    rw [(grA k).body_eq, (repB l).2.2.2]
    exact disjoint_iUnion_right.mpr fun ℓ => (hD'_Z ⟨l, ℓ⟩).symm.mono_left (hTrA_sub_Z k)
  have hCC : Disjoint (SmoothModelGrope4D.capsCarrier (grA k).grope)
      (SmoothModelGrope4D.capsCarrier (repB l).1) := by
    rw [(grA k).caps_eq, (repB l).2.2.1]
    exact disjoint_iUnion_left.mpr fun i =>
      disjoint_iUnion_right.mpr fun ℓ => (hD'_Δ ⟨l, ℓ⟩ ⟨k, i⟩).symm
  exact Disjoint.union_left (Disjoint.union_right hBB hBC) (Disjoint.union_right hCB hCC)

/-- Finite sequential separation on `Fin n` inside a single open room `Room`. -/
private theorem step1_fin_seq_contract_separate
    (orient : SmoothOrientation4D M) {K : Set M} (m d : ℕ) :
    ∀ (n : ℕ) {Z₀ Room : Set M},
      IsClosed Z₀ → IsOpen Room → Disjoint Room K → Disjoint Room Z₀ →
      ∀ {b : Fin n → FramedDiskBoundary M K}
        (G : ∀ i : Fin n, SmoothModelGrope4D (b i) ((m + 1) + (d + 1))),
        (∀ i j, SmoothModelGrope4D.carrier ((G i).childA j) ⊆ Room ∧
          SmoothModelGrope4D.carrier ((G i).childB j) ⊆ Room) →
        (Pairwise fun i₁ i₂ =>
          Disjoint (SmoothModelGrope4D.bodyCarrier (G i₁)) (SmoothModelGrope4D.bodyCarrier (G i₂))) →
        (∀ i₁ i₂,
          Disjoint (SmoothModelGrope4D.openCapsCarrier (G i₁)) (SmoothModelGrope4D.bodyCarrier (G i₂))) →
        ∃ G' : ∀ i : Fin n, SmoothModelGrope4D (b i) (d + 1),
          (∀ i, (G' i).stage = (G i).stage) ∧
          (∀ i j, SmoothModelGrope4D.carrier ((G' i).childA j) ⊆ Room ∧
            SmoothModelGrope4D.carrier ((G' i).childB j) ⊆ Room) ∧
          (Pairwise fun i₁ i₂ =>
            Disjoint (SmoothModelGrope4D.carrier (G' i₁)) (SmoothModelGrope4D.carrier (G' i₂)))
  | 0, _, _, _, _, _, _, _, _, _, _, _ =>
      ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, Z₀, Room, hZ₀_cl, hR_open, hR_K, hR_Z₀, b, G, hG_ch, hG_pw, hG_open => by
      have honeHop_sub : step1_oneHop (fun _ : PUnit => Room) Room ⊆ Room := by
        rintro y (h | h)
        · exact h
        · rcases mem_iUnion₂.mp h with ⟨_, _, h⟩; exact h
      obtain ⟨GA', GB', hA_st, -, hA_ch, -, hB_st, hB_bd, hB_ch, hB_open, hAB_disj⟩ :=
        step1_partition_contract_and_pushOff orient hZ₀_cl m d ((m + 1) + d)
          (κA := PUnit) (κB := Fin n)
          (bA := fun _ => b 0) (fun _ => G 0) (fun _ => Room)
          (fun _ => hR_open) (fun _ => hR_K) (fun _ => hR_Z₀) (fun _ => hG_ch 0)
          (bB := fun j => b j.succ) (fun j => G j.succ) (fun _ => Room)
          (fun _ => hR_open) (fun _ => hR_K) (fun _ => hR_Z₀) (fun j => hG_ch j.succ)
          (fun u v h => by cases u; cases v; exact (h rfl).elim)
          (fun j₁ j₂ h => hG_pw (Fin.succ_injective n |>.ne h))
          (fun _ j => hG_pw (Fin.succ_ne_zero j).symm)
          (fun _ _ => hG_open 0 0)
          (fun _ j => hG_open 0 j.succ)
          (fun j _ => hG_open j.succ 0)
          (fun j₁ j₂ => hG_open j₁.succ j₂.succ)
          (locallyFinite_of_finite _) (locallyFinite_of_finite _)
          (locallyFinite_of_finite _) (locallyFinite_of_finite _)
          (fun _ => Set.toFinite _)
      let G0' : SmoothModelGrope4D (b 0) (d + 1) := GA' PUnit.unit
      have hG0'_cl : IsClosed (SmoothModelGrope4D.carrier G0') :=
        (step1_isCompact_gropeCarrier G0').isClosed
      let Room' : Set M := Room \ SmoothModelGrope4D.carrier G0'
      let Z₀' : Set M := Z₀ ∪ SmoothModelGrope4D.carrier G0'
      obtain ⟨GB'', hB''_st, hB''_ch, hB''_pw⟩ :=
        step1_fin_seq_contract_separate orient m d n
          (hZ₀_cl.union hG0'_cl) (hR_open.sdiff hG0'_cl)
          (hR_K.mono_left sdiff_subset)
          (Disjoint.union_right (hR_Z₀.mono_left sdiff_subset) disjoint_sdiff_self_left)
          GB'
          (fun j l =>
            ⟨fun y hy => ⟨honeHop_sub ((hB_ch j l).1 hy),
                Set.disjoint_right.mp (hAB_disj PUnit.unit j)
                  ((step1_grope_child_carrier_sub_carrier (GB' j) l).1 hy)⟩,
             fun y hy => ⟨honeHop_sub ((hB_ch j l).2 hy),
                Set.disjoint_right.mp (hAB_disj PUnit.unit j)
                  ((step1_grope_child_carrier_sub_carrier (GB' j) l).2 hy)⟩⟩)
          (fun j₁ j₂ h =>
            (hG_pw (Fin.succ_injective n |>.ne h)).mono (hB_bd j₁).subset (hB_bd j₂).subset)
          hB_open
      have h0_disj_j : ∀ j : Fin n,
          Disjoint (SmoothModelGrope4D.carrier G0') (SmoothModelGrope4D.carrier (GB'' j)) := by
        intro j
        rw [Set.disjoint_right]
        rintro y (((hyS | hyBA) | hyBB) | (hyCA | hyCB))
        · have hyS' : y ∈ (GB' j).stage.toThickened.thickening := by
            rw [← hB''_st j]; exact hyS
          exact Set.disjoint_right.mp (hAB_disj PUnit.unit j)
            (Or.inl (Or.inl (Or.inl hyS')))
        · rcases mem_iUnion.mp hyBA with ⟨l, hl⟩; exact ((hB''_ch j l).1 (Or.inl hl)).2
        · rcases mem_iUnion.mp hyBB with ⟨l, hl⟩; exact ((hB''_ch j l).2 (Or.inl hl)).2
        · rcases mem_iUnion.mp hyCA with ⟨l, hl⟩; exact ((hB''_ch j l).1 (Or.inr hl)).2
        · rcases mem_iUnion.mp hyCB with ⟨l, hl⟩; exact ((hB''_ch j l).2 (Or.inr hl)).2
      let G' : ∀ i : Fin (n + 1), SmoothModelGrope4D (b i) (d + 1) :=
        Fin.cases (motive := fun i => SmoothModelGrope4D (b i) (d + 1)) G0' GB''
      refine ⟨G', ?_, ?_, ?_⟩
      · intro i; refine Fin.cases ?_ (fun j => ?_) i
        · exact hA_st PUnit.unit
        · exact (hB''_st j).trans (hB_st j)
      · intro i; refine Fin.cases ?_ (fun j => ?_) i
        · exact hA_ch PUnit.unit
        · intro l; exact ⟨(hB''_ch j l).1.trans sdiff_subset, (hB''_ch j l).2.trans sdiff_subset⟩
      · intro i₁ i₂ hne
        refine Fin.cases (fun h => ?_) (fun j₁ h => ?_) i₁ hne
        · refine Fin.cases (fun h0 => (h0 rfl).elim) (fun j₂ _ => h0_disj_j j₂) i₂ h
        · refine Fin.cases (fun _ => (h0_disj_j j₁).symm)
            (fun j₂ h12 => hB''_pw (fun heq => h12 (congrArg Fin.succ heq))) i₂ h

private def step1_transportGrope {K : Set M} {h : ℕ} {b₁ b₂ : FramedDiskBoundary M K}
    (heq : b₁ = b₂) (G : SmoothModelGrope4D b₁ h) : SmoothModelGrope4D b₂ h :=
  heq ▸ G

private lemma step1_transportGrope_stage {K : Set M} {h : ℕ} {b₁ b₂ : FramedDiskBoundary M K}
    (heq : b₁ = b₂) (G : SmoothModelGrope4D b₁ (h + 1))
    {S : SmoothModelSurfaceStage4D b₂} (hs : G.stage = heq.symm ▸ S) :
    (step1_transportGrope heq G).stage = S := by
  subst heq; exact hs

private lemma step1_transportGrope_carrier {K : Set M} {h : ℕ} {b₁ b₂ : FramedDiskBoundary M K}
    (heq : b₁ = b₂) (G : SmoothModelGrope4D b₁ h) :
    SmoothModelGrope4D.carrier (step1_transportGrope heq G) = SmoothModelGrope4D.carrier G := by
  subst heq; rfl

private lemma step1_transportGrope_child_sub {K : Set M} {h : ℕ} {b₁ b₂ : FramedDiskBoundary M K}
    (heq : b₁ = b₂) (G : SmoothModelGrope4D b₁ (h + 1)) {S : Set M}
    (hsub : ∀ j, SmoothModelGrope4D.carrier (G.childA j) ⊆ S ∧
      SmoothModelGrope4D.carrier (G.childB j) ⊆ S) :
    ∀ j, SmoothModelGrope4D.carrier ((step1_transportGrope heq G).childA j) ⊆ S ∧
      SmoothModelGrope4D.carrier ((step1_transportGrope heq G).childB j) ⊆ S := by
  subst heq; exact hsub

/-- Finite sequential separation indexed by any `[Finite α]`. -/
theorem step1_finite_seq_contract_separate
    (orient : SmoothOrientation4D M) {K : Set M} (m d : ℕ)
    {α : Type} (hα : Finite α) {Z₀ Room : Set M}
    (hZ₀_cl : IsClosed Z₀) (hR_open : IsOpen Room)
    (hR_K : Disjoint Room K) (hR_Z₀ : Disjoint Room Z₀)
    {b : α → FramedDiskBoundary M K}
    (G : ∀ a : α, SmoothModelGrope4D (b a) ((m + 1) + (d + 1)))
    (hG_ch : ∀ a j, SmoothModelGrope4D.carrier ((G a).childA j) ⊆ Room ∧
      SmoothModelGrope4D.carrier ((G a).childB j) ⊆ Room)
    (hG_pw : Pairwise fun a₁ a₂ =>
      Disjoint (SmoothModelGrope4D.bodyCarrier (G a₁)) (SmoothModelGrope4D.bodyCarrier (G a₂)))
    (hG_open : ∀ a₁ a₂,
      Disjoint (SmoothModelGrope4D.openCapsCarrier (G a₁)) (SmoothModelGrope4D.bodyCarrier (G a₂))) :
    ∃ G' : ∀ a : α, SmoothModelGrope4D (b a) (d + 1),
      (∀ a, (G' a).stage = (G a).stage) ∧
      (∀ a j, SmoothModelGrope4D.carrier ((G' a).childA j) ⊆ Room ∧
        SmoothModelGrope4D.carrier ((G' a).childB j) ⊆ Room) ∧
      (Pairwise fun a₁ a₂ =>
        Disjoint (SmoothModelGrope4D.carrier (G' a₁)) (SmoothModelGrope4D.carrier (G' a₂))) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  obtain ⟨Gf, hst, hch, hpw⟩ :=
    step1_fin_seq_contract_separate orient m d (Fintype.card α) hZ₀_cl hR_open hR_K hR_Z₀
      (b := fun i => b (e.symm i)) (fun i => G (e.symm i))
      (fun i => hG_ch (e.symm i))
      (fun i₁ i₂ h => hG_pw (e.symm.injective.ne h))
      (fun i₁ i₂ => hG_open (e.symm i₁) (e.symm i₂))
  let G' : ∀ a : α, SmoothModelGrope4D (b a) (d + 1) :=
    fun a => step1_transportGrope (congrArg b (e.symm_apply_apply a)) (Gf (e a))
  refine ⟨G', fun a => ?_, fun a => step1_transportGrope_child_sub _ _ (hch (e a)), fun a₁ a₂ hne => ?_⟩
  · have heq : e.symm (e a) = a := e.symm_apply_apply a
    refine step1_transportGrope_stage (congrArg b heq) (Gf (e a)) ((hst (e a)).trans ?_)
    generalize h : e.symm (e a) = a' at heq ⊢
    subst heq; rfl
  · dsimp only [G']
    rw [step1_transportGrope_carrier, step1_transportGrope_carrier]
    exact hpw (e.injective.ne hne)

end PolymorphicSep


lemma step1_stage1_anchor
    {ε : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    (D : P1BDirectPreparedData ε P OG) (k : OG.κ) :
    ∃ x : M, x ∈ step1BaseRoom D k := by
  let S := (D.G_W k).stage1
  let j₀ : Fin S.toThickened.genus := ⟨0, S.genus_pos⟩
  let p₀ : attachingRegion :=
    ⟨(⟨torusBaseE0, mem_closedBall_zero_iff.mpr (by rw [norm_torusBaseE0])⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
  let x := (S.toThickened.basisA j₀).map p₀
  refine ⟨x, step1_stage1_sdiff_bdy_sub_baseRoom D k
    ⟨S.toThickened.basisA_subset j₀ ⟨p₀, rfl⟩, ?_⟩⟩
  exact Set.disjoint_left.mp (step1_torus_disjoint_bdy S j₀)
    (S.basisA_subset_bdry j₀ ⟨p₀, rfl⟩).1

lemma step1_carrier_sdiff_of_stage_and_children
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {h : ℕ} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b (h + 1)) {R : Set M}
    (hS : G.stage.toThickened.thickening \ Set.range b.map ⊆ R)
    (hch : ∀ j, SmoothModelGrope4D.carrier (G.childA j) ⊆ R ∧
      SmoothModelGrope4D.carrier (G.childB j) ⊆ R) :
    SmoothModelGrope4D.carrier G \ Set.range b.map ⊆ R := by
  rintro y ⟨((hyS | hyBA) | hyBB) | (hyCA | hyCB), hynb⟩
  · exact hS ⟨hyS, hynb⟩
  · rcases mem_iUnion.mp hyBA with ⟨j, hj⟩; exact (hch j).1 (Or.inl hj)
  · rcases mem_iUnion.mp hyBB with ⟨j, hj⟩; exact (hch j).2 (Or.inl hj)
  · rcases mem_iUnion.mp hyCA with ⟨j, hj⟩; exact (hch j).1 (Or.inr hj)
  · rcases mem_iUnion.mp hyCB with ⟨j, hj⟩; exact (hch j).2 (Or.inr hj)

lemma step1_carrier_disj_of_sdiff_disj
    {M : Type} {C₁ C₂ B₁ B₂ Ext : Set M}
    (hB₁ : B₁ ⊆ Ext) (hB₂ : B₂ ⊆ Ext) (hB_disj : Disjoint B₁ B₂)
    (hS₁ : C₁ \ B₁ ⊆ Extᶜ) (hS₂ : C₂ \ B₂ ⊆ Extᶜ)
    (hS_disj : Disjoint (C₁ \ B₁) (C₂ \ B₂)) :
    Disjoint C₁ C₂ := by
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  by_cases hb1 : y ∈ B₁
  · by_cases hb2 : y ∈ B₂
    · exact Set.disjoint_left.mp hB_disj hb1 hb2
    · exact hS₂ ⟨hy₂, hb2⟩ (hB₁ hb1)
  · by_cases hb2 : y ∈ B₂
    · exact hS₁ ⟨hy₁, hb1⟩ (hB₂ hb2)
    · exact Set.disjoint_left.mp hS_disj ⟨hy₁, hb1⟩ ⟨hy₂, hb2⟩

end Poincare4DModern.Core
