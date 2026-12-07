import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Sub1Init4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_SymPushOff_Grope4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_SymSeqContract4D

/-!
# Pillar 1B Direct Step 1A Helper (01): Single-Step Controlled Contraction Engines & Adaptive Radial Slabs
(`OAI_SwarmP1BDirect_Step1A_IterRaise_01_SingleStep4D`)

Provides the unconditional top-stage grafting utilities, adaptive `5 * δ` radial slab partition,
and finite-slab single-step controlled contraction engines powering `Step1A_Sub6_ShellSep9To7`
(`9 → 7` room separation and `P1BDirectHeight7PreData` packaging in `02_Raise2To7AndRooms4D`):

1. **Section 1 — Local Finiteness, Carrier Decomposition & Top-Stage Grafting**:
   - `step1AIter_locallyFinite_union`, `step1AIter_locallyFinite_sigma_finite`,
   - `step1AIter_gropeCarrier_eq_stage_union_children`, `step1AIter_depthSub_sub_child`,
     `step1AIter_leafCap_sub_child`,
   - `Step1AIterGraftTop` & `step1AIter_graftTop` (built on compiled `p1bStep1B_exists_graftCaps`,
     preserving `stage := G.stage` literally and exposing child carriers for `dual_higher_clear`).
2. **Section 2 — Adaptive `5 * δ` Radial Slab Partition (`chainControlRadius δ_out 16`)**:
   - Adaptive unbounded strictly monotone knots `step1AIter_slabPt δ n` (`t (n+1) = t n + 5 * δ (t n)`),
   - `step1AIter_slabIdx`, 0-hop/1-hop interval bounds (`±(69/64) δ`, `±(140/64) δ`),
   - `step1AIter_slab_disj_ge2` (non-adjacent 1-hop slabs `a + 2 ≤ b` are pairwise disjoint),
   - `step1AIter_slab_hasControlDiameter` (every 1-hop slab satisfies `HasControlDiameter r δ_out`),
   - `step1AIter_slab_finite` (each slab is finite via `P.proper_r`),
   - `step1AIter_slab_locallyFinite` (1-hop slab room families are `LocallyFinite`).
3. **Section 3 — Unconditional Finite-Slab Single-Step Contraction Engines**:
   - `step1AIter_finiteSlab_dropOne_asym`: contracts a finite slab of height-`(d + 2)` gropes to
     height-`(d + 1)` inside `U_slab \ Z_ext` via compiled `asymmetricContractSurfaceStageA`,
     preserving `stage`, `body_pw`, `openCaps_disj_body`, and `Z_ext`-clearance.
   - `step1AIter_finiteSlab_contractOne_pw`: contracts a finite slab of height-`(d + 2)` gropes to
     height-`(d + 1)` inside `U_slab \ Z_ext` via compiled `p1bStep3_symContract_seq_pushOff_4d`
     (`m = 0`), producing **pairwise full-carrier-disjoint** gropes preserving `stage` and `Z_ext`-clearance.

Zero `sorry`, strictly standard Lean foundational axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

/-! ## Section 1 — Local Finiteness, Carrier Decomposition & Top-Stage Grafting -/

section HelpersAndGrafting

lemma step1AIter_locallyFinite_union {X ι : Type*} [TopologicalSpace X] {A B : ι → Set X}
    (hA : LocallyFinite A) (hB : LocallyFinite B) :
    LocallyFinite (fun i => A i ∪ B i) := by
  intro x
  obtain ⟨U₁, hU₁, hF₁⟩ := hA x
  obtain ⟨U₂, hU₂, hF₂⟩ := hB x
  refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, (hF₁.union hF₂).subset ?_⟩
  rintro i ⟨y, hyA | hyB, hyU₁, hyU₂⟩
  · exact Or.inl ⟨y, hyA, hyU₁⟩
  · exact Or.inr ⟨y, hyB, hyU₂⟩

lemma step1AIter_locallyFinite_sigma_finite {X α : Type*} [TopologicalSpace X]
    {β : α → Type*} (hFin : ∀ a, Finite (β a))
    {W : α → Set X} (hW : LocallyFinite W)
    {F : (Σ a, β a) → Set X} (hsub : ∀ p, F p ⊆ W p.1) :
    LocallyFinite F := by
  intro x
  obtain ⟨U, hU, hF⟩ := hW x
  refine ⟨U, hU, (hF.biUnion fun a _ =>
      (Set.finite_univ (α := β a)).image (fun b => (⟨a, b⟩ : Σ a, β a))).subset ?_⟩
  rintro ⟨a, b⟩ ⟨y, hyF, hyU⟩
  exact mem_iUnion₂.mpr ⟨a, ⟨y, hsub ⟨a, b⟩ hyF, hyU⟩, b, mem_univ _, rfl⟩

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

lemma step1AIter_gropeCarrier_eq_stage_union_children
    {K : Set M} {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b (h + 1)) :
    SmoothModelGrope4D.carrier G =
      G.stage.toThickened.thickening ∪
        (⋃ j, SmoothModelGrope4D.carrier (G.childA j)) ∪
        (⋃ j, SmoothModelGrope4D.carrier (G.childB j)) := by
  ext y
  change ((y ∈ G.stage.toThickened.thickening ∨
      y ∈ ⋃ j, SmoothModelGrope4D.bodyCarrier (G.childA j)) ∨
      y ∈ ⋃ j, SmoothModelGrope4D.bodyCarrier (G.childB j)) ∨
      (y ∈ ⋃ j, SmoothModelGrope4D.capsCarrier (G.childA j) ∨
      y ∈ ⋃ j, SmoothModelGrope4D.capsCarrier (G.childB j)) ↔
    (y ∈ G.stage.toThickened.thickening ∨
      y ∈ ⋃ j, SmoothModelGrope4D.bodyCarrier (G.childA j) ∪ SmoothModelGrope4D.capsCarrier (G.childA j)) ∨
      y ∈ ⋃ j, SmoothModelGrope4D.bodyCarrier (G.childB j) ∪ SmoothModelGrope4D.capsCarrier (G.childB j)
  simp only [mem_iUnion, mem_union, exists_or]; tauto

lemma step1AIter_depthSub_sub_child {K : Set M} (m d : ℕ) {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b (m + (d + 1))) (i : P1BStep1B_DepthIdx m (d + 1) G) :
    ∃ j : Fin G.stage.toThickened.genus,
      SmoothModelGrope4D.carrier (p1bStep1B_depthSubGrope m (d + 1) G i) ⊆
        SmoothModelGrope4D.carrier (G.childA j) ∪ SmoothModelGrope4D.carrier (G.childB j) := by
  rcases i with ⟨j, i' | i'⟩
  · exact ⟨j, (p1bStep1B_depthSubGrope_carrier_subset m d (G.childA j) i').trans subset_union_left⟩
  · exact ⟨j, (p1bStep1B_depthSubGrope_carrier_subset m d (G.childB j) i').trans subset_union_right⟩

lemma step1AIter_leafCap_sub_child {K : Set M} {h : ℕ} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b (h + 1)) (ℓ : SmoothModelGrope4D.LeafIdx G) :
    ∃ j : Fin G.stage.toThickened.genus,
      Set.range (SmoothModelGrope4D.leafCap G ℓ).disc.framing ⊆
        SmoothModelGrope4D.carrier (G.childA j) ∪ SmoothModelGrope4D.carrier (G.childB j) := by
  rcases ℓ with ⟨j, l⟩ | ⟨j, l⟩
  · refine ⟨j, fun y hy => Or.inl (Or.inr ?_)⟩
    rw [SmoothModelGrope4D.capsCarrier_eq_iUnion_leafCap (G.childA j)]
    exact mem_iUnion.mpr ⟨l, hy⟩
  · refine ⟨j, fun y hy => Or.inr (Or.inr ?_)⟩
    rw [SmoothModelGrope4D.capsCarrier_eq_iUnion_leafCap (G.childB j)]
    exact mem_iUnion.mpr ⟨l, hy⟩

/-- Top-stage grafted grope preserving `stage := G.stage` literally and exposing child carriers,
built directly on compiled `p1bStep1B_exists_graftCaps`. -/
structure Step1AIterGraftTop {K : Set M} (m d : ℕ) {b : FramedDiskBoundary M K}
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
  childA_carrier_sub : ∀ j : Fin grope.stage.toThickened.genus,
    ∃ j' : Fin G.stage.toThickened.genus,
      SmoothModelGrope4D.carrier (grope.childA j) ⊆
        p1bStep1B_truncBody m d (G.childA j') ∪
          ⋃ i : P1BStep1B_DepthIdx m d (G.childA j'), Set.range (C ⟨j', Sum.inl i⟩).disc.framing
  childB_carrier_sub : ∀ j : Fin grope.stage.toThickened.genus,
    ∃ j' : Fin G.stage.toThickened.genus,
      SmoothModelGrope4D.carrier (grope.childB j) ⊆
        p1bStep1B_truncBody m d (G.childB j') ∪
          ⋃ i : P1BStep1B_DepthIdx m d (G.childB j'), Set.range (C ⟨j', Sum.inr i⟩).disc.framing

/-- Unconditional constructor for `Step1AIterGraftTop` using compiled `p1bStep1B_exists_graftCaps`. -/
def step1AIter_graftTop {K : Set M} (m d : ℕ) {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b (m + (d + 1)))
    (C : ∀ i : P1BStep1B_DepthIdx m (d + 1) G, SmoothCap4D (p1bStep1B_depthBdy m (d + 1) G i))
    (hOpen : ∀ i : P1BStep1B_DepthIdx m (d + 1) G,
      Disjoint ((C i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (p1bStep1B_truncBody m (d + 1) G)) :
    Step1AIterGraftTop m d G C :=
  let recA : ∀ j : Fin G.stage.toThickened.genus,
      P1BStep1B_GraftedGrope m d (G.childA j) (fun i => C ⟨j, Sum.inl i⟩) := fun j =>
    Classical.choice (p1bStep1B_exists_graftCaps m d (G.childA j) (fun i => C ⟨j, Sum.inl i⟩) fun i =>
      (hOpen ⟨j, Sum.inl i⟩).mono_right
        ((subset_iUnion (fun l => p1bStep1B_truncBody m d (G.childA l)) j).trans
          (subset_union_right.trans subset_union_left)))
  let recB : ∀ j : Fin G.stage.toThickened.genus,
      P1BStep1B_GraftedGrope m d (G.childB j) (fun i => C ⟨j, Sum.inr i⟩) := fun j =>
    Classical.choice (p1bStep1B_exists_graftCaps m d (G.childB j) (fun i => C ⟨j, Sum.inr i⟩) fun i =>
      (hOpen ⟨j, Sum.inr i⟩).mono_right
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
        cases x <;> cases y <;> simp only [Sum.elim_inl, Sum.elim_inr] at h0 ⊢ <;>
          (first
            | (change Disjoint (SmoothModelGrope4D.bodyCarrier (recA _).grope) (SmoothModelGrope4D.bodyCarrier (recA _).grope)
               rw [(recA _).body_eq, (recA _).body_eq])
            | (change Disjoint (SmoothModelGrope4D.bodyCarrier (recA _).grope) (SmoothModelGrope4D.bodyCarrier (recB _).grope)
               rw [(recA _).body_eq, (recB _).body_eq])
            | (change Disjoint (SmoothModelGrope4D.bodyCarrier (recB _).grope) (SmoothModelGrope4D.bodyCarrier (recA _).grope)
               rw [(recB _).body_eq, (recA _).body_eq])
            | (change Disjoint (SmoothModelGrope4D.bodyCarrier (recB _).grope) (SmoothModelGrope4D.bodyCarrier (recB _).grope)
               rw [(recB _).body_eq, (recB _).body_eq])) <;>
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
      ext y; simp only [mem_union, mem_iUnion]
      exact ⟨by rintro (⟨j, i, h⟩ | ⟨j, i, h⟩); exacts [⟨⟨j, .inl i⟩, h⟩, ⟨⟨j, .inr i⟩, h⟩],
        by rintro ⟨⟨j, i | i⟩, h⟩; exacts [Or.inl ⟨j, i, h⟩, Or.inr ⟨j, i, h⟩]⟩
    openCaps_eq := by
      change (⋃ j, SmoothModelGrope4D.openCapsCarrier (recA j).grope) ∪
        (⋃ j, SmoothModelGrope4D.openCapsCarrier (recB j).grope) = _
      simp only [fun j => (recA j).openCaps_eq, fun j => (recB j).openCaps_eq]
      ext y; simp only [mem_union, mem_iUnion]
      exact ⟨by rintro (⟨j, i, h⟩ | ⟨j, i, h⟩); exacts [⟨⟨j, .inl i⟩, h⟩, ⟨⟨j, .inr i⟩, h⟩],
        by rintro ⟨⟨j, i | i⟩, h⟩; exacts [Or.inl ⟨j, i, h⟩, Or.inr ⟨j, i, h⟩]⟩
    childA_carrier_sub := fun j => ⟨j, by
      change SmoothModelGrope4D.bodyCarrier (recA j).grope ∪ SmoothModelGrope4D.capsCarrier (recA j).grope ⊆ _
      rw [(recA j).body_eq, (recA j).caps_eq]⟩
    childB_carrier_sub := fun j => ⟨j, by
      change SmoothModelGrope4D.bodyCarrier (recB j).grope ∪ SmoothModelGrope4D.capsCarrier (recB j).grope ⊆ _
      rw [(recB j).body_eq, (recB j).caps_eq]⟩ }

end HelpersAndGrafting

/-! ## Section 2 — Adaptive `5 * δ` Radial Slab Partition (`chainControlRadius δ_out 16`) -/

section AdaptiveRadialSlabs

/-- Adaptive radial slab knots `t 0 = 0`, `t (n + 1) = t n + 5 * δ (t n)`. -/
def step1AIter_slabPt (δ : ControlRadius) : ℕ → HalfLine
  | 0 => ⟨0, le_rfl⟩
  | n + 1 =>
      let prev := step1AIter_slabPt δ n
      ⟨prev.1 + 5 * δ prev, by linarith only [prev.2, δ.pos prev]⟩

lemma step1AIter_slabPt_succ (δ : ControlRadius) (n : ℕ) :
    (step1AIter_slabPt δ (n + 1)).1 =
      (step1AIter_slabPt δ n).1 + 5 * δ (step1AIter_slabPt δ n) := rfl

lemma step1AIter_slabPt_strictMono (δ : ControlRadius) :
    StrictMono (fun n => (step1AIter_slabPt δ n).1) :=
  strictMono_nat_of_lt_succ fun n => by
    rw [step1AIter_slabPt_succ]
    linarith only [δ.pos (step1AIter_slabPt δ n)]

lemma step1AIter_slabPt_unbounded (δ : ControlRadius) (R : ℝ) :
    ∃ n : ℕ, R < (step1AIter_slabPt δ n).1 := by
  by_contra h
  push Not at h
  let M_bd : ℝ := max R 0
  let K_hl : Set HalfLine := {z : HalfLine | z.1 ≤ M_bd}
  have hK_cpt : IsCompact K_hl := by
    have heq : K_hl = Subtype.val ⁻¹' Set.Icc (0 : ℝ) M_bd := by
      ext z; simp [K_hl, z.2]
    rw [heq]
    exact (Topology.IsClosedEmbedding.subtypeVal isClosed_Ici).isCompact_preimage isCompact_Icc
  have hK_ne : K_hl.Nonempty := ⟨⟨0, le_rfl⟩, le_max_right R 0⟩
  obtain ⟨z₀, _, hz₀_min⟩ := hK_cpt.exists_isMinOn hK_ne δ.continuous_toFun.continuousOn
  have hm_pos : 0 < δ z₀ := δ.pos z₀
  have hgrow : ∀ n : ℕ, (n : ℝ) * (5 * δ z₀) ≤ (step1AIter_slabPt δ n).1 := by
    intro n
    induction n with
    | zero => simp [step1AIter_slabPt]
    | succ k ih =>
      have hk_mem : step1AIter_slabPt δ k ∈ K_hl := (h k).trans (le_max_left R 0)
      have hmin : δ z₀ ≤ δ (step1AIter_slabPt δ k) := hz₀_min hk_mem
      rw [step1AIter_slabPt_succ, Nat.cast_succ]
      nlinarith only [ih, hmin]
  obtain ⟨N, hN⟩ := exists_nat_gt (R / (5 * δ z₀))
  have h5 : 0 < 5 * δ z₀ := by linarith only [hm_pos]
  have hR_lt : R < (N : ℝ) * (5 * δ z₀) := by rwa [div_lt_iff₀ h5] at hN
  linarith only [hR_lt, hgrow N, h N]

/-- `1/64`-Lipschitz constant of `δ := chainControlRadius δ_out 16 _`. -/
lemma step1AIter_delta16_lip (δ_out : ControlRadius) (x y : HalfLine) :
    let δ := chainControlRadius δ_out 16 (by omega)
    |δ x - δ y| ≤ (1 / 64 : ℝ) * |x.1 - y.1| := by
  have h := chainControlRadius_lipschitz δ_out (N := 16) (by omega) x y
  rw [Subtype.dist_eq, Real.dist_eq] at h
  have hc : (1 / (4 * ((16 : ℕ) : ℝ)) : ℝ) = 1 / 64 := by norm_num
  rwa [hc] at h

lemma step1AIter_delta16_le_div64 (δ_out : ControlRadius) (x : HalfLine) :
    chainControlRadius δ_out 16 (by omega) x ≤ δ_out x / 64 := by
  have h := chainControlRadius_le δ_out (N := 16) (by omega) x
  have hc : (4 * ((16 : ℕ) : ℝ) : ℝ) = 64 := by norm_num
  rwa [hc] at h

/-- Bounds on `δ u` for any `u` in `[t n, t (n + 1)]`. -/
lemma step1AIter_delta16_on_slab (δ_out : ControlRadius) (n : ℕ) (u : HalfLine)
    (hlo : (step1AIter_slabPt (chainControlRadius δ_out 16 (by omega)) n).1 ≤ u.1)
    (hhi : u.1 ≤ (step1AIter_slabPt (chainControlRadius δ_out 16 (by omega)) (n + 1)).1) :
    let δ := chainControlRadius δ_out 16 (by omega)
    let tn := step1AIter_slabPt δ n
    (59 / 64 : ℝ) * δ tn ≤ δ u ∧ δ u ≤ (69 / 64 : ℝ) * δ tn := by
  intro δ tn
  have hlip := step1AIter_delta16_lip δ_out u tn
  have habs : |u.1 - tn.1| ≤ 5 * δ tn := by
    rw [abs_of_nonneg (by linarith only [hlo])]
    rw [step1AIter_slabPt_succ] at hhi
    linarith only [hhi]
  have h1 := (abs_le.mp hlip).1
  have h2 := (abs_le.mp hlip).2
  constructor <;> linarith only [h1, h2, habs]

/-- Slab index assigned to each `k` via a witness `x₀ k ∈ W k`. -/
def step1AIter_slabIdx {M κ : Type*} (r : M → HalfLine) (δ : ControlRadius)
    {W : κ → Set M} (hW_ne : ∀ k, (W k).Nonempty) (k : κ) : ℕ :=
  let x₀ := (hW_ne k).some
  Nat.find (show ∃ n : ℕ, (r x₀).1 < (step1AIter_slabPt δ (n + 1)).1 from by
    obtain ⟨n, hn⟩ := step1AIter_slabPt_unbounded δ (r x₀).1
    exact ⟨n, hn.trans (step1AIter_slabPt_strictMono δ (Nat.lt_succ_self n))⟩)

lemma step1AIter_slabIdx_bounds {M κ : Type*} (r : M → HalfLine) (δ : ControlRadius)
    {W : κ → Set M} (hW_ne : ∀ k, (W k).Nonempty) (k : κ) :
    let n := step1AIter_slabIdx r δ hW_ne k
    (step1AIter_slabPt δ n).1 ≤ (r (hW_ne k).some).1 ∧
    (r (hW_ne k).some).1 < (step1AIter_slabPt δ (n + 1)).1 := by
  classical
  dsimp only [step1AIter_slabIdx]
  set hex : ∃ n : ℕ, (r (hW_ne k).some).1 < (step1AIter_slabPt δ (n + 1)).1 := by
    obtain ⟨n, hn⟩ := step1AIter_slabPt_unbounded δ (r (hW_ne k).some).1
    exact ⟨n, hn.trans (step1AIter_slabPt_strictMono δ (Nat.lt_succ_self n))⟩
  refine ⟨?_, Nat.find_spec hex⟩
  cases h : Nat.find hex with
  | zero => exact (r (hW_ne k).some).2
  | succ m =>
    have hmin := Nat.find_min hex (show m < Nat.find hex by omega)
    exact not_lt.mp hmin

/-- 0-hop slab interval bound and local `δ` bound for any `y ∈ W k` with `slabIdx k = n`. -/
lemma step1AIter_slab_0hop_bounds {M κ : Type*} {r : M → HalfLine} {δ_out : ControlRadius}
    {W : κ → Set M} (hW_ne : ∀ k, (W k).Nonempty)
    (hDiam : ∀ k, HasControlDiameter r (chainControlRadius δ_out 16 (by omega)) (W k))
    {k : κ} {y : M} (hy : y ∈ W k) :
    let δ := chainControlRadius δ_out 16 (by omega)
    let n := step1AIter_slabIdx r δ hW_ne k
    let tn := step1AIter_slabPt δ n
    tn.1 - (69 / 64 : ℝ) * δ tn < (r y).1 ∧
    (r y).1 < (step1AIter_slabPt δ (n + 1)).1 + (69 / 64 : ℝ) * δ tn ∧
    δ (r y) ≤ (71 / 64 : ℝ) * δ tn := by
  intro δ n tn
  set x₀ := (hW_ne k).some
  have hx₀ : x₀ ∈ W k := (hW_ne k).some_mem
  obtain ⟨hlo, hhi⟩ := step1AIter_slabIdx_bounds r δ hW_ne k
  have hδx₀ : δ (r x₀) ≤ (69 / 64 : ℝ) * δ tn :=
    (step1AIter_delta16_on_slab δ_out n (r x₀) hlo hhi.le).2
  have hd : |(r x₀).1 - (r y).1| < δ (r x₀) := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hDiam k x₀ hx₀ y hy
  have hy_lo : tn.1 - (69 / 64 : ℝ) * δ tn < (r y).1 := by
    linarith only [hlo, hδx₀, (abs_lt.mp hd).2]
  have hy_hi : (r y).1 < (step1AIter_slabPt δ (n + 1)).1 + (69 / 64 : ℝ) * δ tn := by
    linarith only [hhi, hδx₀, (abs_lt.mp hd).1]
  have hlip := step1AIter_delta16_lip δ_out (r y) tn
  have hsucc := step1AIter_slabPt_succ δ n
  have habs : |(r y).1 - tn.1| ≤ 7 * δ tn := by
    rw [abs_le]
    have hpos := δ.pos tn
    constructor <;> linarith only [hy_lo, hy_hi, hsucc, hpos]
  have hδy : δ (r y) ≤ (71 / 64 : ℝ) * δ tn := by
    have h2 := (abs_le.mp hlip).2
    linarith only [h2, habs]
  exact ⟨hy_lo, hy_hi, hδy⟩

/-- 1-hop room expansion `W_1hop k := W k ∪ ⋃_{W k meets W l} W l`. -/
def step1AIter_oneHop {M κ : Type*} (W : κ → Set M) (k : κ) : Set M :=
  W k ∪ ⋃ (l : κ) (_ : (W k ∩ W l).Nonempty), W l

lemma step1AIter_oneHop_isOpen {M κ : Type*} [TopologicalSpace M] {W : κ → Set M}
    (hW : ∀ k, IsOpen (W k)) (k : κ) : IsOpen (step1AIter_oneHop W k) :=
  (hW k).union (isOpen_biUnion fun l _ => hW l)

/-- 1-hop slab interval bound `±(140/64) δ(t n)` for any `z ∈ step1AIter_oneHop W k`. -/
lemma step1AIter_slab_1hop_bounds {M κ : Type*} {r : M → HalfLine} {δ_out : ControlRadius}
    {W : κ → Set M} (hW_ne : ∀ k, (W k).Nonempty)
    (hDiam : ∀ k, HasControlDiameter r (chainControlRadius δ_out 16 (by omega)) (W k))
    {k : κ} {z : M} (hz : z ∈ step1AIter_oneHop W k) :
    let δ := chainControlRadius δ_out 16 (by omega)
    let n := step1AIter_slabIdx r δ hW_ne k
    let tn := step1AIter_slabPt δ n
    tn.1 - (140 / 64 : ℝ) * δ tn < (r z).1 ∧
    (r z).1 < (step1AIter_slabPt δ (n + 1)).1 + (140 / 64 : ℝ) * δ tn := by
  intro δ n tn
  have hpos := δ.pos tn
  rcases hz with hz0 | hz1
  · obtain ⟨hlo, hhi, _⟩ := step1AIter_slab_0hop_bounds hW_ne hDiam hz0
    exact ⟨by linarith only [hlo, hpos], by linarith only [hhi, hpos]⟩
  · rcases mem_iUnion₂.mp hz1 with ⟨l, ⟨y, hyk, hyl⟩, hzl⟩
    obtain ⟨hy_lo, hy_hi, hδy⟩ := step1AIter_slab_0hop_bounds hW_ne hDiam hyk
    have hd : |(r y).1 - (r z).1| < δ (r y) := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hDiam l y hyl z hzl
    exact ⟨by linarith only [hy_lo, hδy, (abs_lt.mp hd).2],
      by linarith only [hy_hi, hδy, (abs_lt.mp hd).1]⟩

/-- Lower-floor lemma for slab `c + 1`: any point above `t (c + 1) - (140/64) δ(t (c + 1))`
lies strictly above `t c + (5/2) δ(t c)`. -/
lemma step1AIter_slab_floor_succ (δ_out : ControlRadius) (c : ℕ) {u : ℝ}
    (hu : (step1AIter_slabPt (chainControlRadius δ_out 16 (by omega)) (c + 1)).1 -
      (140 / 64 : ℝ) * chainControlRadius δ_out 16 (by omega)
        (step1AIter_slabPt (chainControlRadius δ_out 16 (by omega)) (c + 1)) < u) :
    let δ := chainControlRadius δ_out 16 (by omega)
    (step1AIter_slabPt δ c).1 + (5 / 2 : ℝ) * δ (step1AIter_slabPt δ c) < u := by
  intro δ
  have hup := (step1AIter_delta16_on_slab δ_out c (step1AIter_slabPt δ (c + 1))
    (step1AIter_slabPt_strictMono δ (Nat.lt_succ_self c)).le le_rfl).2
  have hsucc := step1AIter_slabPt_succ δ c
  have hpos := δ.pos (step1AIter_slabPt δ c)
  linarith only [hu, hup, hsucc, hpos]

/-- Upper-ceiling lemma for slab `a`: any point below `t (a + 1) + (140/64) δ(t a)`
lies strictly below `t (a + 1) + (5/2) δ(t (a + 1))`. -/
lemma step1AIter_slab_ceil (δ_out : ControlRadius) (a : ℕ) {u : ℝ}
    (hu : u < (step1AIter_slabPt (chainControlRadius δ_out 16 (by omega)) (a + 1)).1 +
      (140 / 64 : ℝ) * chainControlRadius δ_out 16 (by omega)
        (step1AIter_slabPt (chainControlRadius δ_out 16 (by omega)) a)) :
    let δ := chainControlRadius δ_out 16 (by omega)
    u < (step1AIter_slabPt δ (a + 1)).1 + (5 / 2 : ℝ) * δ (step1AIter_slabPt δ (a + 1)) := by
  intro δ
  have hlo := (step1AIter_delta16_on_slab δ_out a (step1AIter_slabPt δ (a + 1))
    (step1AIter_slabPt_strictMono δ (Nat.lt_succ_self a)).le le_rfl).1
  have hpos := δ.pos (step1AIter_slabPt δ a)
  linarith only [hu, hlo, hpos]

/-- Non-adjacent 1-hop slabs (`a + 2 ≤ b`) are pairwise disjoint! -/
lemma step1AIter_slab_disj_ge2 {M : Type*} {r : M → HalfLine} (δ_out : ControlRadius)
    {a b : ℕ} (hab : a + 2 ≤ b) {z : M}
    (ha : (r z).1 < (step1AIter_slabPt (chainControlRadius δ_out 16 (by omega)) (a + 1)).1 +
      (140 / 64 : ℝ) * chainControlRadius δ_out 16 (by omega)
        (step1AIter_slabPt (chainControlRadius δ_out 16 (by omega)) a))
    (hb : (step1AIter_slabPt (chainControlRadius δ_out 16 (by omega)) b).1 -
      (140 / 64 : ℝ) * chainControlRadius δ_out 16 (by omega)
        (step1AIter_slabPt (chainControlRadius δ_out 16 (by omega)) b) < (r z).1) : False := by
  let δ := chainControlRadius δ_out 16 (by omega)
  have hhi := step1AIter_slab_ceil δ_out a ha
  rcases Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega) with ⟨c, rfl⟩
  have hlo := step1AIter_slab_floor_succ δ_out c hb
  have hac : a + 1 ≤ c := by omega
  rcases eq_or_lt_of_le hac with rfl | hlt
  · linarith only [hhi, hlo]
  · have hstep : a + 2 ≤ c := hlt
    have hmon := (step1AIter_slabPt_strictMono δ).monotone hstep
    have hsucc := step1AIter_slabPt_succ δ (a + 1)
    have hpos1 := δ.pos (step1AIter_slabPt δ (a + 1))
    have hpos2 := δ.pos (step1AIter_slabPt δ c)
    linarith only [hhi, hlo, hmon, hsucc, hpos1, hpos2]

/-- Every set inside the 1-hop interval of slab `n` satisfies `HasControlDiameter r δ_out`! -/
lemma step1AIter_slab_hasControlDiameter {M : Type*} {r : M → HalfLine} (δ_out : ControlRadius)
    (n : ℕ) {S : Set M}
    (hS : ∀ z ∈ S,
      let δ := chainControlRadius δ_out 16 (by omega)
      let tn := step1AIter_slabPt δ n
      tn.1 - (140 / 64 : ℝ) * δ tn < (r z).1 ∧
      (r z).1 < (step1AIter_slabPt δ (n + 1)).1 + (140 / 64 : ℝ) * δ tn) :
    HasControlDiameter r δ_out S := by
  let δ := chainControlRadius δ_out 16 (by omega)
  let tn := step1AIter_slabPt δ n
  intro z₁ hz₁ z₂ hz₂
  obtain ⟨h1lo, h1hi⟩ := hS z₁ hz₁
  obtain ⟨h2lo, h2hi⟩ := hS z₂ hz₂
  have hsucc := step1AIter_slabPt_succ δ n
  have hpos := δ.pos tn
  have hwidth : |(r z₁).1 - (r z₂).1| < 10 * δ tn := by
    rw [abs_lt]; constructor <;> linarith only [h1lo, h1hi, h2lo, h2hi, hsucc, hpos]
  have hdist1 : |(r z₁).1 - tn.1| ≤ 8 * δ tn := by
    rw [abs_le]; constructor <;> linarith only [h1lo, h1hi, hsucc, hpos]
  have hlip := step1AIter_delta16_lip δ_out (r z₁) tn
  have hδ1_ge : (7 / 8 : ℝ) * δ tn ≤ δ (r z₁) := by
    have h1 := (abs_le.mp hlip).1
    linarith only [h1, hdist1]
  have hle64 := step1AIter_delta16_le_div64 δ_out (r z₁)
  have hout_pos := δ_out.pos (r z₁)
  rw [Subtype.dist_eq, Real.dist_eq]
  linarith only [hwidth, hδ1_ge, hle64, hout_pos]

/-- Finiteness of each radial slab `{k | slabIdx k = n}` via `P.proper_r` + `LocallyFinite W`. -/
lemma step1AIter_slab_finite {M : Type} {κ : Type*} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (δ : ControlRadius) {W : κ → Set M} (hW_ne : ∀ k, (W k).Nonempty) (hLF : LocallyFinite W)
    (n : ℕ) :
    {k : κ | step1AIter_slabIdx r δ hW_ne k = n}.Finite := by
  have hK_cpt := step1_sublevel_isCompact P (step1AIter_slabPt δ (n + 1)).1
  refine (step1_locallyFinite_finite_hits hLF hK_cpt).subset ?_
  intro k hk
  refine ⟨(hW_ne k).some, (hW_ne k).some_mem, ?_⟩
  have hhi := (step1AIter_slabIdx_bounds r δ hW_ne k).2
  change (r (hW_ne k).some).1 ≤ (step1AIter_slabPt δ (n + 1)).1
  rw [hk] at hhi
  exact hhi.le

/-- Any room family `R : κ → Set M` bounded below by the 1-hop slab floor is `LocallyFinite`! -/
lemma step1AIter_slab_locallyFinite {M : Type} {κ : Type*} [MetricSpace M]
    [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (δ_out : ControlRadius) {W : κ → Set M} (hW_ne : ∀ k, (W k).Nonempty) (hLF : LocallyFinite W)
    {R : κ → Set M}
    (hFloor : ∀ k, ∀ z ∈ R k,
      let δ := chainControlRadius δ_out 16 (by omega)
      let n := step1AIter_slabIdx r δ hW_ne k
      (step1AIter_slabPt δ n).1 - (140 / 64 : ℝ) * δ (step1AIter_slabPt δ n) < (r z).1) :
    LocallyFinite R := by
  let δ := chainControlRadius δ_out 16 (by omega)
  intro x
  obtain ⟨N, hN⟩ := step1AIter_slabPt_unbounded δ (r x).1
  let V : Set M := {y : M | (r y).1 < (step1AIter_slabPt δ N).1}
  have hV_open : IsOpen V := isOpen_lt (continuous_subtype_val.comp P.continuous_r) continuous_const
  refine ⟨V, hV_open.mem_nhds hN, ?_⟩
  have hFinU : (⋃ n ∈ Finset.range (N + 1), {k : κ | step1AIter_slabIdx r δ hW_ne k = n}).Finite :=
    (Finset.finite_toSet _).biUnion fun n _ => step1AIter_slab_finite P δ hW_ne hLF n
  refine hFinU.subset ?_
  rintro k ⟨z, hzR, hzV⟩
  have hle : step1AIter_slabIdx r δ hW_ne k ≤ N := by
    by_contra hgt
    push Not at hgt
    rcases Nat.exists_eq_succ_of_ne_zero (show step1AIter_slabIdx r δ hW_ne k ≠ 0 by omega) with ⟨c, hc⟩
    have hz_fl := hFloor k z hzR
    dsimp only at hz_fl
    rw [hc] at hz_fl
    have hgt_c := step1AIter_slab_floor_succ δ_out c hz_fl
    have hmon := (step1AIter_slabPt_strictMono δ).monotone (show N ≤ c by omega)
    have hpos := δ.pos (step1AIter_slabPt δ c)
    linarith only [hgt_c, hmon, hpos, show (r z).1 < (step1AIter_slabPt δ N).1 from hzV]
  exact mem_iUnion₂.mpr ⟨step1AIter_slabIdx r δ hW_ne k, Finset.mem_range.mpr (by omega), rfl⟩

end AdaptiveRadialSlabs

/-! ## Section 3 — Unconditional Finite-Slab Single-Step Contraction Engines -/

section FiniteSlabEngines

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma step1AIter_depthSub_sub_slab
    {K' : Set M} {d : ℕ} {ι' : Type} {b : ι' → FramedDiskBoundary M K'}
    {G : ∀ i : ι', SmoothModelGrope4D (b i) (1 + (d + 1))} {U_slab Z_ext : Set M}
    (hG_sub : ∀ i, SmoothModelGrope4D.carrier (G i) \ Set.range (b i).map ⊆ U_slab)
    (hG_ch_Z : ∀ i (j : Fin (G i).stage.toThickened.genus),
      Disjoint Z_ext (SmoothModelGrope4D.carrier ((G i).childA j)) ∧
      Disjoint Z_ext (SmoothModelGrope4D.carrier ((G i).childB j)))
    (i : ι') (idx : P1BStep1B_DepthIdx 1 (d + 1) (G i)) :
    SmoothModelGrope4D.carrier (p1bStep1B_depthSubGrope 1 (d + 1) (G i) idx) ⊆ U_slab \ Z_ext := by
  intro y hy
  obtain ⟨j, hj⟩ := step1AIter_depthSub_sub_child 1 d (G i) idx
  have hy_nb : y ∉ Set.range (b i).map := fun hb => by
    rcases hj hy with hA | hB
    · exact Set.disjoint_left.mp (p1bStep1B_child_carrier_disj_bdy (G i) j).1 hA hb
    · exact Set.disjoint_left.mp (p1bStep1B_child_carrier_disj_bdy (G i) j).2 hB hb
  refine ⟨hG_sub i ⟨p1bStep1B_depthSubGrope_carrier_subset 1 (d + 1) (G i) idx hy, hy_nb⟩, fun hZ => ?_⟩
  rcases hj hy with hA | hB
  · exact Set.disjoint_left.mp (hG_ch_Z i j).1 hZ hA
  · exact Set.disjoint_left.mp (hG_ch_Z i j).2 hZ hB

private lemma step1AIter_depthSub_stage_sub_V
    {K' : Set M} {d : ℕ} {ι' : Type} {b : ι' → FramedDiskBoundary M K'}
    {G : ∀ i : ι', SmoothModelGrope4D (b i) (1 + (d + 1))} {U_slab Z_ext : Set M}
    (hG_pw : Pairwise fun i₁ i₂ => Disjoint (G i₁).bodyCarrier (G i₂).bodyCarrier)
    (hG_sub : ∀ i, SmoothModelGrope4D.carrier (G i) \ Set.range (b i).map ⊆ U_slab)
    (hG_ch_Z : ∀ i (j : Fin (G i).stage.toThickened.genus),
      Disjoint Z_ext (SmoothModelGrope4D.carrier ((G i).childA j)) ∧
      Disjoint Z_ext (SmoothModelGrope4D.carrier ((G i).childB j)))
    (i : ι') (idx : P1BStep1B_DepthIdx 1 (d + 1) (G i)) :
    (p1bStep1B_depthSubGrope 1 (d + 1) (G i) idx).stage.toThickened.thickening \
      Set.range (p1bStep1B_depthBdy 1 (d + 1) (G i) idx).map ⊆
      U_slab \ (Z_ext ∪ ⋃ i' : ι', p1bStep1B_truncBody 1 (d + 1) (G i')) := by
  intro y ⟨hyS, hynb⟩
  have hyH : y ∈ SmoothModelGrope4D.bodyCarrier (p1bStep1B_depthSubGrope 1 (d + 1) (G i) idx) :=
    subset_union_left (subset_union_left hyS)
  have hcl := step1AIter_depthSub_sub_slab hG_sub hG_ch_Z i idx (Or.inl hyH)
  refine ⟨hcl.1, ?_⟩
  rintro (hZ | hT)
  · exact hcl.2 hZ
  · rcases mem_iUnion.mp hT with ⟨i', hi'⟩
    by_cases heq : i' = i
    · subst heq
      exact hynb ((p1bStep1B_depthSubGrope_inter_truncBody 1 (d + 1) (G i') idx) ▸ ⟨hyH, hi'⟩)
    · exact Set.disjoint_left.mp (hG_pw heq)
        (p1bStep1B_truncBody_subset_bodyCarrier 1 (d + 1) (G i') hi')
        (p1bStep1B_depthSubGrope_body_subset 1 (d + 1) (G i) idx hyH)

/-- **Engine A (Unconditional)**: Finite-slab asymmetric one-level contraction `d + 2 → d + 1`
inside `U_slab \ Z_ext` via compiled `asymmetricContractSurfaceStageA`, preserving `stage`,
`body_pw`, `openCaps_disj_body`, and `Z_ext`-clearance. -/
theorem step1AIter_finiteSlab_dropOne_asym
    {K' : Set M} (d : ℕ) {ι' : Type} [Fintype ι']
    {b : ι' → FramedDiskBoundary M K'}
    (G : ∀ i : ι', SmoothModelGrope4D (b i) (1 + (d + 1)))
    (U_slab : Set M) (hU_open : IsOpen U_slab) (hU_K : Disjoint U_slab K')
    (Z_ext : Set M) (hZ_cl : IsClosed Z_ext)
    (hG_pw : Pairwise fun i₁ i₂ => Disjoint (G i₁).bodyCarrier (G i₂).bodyCarrier)
    (hG_open_body : ∀ i₁ i₂, Disjoint (G i₁).openCapsCarrier (G i₂).bodyCarrier)
    (hG_sub : ∀ i, SmoothModelGrope4D.carrier (G i) \ Set.range (b i).map ⊆ U_slab)
    (hG_ch_Z : ∀ i (j : Fin (G i).stage.toThickened.genus),
      Disjoint Z_ext (SmoothModelGrope4D.carrier ((G i).childA j)) ∧
      Disjoint Z_ext (SmoothModelGrope4D.carrier ((G i).childB j))) :
    ∃ G' : ∀ i : ι', SmoothModelGrope4D (b i) (d + 1),
      (∀ i, (G' i).stage = (G i).stage) ∧
      (∀ i, SmoothModelGrope4D.bodyCarrier (G' i) ⊆ SmoothModelGrope4D.bodyCarrier (G i)) ∧
      (Pairwise fun i₁ i₂ => Disjoint (G' i₁).bodyCarrier (G' i₂).bodyCarrier) ∧
      (∀ i₁ i₂, Disjoint (G' i₁).openCapsCarrier (G' i₂).bodyCarrier) ∧
      (∀ i, SmoothModelGrope4D.carrier (G' i) \ Set.range (b i).map ⊆ U_slab) ∧
      (∀ i (j : Fin (G' i).stage.toThickened.genus),
        Disjoint Z_ext (SmoothModelGrope4D.carrier ((G' i).childA j)) ∧
        Disjoint Z_ext (SmoothModelGrope4D.carrier ((G' i).childB j))) := by
  let AllTrunc : Set M := ⋃ i : ι', p1bStep1B_truncBody 1 (d + 1) (G i)
  have hAllTrunc_cl : IsClosed AllTrunc :=
    (isCompact_iUnion fun i => p1bStep1B_isCompact_truncBody 1 (d + 1) (G i)).isClosed
  let Z_avoid : Set M := Z_ext ∪ AllTrunc
  have hZavoid_cl : IsClosed Z_avoid := hZ_cl.union hAllTrunc_cl
  let V_amb : Set M := U_slab \ Z_avoid
  have hSub_clear := step1AIter_depthSub_sub_slab hG_sub hG_ch_Z
  have hStage_sub_V := step1AIter_depthSub_stage_sub_V hG_pw hG_sub hG_ch_Z
  have hC_ex : ∀ (i : ι') (idx : P1BStep1B_DepthIdx 1 (d + 1) (G i)),
      ∃ C : SmoothCap4D (p1bStep1B_depthBdy 1 (d + 1) (G i) idx),
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_amb ∧
        Set.range C.disc.framing ⊆ U_slab \ Z_ext := by
    intro i idx
    let H := p1bStep1B_depthSubGrope 1 (d + 1) (G i) idx
    obtain ⟨C, -, -, -, -, hC_open⟩ :=
      asymmetricContractSurfaceStageA H.stage H.childA
        (fun j => (H.child_openCaps_disj_body (Sum.inl j)).mono_right
          (subset_union_left.trans subset_union_left))
        V_amb (hU_open.sdiff hZavoid_cl)
        (fun j y hy => hStage_sub_V i idx ⟨by rw [H.stage.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hy⟩),
          Set.disjoint_left.mp (step1_torus_disjoint_bdy H.stage j) hy⟩)
        (hU_K.mono_left sdiff_subset)
    have hOpen_V : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V_amb := by
      intro y hy
      rcases hC_open hy with (hS | hCA) | hV
      · exact hStage_sub_V i idx hS
      · rcases mem_iUnion.mp hCA with ⟨j, hj⟩
        have hyO_H : y ∈ SmoothModelGrope4D.openCapsCarrier H := Or.inl (mem_iUnion.mpr ⟨j, hj⟩)
        have hcl := hSub_clear i idx (Or.inr (Or.inl (mem_iUnion.mpr ⟨j, image_subset_range _ _ hj⟩)))
        refine ⟨hcl.1, ?_⟩
        rintro (hZ | hT)
        · exact hcl.2 hZ
        · rcases mem_iUnion.mp hT with ⟨i', hi'⟩
          exact Set.disjoint_left.mp (hG_open_body i i')
            (p1bStep1B_depthSubGrope_openCaps_subset 1 (d + 1) (G i) idx hyO_H)
            (p1bStep1B_truncBody_subset_bodyCarrier 1 (d + 1) (G i') hi')
      · exact hV
    refine ⟨C, hOpen_V, fun y hy => ?_⟩
    rcases step1_cap_range_subset_open_union_bdy C hy with hO | hB
    · exact ⟨(hOpen_V hO).1, fun hZ => (hOpen_V hO).2 (Or.inl hZ)⟩
    · exact hSub_clear i idx (Or.inl (p1bStep1B_bdry_subset_bodyCarrier H hB))
  choose C hC_open hC_rng using hC_ex
  let gr : ∀ i : ι', Step1AIterGraftTop 1 d (G i) (C i) := fun i =>
    step1AIter_graftTop 1 d (G i) (C i) fun idx =>
      Set.disjoint_left.mpr fun _ hyO hyT => (hC_open i idx hyO).2 (Or.inr (mem_iUnion.mpr ⟨i, hyT⟩))
  refine ⟨fun i => (gr i).grope, fun i => (gr i).stage_eq,
    fun i => by rw [(gr i).body_eq]; exact p1bStep1B_truncBody_subset_bodyCarrier 1 (d + 1) (G i),
    fun i₁ i₂ hne => by
      dsimp only; rw [(gr i₁).body_eq, (gr i₂).body_eq]
      exact (hG_pw hne).mono
        (p1bStep1B_truncBody_subset_bodyCarrier 1 (d + 1) (G i₁))
        (p1bStep1B_truncBody_subset_bodyCarrier 1 (d + 1) (G i₂)),
    fun i₁ i₂ => by
      rw [(gr i₁).openCaps_eq, (gr i₂).body_eq]
      exact disjoint_iUnion_left.mpr fun idx =>
        Set.disjoint_left.mpr fun _ hyO hyT => (hC_open i₁ idx hyO).2 (Or.inr (mem_iUnion.mpr ⟨i₂, hyT⟩)),
    fun i y hy => by
      rcases hy with ⟨hyB | hyC, hynb⟩
      · rw [(gr i).body_eq] at hyB
        exact hG_sub i ⟨Or.inl (p1bStep1B_truncBody_subset_bodyCarrier 1 (d + 1) (G i) hyB), hynb⟩
      · rw [(gr i).caps_eq] at hyC
        rcases mem_iUnion.mp hyC with ⟨idx, hidx⟩
        exact (hC_rng i idx hidx).1,
    fun i j => by
      obtain ⟨jA, hjA⟩ := (gr i).childA_carrier_sub j
      obtain ⟨jB, hjB⟩ := (gr i).childB_carrier_sub j
      refine ⟨(Disjoint.union_right
        ((hG_ch_Z i jA).1.mono_right
          ((p1bStep1B_truncBody_subset_bodyCarrier 1 d ((G i).childA jA)).trans subset_union_left))
        (disjoint_iUnion_right.mpr fun idx =>
          Set.disjoint_left.mpr fun _ hZ hC => (hC_rng i ⟨jA, Sum.inl idx⟩ hC).2 hZ)).mono_right hjA,
        (Disjoint.union_right
        ((hG_ch_Z i jB).2.mono_right
          ((p1bStep1B_truncBody_subset_bodyCarrier 1 d ((G i).childB jB)).trans subset_union_left))
        (disjoint_iUnion_right.mpr fun idx =>
          Set.disjoint_left.mpr fun _ hZ hC => (hC_rng i ⟨jB, Sum.inr idx⟩ hC).2 hZ)).mono_right hjB⟩⟩

set_option maxHeartbeats 600000 in
/-- **Engine B (Unconditional)**: Finite-slab pairwise-disjoint one-level contraction
`d + 2 → d + 1` inside `U_slab \ Z_ext` via compiled `p1bStep3_symContract_seq_pushOff_4d` (`m = 0`),
producing **pairwise full-carrier-disjoint** gropes preserving `stage` and `Z_ext`-clearance! -/
theorem step1AIter_finiteSlab_contractOne_pw
    (orient : SmoothOrientation4D M)
    {K' : Set M} (d : ℕ) {ι' : Type} [Fintype ι']
    {b : ι' → FramedDiskBoundary M K'}
    (G : ∀ i : ι', SmoothModelGrope4D (b i) (1 + (d + 1)))
    (U_slab : Set M) (hU_open : IsOpen U_slab) (hU_K : Disjoint U_slab K')
    (Z_ext : Set M) (hZ_cl : IsClosed Z_ext)
    (hG_pw : Pairwise fun i₁ i₂ => Disjoint (G i₁).bodyCarrier (G i₂).bodyCarrier)
    (hG_open_body : ∀ i₁ i₂, Disjoint (G i₁).openCapsCarrier (G i₂).bodyCarrier)
    (hG_sub : ∀ i, SmoothModelGrope4D.carrier (G i) \ Set.range (b i).map ⊆ U_slab)
    (hG_ch_Z : ∀ i (j : Fin (G i).stage.toThickened.genus),
      Disjoint Z_ext (SmoothModelGrope4D.carrier ((G i).childA j)) ∧
      Disjoint Z_ext (SmoothModelGrope4D.carrier ((G i).childB j))) :
    ∃ G' : ∀ i : ι', SmoothModelGrope4D (b i) (d + 1),
      (∀ i, (G' i).stage = (G i).stage) ∧
      (∀ i, SmoothModelGrope4D.bodyCarrier (G' i) ⊆ SmoothModelGrope4D.bodyCarrier (G i)) ∧
      (Pairwise fun i₁ i₂ => Disjoint (SmoothModelGrope4D.carrier (G' i₁)) (SmoothModelGrope4D.carrier (G' i₂))) ∧
      (∀ i, SmoothModelGrope4D.carrier (G' i) \ Set.range (b i).map ⊆ U_slab) ∧
      (∀ i (j : Fin (G' i).stage.toThickened.genus),
        Disjoint Z_ext (SmoothModelGrope4D.carrier ((G' i).childA j)) ∧
        Disjoint Z_ext (SmoothModelGrope4D.carrier ((G' i).childB j))) := by
  classical
  let AllIdx := Σ i : ι', P1BStep1B_DepthIdx 1 (d + 1) (G i)
  have hFinIdx : ∀ i : ι', Finite (P1BStep1B_DepthIdx 1 (d + 1) (G i)) :=
    fun i => p1bStep1B_finite_depthIdx 1 (d + 1) (G i)
  have : Finite AllIdx := @Finite.instSigma _ _ inferInstance hFinIdx
  let _ : Fintype AllIdx := Fintype.ofFinite AllIdx
  let N := Fintype.card AllIdx
  let e : Fin N ≃ AllIdx := (Fintype.equivFin AllIdx).symm
  let b_sub : Fin N → FramedDiskBoundary M K' :=
    fun q => p1bStep1B_depthBdy 1 (d + 1) (G (e q).1) (e q).2
  let H_sub : ∀ q : Fin N, SmoothModelGrope4D (b_sub q) 1 :=
    fun q => p1bStep1B_depthSubGrope 1 (d + 1) (G (e q).1) (e q).2
  let AllTrunc : Set M := ⋃ i : ι', p1bStep1B_truncBody 1 (d + 1) (G i)
  have hAllTrunc_cl : IsClosed AllTrunc :=
    (isCompact_iUnion fun i => p1bStep1B_isCompact_truncBody 1 (d + 1) (G i)).isClosed
  let Z_avoid : Set M := Z_ext ∪ AllTrunc
  have hZavoid_cl : IsClosed Z_avoid := hZ_cl.union hAllTrunc_cl
  have hSub_clear : ∀ q : Fin N, SmoothModelGrope4D.carrier (H_sub q) ⊆ U_slab \ Z_ext :=
    fun q => step1AIter_depthSub_sub_slab hG_sub hG_ch_Z (e q).1 (e q).2
  have hS_pw : Pairwise fun q₁ q₂ : Fin N =>
      Disjoint (H_sub q₁).stage.toThickened.thickening (H_sub q₂).stage.toThickened.thickening := by
    intro q₁ q₂ hne
    have hene : e q₁ ≠ e q₂ := e.injective.ne hne
    have hpw : Disjoint (SmoothModelGrope4D.bodyCarrier (H_sub q₁))
        (SmoothModelGrope4D.bodyCarrier (H_sub q₂)) := by
      change Disjoint (SmoothModelGrope4D.bodyCarrier (p1bStep1B_depthSubGrope 1 (d + 1) (G (e q₁).1) (e q₁).2))
        (SmoothModelGrope4D.bodyCarrier (p1bStep1B_depthSubGrope 1 (d + 1) (G (e q₂).1) (e q₂).2))
      generalize e q₁ = p₁ at hene ⊢
      generalize e q₂ = p₂ at hene ⊢
      rcases p₁ with ⟨i₁, idx₁⟩
      rcases p₂ with ⟨i₂, idx₂⟩
      by_cases hi : i₁ = i₂
      · subst hi
        exact p1bStep1B_depthSubGrope_body_pw 1 (d + 1) (G i₁) (fun h => hene (congrArg (Sigma.mk i₁) h))
      · exact (hG_pw hi).mono
          (p1bStep1B_depthSubGrope_body_subset 1 (d + 1) (G i₁) idx₁)
          (p1bStep1B_depthSubGrope_body_subset 1 (d + 1) (G i₂) idx₂)
    exact hpw.mono (subset_union_left.trans subset_union_left) (subset_union_left.trans subset_union_left)
  have hCA_disj : ∀ q j q',
      Disjoint (((H_sub q).childA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (H_sub q').stage.toThickened.thickening := fun q j q' =>
    (hG_open_body (e q).1 (e q').1).mono
      (fun _ hy => p1bStep1B_depthSubGrope_openCaps_subset 1 (d + 1) (G (e q).1) (e q).2
        (Or.inl (mem_iUnion.mpr ⟨j, hy⟩)))
      ((subset_union_left.trans subset_union_left).trans
        (p1bStep1B_depthSubGrope_body_subset 1 (d + 1) (G (e q').1) (e q').2))
  have hCB_disj : ∀ q j q',
      Disjoint (((H_sub q).childB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (H_sub q').stage.toThickened.thickening := fun q j q' =>
    (hG_open_body (e q).1 (e q').1).mono
      (fun _ hy => p1bStep1B_depthSubGrope_openCaps_subset 1 (d + 1) (G (e q).1) (e q).2
        (Or.inr (mem_iUnion.mpr ⟨j, hy⟩)))
      ((subset_union_left.trans subset_union_left).trans
        (p1bStep1B_depthSubGrope_body_subset 1 (d + 1) (G (e q').1) (e q').2))
  have hS_U : ∀ q, (H_sub q).stage.toThickened.thickening \ Set.range (b_sub q).map ⊆ U_slab \ Z_avoid :=
    fun q => step1AIter_depthSub_stage_sub_V hG_pw hG_sub hG_ch_Z (e q).1 (e q).2
  have hCA_U : ∀ q j,
      ((H_sub q).childA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_slab \ Z_avoid := by
    intro q j y hy
    have hcl := hSub_clear q (Or.inr (Or.inl (mem_iUnion.mpr ⟨j, image_subset_range _ _ hy⟩)))
    refine ⟨hcl.1, ?_⟩
    rintro (hZ | hT)
    · exact hcl.2 hZ
    · rcases mem_iUnion.mp hT with ⟨i', hi'⟩
      exact Set.disjoint_left.mp (hG_open_body (e q).1 i')
        (p1bStep1B_depthSubGrope_openCaps_subset 1 (d + 1) (G (e q).1) (e q).2 (Or.inl (mem_iUnion.mpr ⟨j, hy⟩)))
        (p1bStep1B_truncBody_subset_bodyCarrier 1 (d + 1) (G i') hi')
  have hCB_U : ∀ q j,
      ((H_sub q).childB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_slab \ Z_avoid := by
    intro q j y hy
    have hcl := hSub_clear q (Or.inr (Or.inr (mem_iUnion.mpr ⟨j, image_subset_range _ _ hy⟩)))
    refine ⟨hcl.1, ?_⟩
    rintro (hZ | hT)
    · exact hcl.2 hZ
    · rcases mem_iUnion.mp hT with ⟨i', hi'⟩
      exact Set.disjoint_left.mp (hG_open_body (e q).1 i')
        (p1bStep1B_depthSubGrope_openCaps_subset 1 (d + 1) (G (e q).1) (e q).2 (Or.inr (mem_iUnion.mpr ⟨j, hy⟩)))
        (p1bStep1B_truncBody_subset_bodyCarrier 1 (d + 1) (G i') hi')
  obtain ⟨Δ, -, hΔ_open, -, -, hΔ_pw, -, -, -, -, -, -, -⟩ :=
    p1bStep3_symContract_seq_pushOff_4d orient (N := N) (K := fun _ => K') (b := b_sub)
      (fun q => (H_sub q).stage) (fun q => (H_sub q).childA) (fun q => (H_sub q).childB)
      hS_pw hCA_disj hCB_disj U_slab hU_open (fun _ => hU_K) Z_avoid hZavoid_cl
      hS_U hCA_U hCB_U
      (m := 0) (K_D := fun _ => K') (b_D := fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
      (fun t => Fin.elim0 t) (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)
      (fun _ _ t => Fin.elim0 t) (fun _ _ t => Fin.elim0 t)
  let bAll : AllIdx → FramedDiskBoundary M K' := fun p => p1bStep1B_depthBdy 1 (d + 1) (G p.1) p.2
  let C_all : ∀ p : AllIdx, SmoothCap4D (bAll p) := fun p => (e.apply_symm_apply p) ▸ Δ (e.symm p)
  have hC_fr : ∀ p : AllIdx, (C_all p).disc.framing = (Δ (e.symm p)).disc.framing := fun p =>
    p1bStep3_cap_transport_framing (K_D := fun _ => K') (b_D := bAll) (e.apply_symm_apply p) (Δ (e.symm p))
  have hC_open : ∀ p : AllIdx,
      (C_all p).disc.framing '' {x : StandardHandle | (x.1 : Euc2) ∈ OpenD2} ⊆ U_slab \ Z_avoid := fun p => by
    rw [hC_fr p]; exact hΔ_open (e.symm p)
  have hC_rng : ∀ p : AllIdx, Set.range (C_all p).disc.framing ⊆ U_slab \ Z_ext := fun p y hy => by
    rcases step1_cap_range_subset_open_union_bdy (C_all p) hy with hO | hB
    · exact ⟨(hC_open p hO).1, fun hZ => (hC_open p hO).2 (Or.inl hZ)⟩
    · have hyB : y ∈ Set.range (b_sub (e.symm p)).map := by
        have hfr : Set.range (bAll p).map = Set.range (b_sub (e.symm p)).map := by
          change Set.range (bAll p).map = Set.range (bAll (e (e.symm p))).map
          rw [e.apply_symm_apply p]
        exact hfr ▸ hB
      exact hSub_clear (e.symm p) (Or.inl (p1bStep1B_bdry_subset_bodyCarrier (H_sub (e.symm p)) hyB))
  let gr : ∀ i : ι', Step1AIterGraftTop 1 d (G i) (fun idx => C_all ⟨i, idx⟩) := fun i =>
    step1AIter_graftTop 1 d (G i) (fun idx => C_all ⟨i, idx⟩) fun idx =>
      Set.disjoint_left.mpr fun _ hyO hyT => (hC_open ⟨i, idx⟩ hyO).2 (Or.inr (mem_iUnion.mpr ⟨i, hyT⟩))
  refine ⟨fun i => (gr i).grope, fun i => (gr i).stage_eq,
    fun i => by rw [(gr i).body_eq]; exact p1bStep1B_truncBody_subset_bodyCarrier 1 (d + 1) (G i),
    fun i₁ i₂ hne => by
      have hBB : Disjoint (SmoothModelGrope4D.bodyCarrier (gr i₁).grope)
          (SmoothModelGrope4D.bodyCarrier (gr i₂).grope) := by
        rw [(gr i₁).body_eq, (gr i₂).body_eq]
        exact (hG_pw hne).mono
          (p1bStep1B_truncBody_subset_bodyCarrier 1 (d + 1) (G i₁))
          (p1bStep1B_truncBody_subset_bodyCarrier 1 (d + 1) (G i₂))
      refine Disjoint.union_left (Disjoint.union_right hBB ?_) (Disjoint.union_right ?_ ?_)
      · refine (Disjoint.union_right ?_ hBB).mono_right (p1bStep1B_capsCarrier_subset_open_union_body (gr i₂).grope)
        rw [(gr i₁).body_eq, (gr i₂).openCaps_eq]
        exact disjoint_iUnion_right.mpr fun idx =>
          Set.disjoint_left.mpr fun _ hyT hyO => (hC_open ⟨i₂, idx⟩ hyO).2 (Or.inr (mem_iUnion.mpr ⟨i₁, hyT⟩))
      · refine (Disjoint.union_left ?_ hBB).mono_left (p1bStep1B_capsCarrier_subset_open_union_body (gr i₁).grope)
        rw [(gr i₁).openCaps_eq, (gr i₂).body_eq]
        exact disjoint_iUnion_left.mpr fun idx =>
          Set.disjoint_left.mpr fun _ hyO hyT => (hC_open ⟨i₁, idx⟩ hyO).2 (Or.inr (mem_iUnion.mpr ⟨i₂, hyT⟩))
      · rw [(gr i₁).caps_eq, (gr i₂).caps_eq]
        exact disjoint_iUnion_left.mpr fun idx₁ => disjoint_iUnion_right.mpr fun idx₂ => by
          rw [hC_fr ⟨i₁, idx₁⟩, hC_fr ⟨i₂, idx₂⟩]
          exact hΔ_pw (e.symm.injective.ne fun h => hne (congrArg Sigma.fst h)),
    fun i y hy => by
      rcases hy with ⟨hyB | hyC, hynb⟩
      · rw [(gr i).body_eq] at hyB
        exact hG_sub i ⟨Or.inl (p1bStep1B_truncBody_subset_bodyCarrier 1 (d + 1) (G i) hyB), hynb⟩
      · rw [(gr i).caps_eq] at hyC
        rcases mem_iUnion.mp hyC with ⟨idx, hidx⟩
        exact (hC_rng ⟨i, idx⟩ hidx).1,
    fun i j => by
      obtain ⟨jA, hjA⟩ := (gr i).childA_carrier_sub j
      obtain ⟨jB, hjB⟩ := (gr i).childB_carrier_sub j
      refine ⟨(Disjoint.union_right
        ((hG_ch_Z i jA).1.mono_right
          ((p1bStep1B_truncBody_subset_bodyCarrier 1 d ((G i).childA jA)).trans subset_union_left))
        (disjoint_iUnion_right.mpr fun idx =>
          Set.disjoint_left.mpr fun _ hZ hC => (hC_rng ⟨i, ⟨jA, Sum.inl idx⟩⟩ hC).2 hZ)).mono_right hjA,
        (Disjoint.union_right
        ((hG_ch_Z i jB).2.mono_right
          ((p1bStep1B_truncBody_subset_bodyCarrier 1 d ((G i).childB jB)).trans subset_union_left))
        (disjoint_iUnion_right.mpr fun idx =>
          Set.disjoint_left.mpr fun _ hZ hC => (hC_rng ⟨i, ⟨jB, Sum.inr idx⟩⟩ hC).2 hZ)).mono_right hjB⟩⟩

end FiniteSlabEngines

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.step1AIter_slab_disj_ge2
#print axioms Poincare4DModern.Core.step1AIter_slab_hasControlDiameter
#print axioms Poincare4DModern.Core.step1AIter_slab_locallyFinite
#print axioms Poincare4DModern.Core.step1AIter_finiteSlab_dropOne_asym
#print axioms Poincare4DModern.Core.step1AIter_finiteSlab_contractOne_pw
