import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Decomposition.USC
import Submission.P4D.Poincare4DModern.Decomposition.BingShrinking
import Submission.P4D.Poincare4DModern.Decomposition.Starlike
import Mathlib.Topology.Order.IntermediateValue

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# The Ball to Ball Theorem (BKKPR Chapter 10, Theorem 10.1 = Theorem 26.5)

This module formalizes Chapter 10 of Behrens–Kalmár–Kim–Powell–Ray (2021),
*The Disc Embedding Theorem* (following Freedman [Fre82a] and Ancel [Anc84]):

* **Section 1 (§10.2 & Lemma 10.10)**: Closed relations, horizontal/vertical fibers and defects,
  Closed Graph Lemma (Lemma 10.2), homeomorphism criterion (Proposition 10.3), nested compact
  relation limits, and Ancel's Lemma 2 (Lemma 10.10).
* **Section 2 (§10.5)**: Complete metric `ρ` on `HomeoRel Z G` (Proposition 10.11), explicit
  elementary ball point-push homeomorphisms on `Dⁿ`, and the General Position Lemma (Lemma 10.12)
  via the Baire Category Theorem.
* **Section 3**: Radial ball-to-disc stretching homeomorphism, affine ball scaling, and the
  Alexander Trick on `Dⁿ = ClosedUnitBall n`.
* **Section 4 (§10.3)**: Admissible diagrams (Definition 10.4), singular-value correspondence
  (Lemma 10.5), mutual separation transfer (Lemma 10.7), closedness and admissibility of the
  modified relation (Lemmas 10.8–10.9), and the Main Reduction Lemma (Lemma 10.6).
* **Section 5 (§10.4)**: The Ball to Ball Theorem (`ball_to_ball_theorem` for all `n ≥ 1`, and
  `ball_to_ball_theorem_4d` specialized to `n = 4`).
-/

set_option autoImplicit false

open scoped Topology

namespace Poincare4DModern.Decomposition

/-! ## Section 1: Closed Relations, Defects, and Ancel's Lemma 2 (BKKPR §10.2 & Lemma 10.10) -/

/-- A binary relation from `X` to `Y`, represented as a subset of `X × Y`. -/
abbrev Rel (X Y : Type*) := Set (X × Y)

/-- The singular values (singular image `Sing(f)`) of a map `f : X → Y`: points whose
preimage has cardinality strictly greater than `1`. -/
def SingularValues {X Y : Type*} (f : X → Y) : Set Y :=
  {y : Y | (f ⁻¹' {y}).Nontrivial}

/-- Two subsets `A, B` of a topological space are mutually separated if each is disjoint from
the closure of the other. -/
def MutuallySeparated {Z : Type*} [TopologicalSpace Z] (A B : Set Z) : Prop :=
  Disjoint A (closure B) ∧ Disjoint (closure A) B

lemma MutuallySeparated.symm {Z : Type*} [TopologicalSpace Z] {A B : Set Z}
    (h : MutuallySeparated A B) : MutuallySeparated B A :=
  ⟨h.2.symm, h.1.symm⟩

lemma MutuallySeparated.disjoint {Z : Type*} [TopologicalSpace Z] {A B : Set Z}
    (h : MutuallySeparated A B) : Disjoint A B :=
  h.1.mono_right subset_closure

namespace Rel

variable {X Y : Type*}

/-- The inverse relation `R⁻¹ ⊆ Y × X`. -/
def inv (R : Rel X Y) : Rel Y X := Prod.swap ⁻¹' R

/-- The vertical fiber `R{x} = {y ∈ Y | (x, y) ∈ R}`. -/
def leftFiber (R : Rel X Y) (x : X) : Set Y := {y : Y | (x, y) ∈ R}

/-- The horizontal fiber `R⁻¹{y} = {x ∈ X | (x, y) ∈ R}`. -/
def rightFiber (R : Rel X Y) (y : Y) : Set X := {x : X | (x, y) ∈ R}

/-- A relation `R : X → Y` is total if every `x ∈ X` has a nonempty fiber `R{x}`. -/
def IsTotal (R : Rel X Y) : Prop := ∀ x : X, (R.leftFiber x).Nonempty

/-- A relation `R : X → Y` is surjective if every `y ∈ Y` has a nonempty fiber `R⁻¹{y}`. -/
def IsSurj (R : Rel X Y) : Prop := ∀ y : Y, (R.rightFiber y).Nonempty

/-- The graph of a function `f : X → Y` as a relation in `X × Y`. -/
def graph (f : X → Y) : Rel X Y := {p : X × Y | p.2 = f p.1}

/-- The singular values `Sing(R) = {y ∈ Y | |R⁻¹{y}| > 1}` of a relation `R`. -/
def singularValues (R : Rel X Y) : Set Y := {y : Y | (R.rightFiber y).Nontrivial}

@[simp] lemma mem_inv (R : Rel X Y) (y : Y) (x : X) : (y, x) ∈ R.inv ↔ (x, y) ∈ R := Iff.rfl

@[simp] lemma inv_inv (R : Rel X Y) : R.inv.inv = R := rfl

@[simp] lemma leftFiber_inv (R : Rel X Y) (y : Y) : R.inv.leftFiber y = R.rightFiber y := rfl

@[simp] lemma rightFiber_inv (R : Rel X Y) (x : X) : R.inv.rightFiber x = R.leftFiber x := rfl

@[simp] lemma isTotal_inv (R : Rel X Y) : R.inv.IsTotal ↔ R.IsSurj := Iff.rfl

@[simp] lemma isSurj_inv (R : Rel X Y) : R.inv.IsSurj ↔ R.IsTotal := Iff.rfl

lemma inv_mono {R₁ R₂ : Rel X Y} (h : R₁ ⊆ R₂) : R₁.inv ⊆ R₂.inv :=
  Set.preimage_mono h

lemma isClosed_inv [TopologicalSpace X] [TopologicalSpace Y] {R : Rel X Y} :
    IsClosed R.inv ↔ IsClosed R :=
  ⟨fun h => by
    have h' : IsClosed (Prod.swap ⁻¹' R.inv) := h.preimage continuous_swap
    exact h',
   fun h => h.preimage continuous_swap⟩

lemma interior_inv [TopologicalSpace X] [TopologicalSpace Y] (R : Rel X Y) :
    interior R.inv = Rel.inv (interior R) := by
  have h := (Homeomorph.prodComm Y X).preimage_interior R
  simpa [inv, Homeomorph.prodComm] using h.symm

lemma isClosed_leftFiber [TopologicalSpace X] [TopologicalSpace Y] {R : Rel X Y}
    (hR : IsClosed R) (x : X) : IsClosed (R.leftFiber x) :=
  hR.preimage (continuous_const.prodMk continuous_id)

lemma isClosed_rightFiber [TopologicalSpace X] [TopologicalSpace Y] {R : Rel X Y}
    (hR : IsClosed R) (y : Y) : IsClosed (R.rightFiber y) :=
  hR.preimage (continuous_id.prodMk continuous_const)

lemma rightFiber_graph (f : X → Y) (y : Y) : (graph f).rightFiber y = f ⁻¹' {y} := by
  ext x
  simp [rightFiber, graph, eq_comm]

lemma leftFiber_graph (f : X → Y) (x : X) : (graph f).leftFiber x = {f x} := by
  ext y
  simp [leftFiber, graph]

/-- BKKPR Lemma 10.2 (Closed Graph Lemma): between compact Hausdorff spaces, a function is
continuous iff its graph is closed. -/
theorem isClosed_graph_iff [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (f : X → Y) :
    IsClosed (graph f) ↔ Continuous f := by
  constructor
  · intro hG
    rw [continuous_iff_isClosed]
    intro C hC
    have heq : f ⁻¹' C = Prod.fst '' ((Set.univ ×ˢ C) ∩ graph f) := by
      ext x
      constructor
      · intro hx
        exact ⟨(x, f x), ⟨⟨Set.mem_univ x, hx⟩, rfl⟩, rfl⟩
      · rintro ⟨⟨x', y'⟩, ⟨⟨-, hy'C⟩, hy'eq⟩, rfl⟩
        change f x' ∈ C
        rwa [← hy'eq]
    rw [heq]
    have hK : IsCompact ((Set.univ ×ˢ C) ∩ graph f) :=
      ((isClosed_univ.prod hC).inter hG).isCompact
    exact (hK.image continuous_fst).isClosed
  · intro hf
    exact isClosed_eq continuous_snd (hf.comp continuous_fst)

/-- BKKPR Proposition 10.3: a closed, total, surjective relation between compact metric spaces
with zero horizontal and vertical defect is the graph of a homeomorphism. -/
theorem exists_homeomorph_of_closed_zero_defect
    [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    {R : Rel X Y} (hclosed : IsClosed R) (htot : R.IsTotal) (hsurj : R.IsSurj)
    (hhd : ∀ y : Y, Metric.diam (R.rightFiber y) = 0)
    (hvd : ∀ x : X, Metric.diam (R.leftFiber x) = 0) :
    ∃ h : X ≃ₜ Y, graph h = R := by
  have hleft_sub : ∀ x : X, (R.leftFiber x).Subsingleton := by
    intro x y₁ hy₁ y₂ hy₂
    have hle := Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace hy₁ hy₂
    rw [hvd x] at hle
    exact dist_le_zero.mp hle
  have hright_sub : ∀ y : Y, (R.rightFiber y).Subsingleton := by
    intro y x₁ hx₁ x₂ hx₂
    have hle := Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace hx₁ hx₂
    rw [hhd y] at hle
    exact dist_le_zero.mp hle
  let f : X → Y := fun x => Classical.choose (htot x)
  have hf_mem : ∀ x, (x, f x) ∈ R := fun x => Classical.choose_spec (htot x)
  let g : Y → X := fun y => Classical.choose (hsurj y)
  have hg_mem : ∀ y, (g y, y) ∈ R := fun y => Classical.choose_spec (hsurj y)
  have hgraph_f : graph f = R := by
    ext ⟨x, y⟩
    constructor
    · intro h
      change y = f x at h
      rw [h]
      exact hf_mem x
    · intro h
      exact hleft_sub x h (hf_mem x)
  have hfg : ∀ y, f (g y) = y := fun y => hleft_sub (g y) (hf_mem (g y)) (hg_mem y)
  have hgf : ∀ x, g (f x) = x := fun x => hright_sub (f x) (hg_mem (f x)) (hf_mem x)
  have hf_cont : Continuous f := (isClosed_graph_iff f).mp (hgraph_f.symm ▸ hclosed)
  have hgraph_g : graph g = R.inv := by
    ext ⟨y, x⟩
    constructor
    · intro h
      change x = g y at h
      rw [h]
      exact hg_mem y
    · intro h
      exact hright_sub y h (hg_mem y)
  have hg_cont : Continuous g :=
    (isClosed_graph_iff g).mp (hgraph_g.symm ▸ isClosed_inv.mpr hclosed)
  refine ⟨⟨⟨f, g, hgf, hfg⟩, hf_cont, hg_cont⟩, hgraph_f⟩

/-- Nested Compact Relation Limit: the intersection of an antitone sequence of closed, total,
surjective relations whose horizontal and vertical defects tend to zero is the graph of a
homeomorphism. -/
theorem exists_homeomorph_of_iInter
    [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    (D : ℕ → Rel X Y)
    (hanti : Antitone D)
    (hclosed : ∀ k, IsClosed (D k))
    (htot : ∀ k, (D k).IsTotal)
    (hsurj : ∀ k, (D k).IsSurj)
    (hdefect : ∀ δ > 0, ∃ k,
      (∀ y : Y, Metric.diam ((D k).rightFiber y) < δ) ∧
      (∀ x : X, Metric.diam ((D k).leftFiber x) < δ)) :
    ∃ h : X ≃ₜ Y, graph h = ⋂ k, D k := by
  let H : Rel X Y := ⋂ k, D k
  have hH_closed : IsClosed H := isClosed_iInter hclosed
  have hH_tot : H.IsTotal := by
    intro x
    have hEq : H.leftFiber x = ⋂ k, (D k).leftFiber x := by
      ext y; simp [H, leftFiber]
    rw [hEq]
    exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun k => (D k).leftFiber x)
      (fun k y hy => hanti (Nat.le_succ k) hy)
      (fun k => htot k x)
      (isClosed_leftFiber (hclosed 0) x).isCompact
      (fun k => isClosed_leftFiber (hclosed k) x)
  have hH_surj : H.IsSurj := by
    intro y
    have hEq : H.rightFiber y = ⋂ k, (D k).rightFiber y := by
      ext x; simp [H, rightFiber]
    rw [hEq]
    exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun k => (D k).rightFiber y)
      (fun k x hx => hanti (Nat.le_succ k) hx)
      (fun k => hsurj k y)
      (isClosed_rightFiber (hclosed 0) y).isCompact
      (fun k => isClosed_rightFiber (hclosed k) y)
  have hH_hd : ∀ y : Y, Metric.diam (H.rightFiber y) = 0 := by
    intro y
    refine le_antisymm ?_ Metric.diam_nonneg
    refine Metric.diam_le_of_forall_dist_le le_rfl fun x₁ hx₁ x₂ hx₂ => ?_
    by_contra hpos
    push Not at hpos
    obtain ⟨k, hhd_k, -⟩ := hdefect (dist x₁ x₂) hpos
    have hx₁k : x₁ ∈ (D k).rightFiber y := Set.mem_iInter.mp hx₁ k
    have hx₂k : x₂ ∈ (D k).rightFiber y := Set.mem_iInter.mp hx₂ k
    have hle := Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace hx₁k hx₂k
    linarith [hhd_k y]
  have hH_vd : ∀ x : X, Metric.diam (H.leftFiber x) = 0 := by
    intro x
    refine le_antisymm ?_ Metric.diam_nonneg
    refine Metric.diam_le_of_forall_dist_le le_rfl fun y₁ hy₁ y₂ hy₂ => ?_
    by_contra hpos
    push Not at hpos
    obtain ⟨k, -, hvd_k⟩ := hdefect (dist y₁ y₂) hpos
    have hy₁k : y₁ ∈ (D k).leftFiber x := Set.mem_iInter.mp hy₁ k
    have hy₂k : y₂ ∈ (D k).leftFiber x := Set.mem_iInter.mp hy₂ k
    have hle := Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace hy₁k hy₂k
    linarith [hvd_k x]
  exact exists_homeomorph_of_closed_zero_defect hH_closed hH_tot hH_surj hH_hd hH_vd

/-- BKKPR Lemma 10.10 (Ancel's Lemma 2, compact metric version): if a closed relation `R ⊆ Ω`
(with `Ω` open) has horizontal defect `< ε`, then there exists a closed neighborhood `D ⊆ Ω` of
`R` (`R ⊆ interior D`) still having horizontal defect `< ε`. -/
theorem exists_closed_nhd_hd_lt
    [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    {R : Rel X Y} (hR_closed : IsClosed R)
    {Ω : Set (X × Y)} (hΩ_open : IsOpen Ω) (hRΩ : R ⊆ Ω)
    {ε : ℝ} (hε : 0 < ε)
    (hhd : ∀ y : Y, Metric.diam (R.rightFiber y) < ε) :
    ∃ D : Rel X Y, IsClosed D ∧ R ⊆ interior D ∧ D ⊆ Ω ∧
      ∀ y : Y, Metric.diam (D.rightFiber y) < ε := by
  rcases R.eq_empty_or_nonempty with rfl | hR_ne
  · exact ⟨∅, isClosed_empty, Set.empty_subset _, Set.empty_subset _,
      fun _ => by simpa [rightFiber, Metric.diam_empty] using hε⟩
  let S : Set (X × X × Y) := {t | (t.1, t.2.2) ∈ R ∧ (t.2.1, t.2.2) ∈ R}
  have hS_closed : IsClosed S :=
    (hR_closed.preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).inter
      (hR_closed.preimage ((continuous_fst.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_snd)))
  have hS_ne : S.Nonempty := by
    rcases hR_ne with ⟨⟨x, y⟩, hxy⟩
    exact ⟨(x, x, y), hxy, hxy⟩
  have hdist_cont : Continuous (fun t : X × X × Y => dist t.1 t.2.1) :=
    continuous_fst.dist (continuous_fst.comp continuous_snd)
  obtain ⟨t₀, ht₀S, ht₀_max⟩ := hS_closed.isCompact.exists_isMaxOn hS_ne hdist_cont.continuousOn
  let c : ℝ := dist t₀.1 t₀.2.1
  have hc_lt : c < ε := by
    have hle : c ≤ Metric.diam (R.rightFiber t₀.2.2) :=
      Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace
        (show t₀.1 ∈ R.rightFiber t₀.2.2 from ht₀S.1)
        (show t₀.2.1 ∈ R.rightFiber t₀.2.2 from ht₀S.2)
    exact lt_of_le_of_lt hle (hhd t₀.2.2)
  let m : ℝ := (c + ε) / 2
  have hc_lt_m : c < m := by dsimp [m]; linarith
  have hm_lt_ε : m < ε := by dsimp [m]; linarith
  have hm_pos : 0 < m := by
    have hc_nonneg : 0 ≤ c := dist_nonneg
    dsimp [m]; linarith
  let N : ℝ → Rel X Y := fun δ => {p | Metric.infDist p R ≤ δ}
  have hN_closed : ∀ δ, IsClosed (N δ) := fun δ =>
    isClosed_Iic.preimage (Metric.continuous_infDist_pt R)
  have hR_sub_int : ∀ {δ}, 0 < δ → R ⊆ interior (N δ) := fun {δ} hδ => by
    refine Set.Subset.trans ?_
      (interior_maximal (fun p hp => le_of_lt hp)
        (isOpen_Iio.preimage (Metric.continuous_infDist_pt R)))
    intro p hp
    show Metric.infDist p R < δ
    simpa [Metric.infDist_zero_of_mem hp] using hδ
  have hδ₁ : ∃ δ₁ > 0, N δ₁ ⊆ Ω := by
    rcases Ωᶜ.eq_empty_or_nonempty with hcomp_empty | hcomp_ne
    · refine ⟨1, one_pos, fun p _ => ?_⟩
      by_contra hp
      have : p ∈ (∅ : Set (X × Y)) := hcomp_empty ▸ hp
      exact this
    · obtain ⟨q, hq_comp, hq_min⟩ :=
        hΩ_open.isClosed_compl.isCompact.exists_isMinOn hcomp_ne
          (Metric.continuous_infDist_pt R).continuousOn
      have hq_notR : q ∉ R := fun hqR => hq_comp (hRΩ hqR)
      have hq_pos : 0 < Metric.infDist q R := (hR_closed.notMem_iff_infDist_pos hR_ne).mp hq_notR
      refine ⟨Metric.infDist q R / 2, half_pos hq_pos, fun p hp => ?_⟩
      by_contra hpΩ
      have hle : Metric.infDist q R ≤ Metric.infDist p R := hq_min hpΩ
      have hlt : Metric.infDist p R < Metric.infDist q R := lt_of_le_of_lt hp (half_lt_self hq_pos)
      linarith
  have hδ₂ : ∃ δ₂ > 0, ∀ y : Y, Metric.diam ((N δ₂).rightFiber y) < ε := by
    let K : Set (X × X × Y) := {t | m ≤ dist t.1 t.2.1}
    have hK_closed : IsClosed K := isClosed_Ici.preimage hdist_cont
    rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
    · refine ⟨1, one_pos, fun y => ?_⟩
      have hle : Metric.diam ((N 1).rightFiber y) ≤ m := by
        refine Metric.diam_le_of_forall_dist_le hm_pos.le fun x₁ _ x₂ _ => ?_
        by_contra hgt
        push Not at hgt
        have : (x₁, x₂, y) ∈ (∅ : Set (X × X × Y)) := hK_empty ▸ (le_of_lt hgt)
        exact this
      exact lt_of_le_of_lt hle hm_lt_ε
    · let φ : X × X × Y → ℝ := fun t =>
        max (Metric.infDist (t.1, t.2.2) R) (Metric.infDist (t.2.1, t.2.2) R)
      have hφ_cont : Continuous φ :=
        ((Metric.continuous_infDist_pt R).comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).max
        ((Metric.continuous_infDist_pt R).comp
          ((continuous_fst.comp continuous_snd).prodMk (continuous_snd.comp continuous_snd)))
      obtain ⟨t₁, ht₁K, ht₁_min⟩ := hK_closed.isCompact.exists_isMinOn hK_ne hφ_cont.continuousOn
      have hφ_pos : 0 < φ t₁ := by
        by_contra hle
        push Not at hle
        have h1 : Metric.infDist (t₁.1, t₁.2.2) R ≤ 0 := le_trans (le_max_left _ _) hle
        have h2 : Metric.infDist (t₁.2.1, t₁.2.2) R ≤ 0 := le_trans (le_max_right _ _) hle
        have hmem1 : (t₁.1, t₁.2.2) ∈ R := by
          by_contra hnot
          linarith [(hR_closed.notMem_iff_infDist_pos hR_ne).mp hnot]
        have hmem2 : (t₁.2.1, t₁.2.2) ∈ R := by
          by_contra hnot
          linarith [(hR_closed.notMem_iff_infDist_pos hR_ne).mp hnot]
        have hdist_le : dist t₁.1 t₁.2.1 ≤ c := ht₀_max ⟨hmem1, hmem2⟩
        have hdist_ge : m ≤ dist t₁.1 t₁.2.1 := ht₁K
        linarith
      refine ⟨φ t₁ / 2, half_pos hφ_pos, fun y => ?_⟩
      have hle : Metric.diam ((N (φ t₁ / 2)).rightFiber y) ≤ m := by
        refine Metric.diam_le_of_forall_dist_le hm_pos.le fun x₁ hx₁ x₂ hx₂ => ?_
        by_contra hgt
        push Not at hgt
        have hKmem : (x₁, x₂, y) ∈ K := le_of_lt hgt
        have hmin : φ t₁ ≤ φ (x₁, x₂, y) := ht₁_min hKmem
        have hupper : φ (x₁, x₂, y) ≤ φ t₁ / 2 := max_le hx₁ hx₂
        linarith
      exact lt_of_le_of_lt hle hm_lt_ε
  obtain ⟨δ₁, hδ₁_pos, hN₁⟩ := hδ₁
  obtain ⟨δ₂, hδ₂_pos, hN₂⟩ := hδ₂
  let δ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  refine ⟨N δ, hN_closed δ, hR_sub_int hδ_pos, ?_, ?_⟩
  · intro p hp
    exact hN₁ (show Metric.infDist p R ≤ δ₁ from le_trans hp (min_le_left δ₁ δ₂))
  · intro y
    have hsub : (N δ).rightFiber y ⊆ (N δ₂).rightFiber y := fun x hx =>
      show Metric.infDist (x, y) R ≤ δ₂ from le_trans hx (min_le_right δ₁ δ₂)
    exact lt_of_le_of_lt (Metric.diam_mono hsub Metric.isBounded_of_compactSpace) (hN₂ y)

end Rel

/-! ## Section 2: `HomeoRel Z G`, Point-Push, and General Position Lemma (BKKPR §10.5) -/

/-- Self-homeomorphisms of a compact metric space `Z` that fix a subset `G` pointwise. -/
@[ext]
structure HomeoRel (Z : Type*) [MetricSpace Z] [CompactSpace Z] (G : Set Z) where
  toHomeomorph : Z ≃ₜ Z
  fix : ∀ x ∈ G, toHomeomorph x = x

namespace HomeoRel

section MetricComplete

variable {Z : Type*} [MetricSpace Z] [CompactSpace Z] {G : Set Z}

/-- Forward continuous map of an element of `HomeoRel Z G`. -/
def toCont (f : HomeoRel Z G) : C(Z, Z) := ⟨f.toHomeomorph, f.toHomeomorph.continuous⟩

/-- Inverse continuous map of an element of `HomeoRel Z G`. -/
def invCont (f : HomeoRel Z G) : C(Z, Z) := ⟨f.toHomeomorph.symm, f.toHomeomorph.symm.continuous⟩

/-- The identity element of `HomeoRel Z G`. -/
def refl (G : Set Z) : HomeoRel Z G where
  toHomeomorph := Homeomorph.refl Z
  fix _ _ := rfl

/-- The inverse of an element of `HomeoRel Z G`. -/
def symm (f : HomeoRel Z G) : HomeoRel Z G where
  toHomeomorph := f.toHomeomorph.symm
  fix x hx := (f.toHomeomorph.symm_apply_eq).mpr (f.fix x hx).symm

/-- Composition in `HomeoRel Z G` (`f` followed by `g`). -/
def trans (f g : HomeoRel Z G) : HomeoRel Z G where
  toHomeomorph := f.toHomeomorph.trans g.toHomeomorph
  fix x hx := by
    change g.toHomeomorph (f.toHomeomorph x) = x
    rw [f.fix x hx, g.fix x hx]

/-- The complete metric `ρ(f, g) = d(f, g) + d(f⁻¹, g⁻¹)` on `HomeoRel Z G` (BKKPR §10.5). -/
noncomputable instance instMetricSpace : MetricSpace (HomeoRel Z G) where
  dist f g := dist f.toCont g.toCont + dist f.invCont g.invCont
  dist_self f := by simp
  dist_comm f g := by simp only [dist_comm]
  dist_triangle f g h := by
    have h1 := dist_triangle f.toCont g.toCont h.toCont
    have h2 := dist_triangle f.invCont g.invCont h.invCont
    linarith
  eq_of_dist_eq_zero {f g} h := by
    have h1 : 0 ≤ dist f.toCont g.toCont := dist_nonneg
    have h2 : 0 ≤ dist f.invCont g.invCont := dist_nonneg
    have hzero : dist f.toCont g.toCont = 0 := by linarith
    have heqCont : f.toCont = g.toCont := dist_eq_zero.mp hzero
    ext z
    exact congrArg (fun k : C(Z, Z) => k z) heqCont

lemma dist_eq (f g : HomeoRel Z G) :
    dist f g = dist f.toCont g.toCont + dist f.invCont g.invCont := rfl

lemma dist_toCont_le (f g : HomeoRel Z G) : dist f.toCont g.toCont ≤ dist f g := by
  rw [dist_eq]; linarith [dist_nonneg (x := f.invCont) (y := g.invCont)]

lemma dist_invCont_le (f g : HomeoRel Z G) : dist f.invCont g.invCont ≤ dist f g := by
  rw [dist_eq]; linarith [dist_nonneg (x := f.toCont) (y := g.toCont)]

lemma continuous_eval (x : Z) : Continuous (fun f : HomeoRel Z G => f.toHomeomorph x) := by
  rw [Metric.continuous_iff]
  intro f ε hε
  refine ⟨ε, hε, fun g hgf => ?_⟩
  have h1 : dist (g.toHomeomorph x) (f.toHomeomorph x) ≤ dist g.toCont f.toCont :=
    ContinuousMap.dist_apply_le_dist (f := g.toCont) (g := f.toCont) x
  exact lt_of_le_of_lt (le_trans h1 (dist_toCont_le g f)) hgf

/-- Inversion `f ↦ f⁻¹` is a self-homeomorphism (in fact an isometry) of `HomeoRel Z G`. -/
def symmHomeo : HomeoRel Z G ≃ₜ HomeoRel Z G where
  toFun := symm
  invFun := symm
  left_inv f := by ext z; rfl
  right_inv f := by ext z; rfl
  continuous_toFun := by
    rw [Metric.continuous_iff]
    intro f ε hε
    refine ⟨ε, hε, fun g hgf => ?_⟩
    rw [dist_eq] at hgf ⊢
    change dist g.invCont f.invCont + dist g.toCont f.toCont < ε
    linarith
  continuous_invFun := by
    rw [Metric.continuous_iff]
    intro f ε hε
    refine ⟨ε, hε, fun g hgf => ?_⟩
    rw [dist_eq] at hgf ⊢
    change dist g.invCont f.invCont + dist g.toCont f.toCont < ε
    linarith

/-- BKKPR Proposition 10.11: `HomeoRel Z G` equipped with `ρ(f, g) = d(f, g) + d(f⁻¹, g⁻¹)`
is a complete metric space. -/
instance instCompleteSpace : CompleteSpace (HomeoRel Z G) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hu_fwd : CauchySeq (fun k => (u k).toCont) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn => lt_of_le_of_lt (dist_toCont_le (u m) (u n)) (hN m hm n hn)⟩
  have hu_inv : CauchySeq (fun k => (u k).invCont) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn => lt_of_le_of_lt (dist_invCont_le (u m) (u n)) (hN m hm n hn)⟩
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hu_fwd
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hu_inv
  have hcomp_eq : ∀ (a b : C(Z, Z)) (ua ub : ℕ → C(Z, Z)),
      Filter.Tendsto ua Filter.atTop (nhds a) →
      Filter.Tendsto ub Filter.atTop (nhds b) →
      (∀ k z, ua k (ub k z) = z) →
      ∀ z, a (b z) = z := by
    intro a b ua ub hua hub hcancel z
    refine dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)
    by_contra hpos
    push Not at hpos
    set ε := dist (a (b z)) z
    have hε : 0 < ε := hpos
    have ha_uc : UniformContinuous a := CompactSpace.uniformContinuous_of_continuous a.continuous
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp ha_uc (ε / 2) (half_pos hε)
    rw [Metric.tendsto_atTop] at hua hub
    obtain ⟨N₁, hN₁⟩ := hua (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hub δ hδ
    let k := max N₁ N₂
    have hk₁ : dist (ua k) a < ε / 2 := hN₁ k (le_max_left _ _)
    have hk₂ : dist (ub k) b < δ := hN₂ k (le_max_right _ _)
    have hstep1 : dist (a (b z)) (a (ub k z)) < ε / 2 := by
      apply hδ_uc
      rw [dist_comm]
      exact lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := ub k) (g := b) z) hk₂
    have hstep2 : dist (a (ub k z)) z < ε / 2 := by
      have h := lt_of_le_of_lt
        (ContinuousMap.dist_apply_le_dist (f := ua k) (g := a) (ub k z)) hk₁
      rwa [hcancel k z, dist_comm] at h
    have htri := dist_triangle (a (b z)) (a (ub k z)) z
    linarith
  have hfg : ∀ z, f (g z) = z :=
    hcomp_eq f g _ _ hf hg fun k z => (u k).toHomeomorph.apply_symm_apply z
  have hgf : ∀ z, g (f z) = z :=
    hcomp_eq g f _ _ hg hf fun k z => (u k).toHomeomorph.symm_apply_apply z
  have hfix : ∀ x ∈ G, f x = x := by
    intro x hx
    refine dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)
    by_contra hpos
    push Not at hpos
    rw [Metric.tendsto_atTop] at hf
    obtain ⟨N, hN⟩ := hf (dist (f x) x) hpos
    have hlt := hN N le_rfl
    have heval : dist ((u N).toCont x) (f x) < dist (f x) x :=
      lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := (u N).toCont) (g := f) x) hlt
    have hfixN : (u N).toCont x = x := (u N).fix x hx
    rw [hfixN, dist_comm] at heval
    exact lt_irrefl _ heval
  let limH : HomeoRel Z G :=
    ⟨⟨⟨f, g, hgf, hfg⟩, f.continuous, g.continuous⟩, hfix⟩
  refine ⟨limH, ?_⟩
  rw [Metric.tendsto_atTop] at hf hg ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hf (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hg (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun k hk => ?_⟩
  have h1 : dist (u k).toCont limH.toCont < ε / 2 := hN₁ k (le_trans (le_max_left _ _) hk)
  have h2 : dist (u k).invCont limH.invCont < ε / 2 := hN₂ k (le_trans (le_max_right _ _) hk)
  rw [dist_eq]
  linarith

end MetricComplete

end HomeoRel

/-- The boundary `∂Dⁿ = Sⁿ⁻¹` as a subset of `ClosedUnitBall n`. -/
def BallBdry (n : ℕ) : Set (ClosedUnitBall n) :=
  {x : ClosedUnitBall n | (x : Euc n) ∈ UnitSphere n}

instance instCompactSpaceClosedUnitBall (n : ℕ) : CompactSpace (ClosedUnitBall n) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc n) 1)

lemma isClosed_ballBdry (n : ℕ) : IsClosed (BallBdry n) :=
  Metric.isClosed_sphere.preimage continuous_subtype_val

lemma mem_ballBdry_iff {n : ℕ} (x : ClosedUnitBall n) :
    x ∈ BallBdry n ↔ ‖(x : Euc n)‖ = 1 := by
  change (x : Euc n) ∈ Metric.sphere (0 : Euc n) 1 ↔ ‖(x : Euc n)‖ = 1
  rw [Metric.mem_sphere, dist_zero_right]

lemma norm_le_one_of_closedUnitBall {n : ℕ} (x : ClosedUnitBall n) : ‖(x : Euc n)‖ ≤ 1 := by
  have h : dist (x : Euc n) 0 ≤ 1 := Metric.mem_closedBall.mp x.2
  rwa [dist_zero_right] at h

lemma norm_lt_one_of_notMem_ballBdry {n : ℕ} {x : ClosedUnitBall n} (hx : x ∉ BallBdry n) :
    ‖(x : Euc n)‖ < 1 :=
  lt_of_le_of_ne (norm_le_one_of_closedUnitBall x) (fun h => hx ((mem_ballBdry_iff x).mpr h))

/-- Explicit elementary ball point-push homeomorphism on `ClosedUnitBall n` (works for all `n`):
given `c` and `r > 0` with `closedBall c r ⊆ Dⁿ` and `p ∈ ball c r`, constructs a homeomorphism
`h : Dⁿ ≃ₜ Dⁿ` sending `c ↦ p`, fixing `{x | dist x c ≥ r}` pointwise, and moving both `h` and
`h⁻¹` by at most `dist p c`. -/
theorem exists_pointPush_closedUnitBall {n : ℕ}
    (c : ClosedUnitBall n) {r : ℝ} (hr : 0 < r)
    (hball_sub : Metric.closedBall (c : Euc n) r ⊆ ClosedUnitBall n)
    (p : ClosedUnitBall n) (hp : dist p c < r) :
    ∃ h : ClosedUnitBall n ≃ₜ ClosedUnitBall n,
      h c = p ∧
      (∀ x : ClosedUnitBall n, r ≤ dist x c → h x = x) ∧
      (∀ x : ClosedUnitBall n, dist (h x) x ≤ dist p c) ∧
      (∀ x : ClosedUnitBall n, dist (h.symm x) x ≤ dist p c) := by
  have hp_norm : ‖(p : Euc n) - (c : Euc n)‖ < r := by
    simpa [Subtype.dist_eq, dist_eq_norm] using hp
  let α : Euc n → ℝ := fun x => max (1 - ‖x - (c : Euc n)‖ / r) 0
  let φVal : Euc n → Euc n := fun x => x + α x • ((p : Euc n) - (c : Euc n))
  have hα_nonneg : ∀ x, 0 ≤ α x := fun x => le_max_right _ _
  have hα_le_one : ∀ x, α x ≤ 1 := fun x =>
    max_le (by have : 0 ≤ ‖x - (c : Euc n)‖ / r := div_nonneg (norm_nonneg _) hr.le; linarith)
      zero_le_one
  have hφ_mem_closedBall : ∀ x ∈ Metric.closedBall (c : Euc n) r,
      φVal x ∈ Metric.closedBall (c : Euc n) r := by
    intro x hx
    have hxc : ‖x - (c : Euc n)‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have h1 : 0 ≤ 1 - ‖x - (c : Euc n)‖ / r := by
      have : ‖x - (c : Euc n)‖ / r ≤ 1 := (div_le_one hr).mpr hxc
      linarith
    have hαeq : α x = 1 - ‖x - (c : Euc n)‖ / r := max_eq_left h1
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : φVal x - (c : Euc n) =
        (x - (c : Euc n)) + (1 - ‖x - (c : Euc n)‖ / r) • ((p : Euc n) - (c : Euc n)) := by
      simp only [φVal, hαeq]; abel
    rw [hsub]
    calc
      ‖(x - (c : Euc n)) + (1 - ‖x - (c : Euc n)‖ / r) • ((p : Euc n) - (c : Euc n))‖
        ≤ ‖x - (c : Euc n)‖ + ‖(1 - ‖x - (c : Euc n)‖ / r) • ((p : Euc n) - (c : Euc n))‖ :=
          norm_add_le _ _
      _ = ‖x - (c : Euc n)‖ + (1 - ‖x - (c : Euc n)‖ / r) * ‖(p : Euc n) - (c : Euc n)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1]
      _ ≤ ‖x - (c : Euc n)‖ + (1 - ‖x - (c : Euc n)‖ / r) * r := by
          gcongr
      _ = r := by field_simp [hr.ne']; ring
  have hφ_out : ∀ x : Euc n, r ≤ ‖x - (c : Euc n)‖ → φVal x = x := by
    intro x hx
    have hle : 1 - ‖x - (c : Euc n)‖ / r ≤ 0 := by
      have : 1 ≤ ‖x - (c : Euc n)‖ / r := (one_le_div hr).mpr hx
      linarith
    simp [φVal, α, max_eq_right hle]
  have hφ_mem : ∀ x : ClosedUnitBall n, φVal x.1 ∈ ClosedUnitBall n := by
    intro x
    by_cases hx : ‖x.1 - (c : Euc n)‖ ≤ r
    · exact hball_sub (hφ_mem_closedBall x.1 (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx))
    · push Not at hx
      rw [hφ_out x.1 hx.le]
      exact x.2
  let φ : ClosedUnitBall n → ClosedUnitBall n := fun x => ⟨φVal x.1, hφ_mem x⟩
  have hφ_cont : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    have hα_cont : Continuous (fun x : ClosedUnitBall n => α x.1) :=
      ((continuous_const.sub (((continuous_subtype_val.sub continuous_const).norm).div_const r)).max
        continuous_const)
    exact continuous_subtype_val.add (hα_cont.smul continuous_const)
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have hval : φVal x.1 = φVal y.1 := congrArg Subtype.val hxy
    have hdiff : x.1 - y.1 = (α y.1 - α x.1) • ((p : Euc n) - (c : Euc n)) := by
      have h1 : x.1 + α x.1 • ((p : Euc n) - (c : Euc n)) =
          y.1 + α y.1 • ((p : Euc n) - (c : Euc n)) := hval
      rw [sub_smul]
      calc
        x.1 - y.1
          = (x.1 + α x.1 • ((p : Euc n) - (c : Euc n))) - y.1 -
              α x.1 • ((p : Euc n) - (c : Euc n)) := by abel
        _ = (y.1 + α y.1 • ((p : Euc n) - (c : Euc n))) - y.1 -
              α x.1 • ((p : Euc n) - (c : Euc n)) := by rw [h1]
        _ = α y.1 • ((p : Euc n) - (c : Euc n)) - α x.1 • ((p : Euc n) - (c : Euc n)) := by abel
    have hα_lip : |α y.1 - α x.1| ≤ ‖x.1 - y.1‖ / r := by
      have h1 : |max (1 - ‖y.1 - c.1‖ / r) 0 - max (1 - ‖x.1 - c.1‖ / r) 0| ≤
          |(1 - ‖y.1 - c.1‖ / r) - (1 - ‖x.1 - c.1‖ / r)| := abs_max_sub_max_le_abs _ _ 0
      have h2 : (1 - ‖y.1 - c.1‖ / r) - (1 - ‖x.1 - c.1‖ / r) =
          (‖x.1 - c.1‖ - ‖y.1 - c.1‖) / r := by ring
      rw [h2, abs_div, abs_of_pos hr] at h1
      have h3 : |‖x.1 - c.1‖ - ‖y.1 - c.1‖| ≤ ‖(x.1 - c.1) - (y.1 - c.1)‖ :=
        abs_norm_sub_norm_le _ _
      have h4 : (x.1 - c.1) - (y.1 - c.1) = x.1 - y.1 := by abel
      rw [h4] at h3
      exact le_trans h1 (div_le_div_of_nonneg_right h3 hr.le)
    have hnorm : ‖x.1 - y.1‖ ≤ ‖x.1 - y.1‖ * (‖(p : Euc n) - (c : Euc n)‖ / r) := by
      calc
        ‖x.1 - y.1‖ = ‖(α y.1 - α x.1) • ((p : Euc n) - (c : Euc n))‖ := by rw [hdiff]
        _ = |α y.1 - α x.1| * ‖(p : Euc n) - (c : Euc n)‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ (‖x.1 - y.1‖ / r) * ‖(p : Euc n) - (c : Euc n)‖ :=
            mul_le_mul_of_nonneg_right hα_lip (norm_nonneg _)
        _ = ‖x.1 - y.1‖ * (‖(p : Euc n) - (c : Euc n)‖ / r) := by ring
    have hratio_lt : ‖(p : Euc n) - (c : Euc n)‖ / r < 1 := (div_lt_one hr).mpr hp_norm
    have hzero : ‖x.1 - y.1‖ = 0 := by nlinarith [norm_nonneg (x.1 - y.1)]
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hzero))
  have hφ_surj : Function.Surjective φ := by
    intro y
    by_cases hy : r ≤ ‖y.1 - (c : Euc n)‖
    · refine ⟨y, Subtype.ext (hφ_out y.1 hy)⟩
    · push Not at hy
      let g : ℝ → ℝ := fun t => ‖(y.1 - (c : Euc n)) - (1 - t) • ((p : Euc n) - (c : Euc n))‖ - t * r
      have hg_cont : Continuous g :=
        (continuous_const.sub ((continuous_const.sub continuous_id).smul continuous_const)).norm.sub
          (continuous_id.mul continuous_const)
      have hg0 : 0 ≤ g 0 := by
        dsimp [g]
        simp [norm_nonneg]
      have hg1 : g 1 ≤ 0 := by
        dsimp [g]
        simp only [sub_self, zero_smul, sub_zero, one_mul]
        linarith
      have h0_mem : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := ⟨hg1, hg0⟩
      obtain ⟨t, ht_Icc, hgt⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hg_cont.continuousOn h0_mem
      have htnorm : ‖(y.1 - (c : Euc n)) - (1 - t) • ((p : Euc n) - (c : Euc n))‖ = t * r :=
        sub_eq_zero.mp hgt
      let xVal : Euc n := y.1 - (1 - t) • ((p : Euc n) - (c : Euc n))
      have hx_sub : xVal - (c : Euc n) =
          (y.1 - (c : Euc n)) - (1 - t) • ((p : Euc n) - (c : Euc n)) := by
        simp only [xVal]; abel
      have hx_norm : ‖xVal - (c : Euc n)‖ = t * r := by rw [hx_sub, htnorm]
      have hx_le_r : ‖xVal - (c : Euc n)‖ ≤ r := by
        rw [hx_norm]; nlinarith [ht_Icc.2, hr]
      have hx_mem : xVal ∈ ClosedUnitBall n :=
        hball_sub (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx_le_r)
      refine ⟨⟨xVal, hx_mem⟩, Subtype.ext ?_⟩
      show φVal xVal = y.1
      have hαx : α xVal = 1 - t := by
        dsimp [α]
        rw [hx_norm, mul_div_cancel_right₀ t hr.ne']
        exact max_eq_left (sub_nonneg.mpr ht_Icc.2)
      simp only [φVal, hαx, xVal, sub_add_cancel]
  let h : ClosedUnitBall n ≃ₜ ClosedUnitBall n :=
    hφ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)
  have hdist : ∀ x : ClosedUnitBall n, dist (h x) x ≤ dist p c := by
    intro x
    change dist (φVal x.1) x.1 ≤ dist p.1 c.1
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : φVal x.1 - x.1 = α x.1 • ((p : Euc n) - (c : Euc n)) := by
      simp only [φVal, add_sub_cancel_left]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα_nonneg x.1)]
    calc
      α x.1 * ‖(p : Euc n) - (c : Euc n)‖ ≤ 1 * ‖(p : Euc n) - (c : Euc n)‖ :=
        mul_le_mul_of_nonneg_right (hα_le_one x.1) (norm_nonneg _)
      _ = ‖(p : Euc n) - (c : Euc n)‖ := one_mul _
  refine ⟨h, ?_, ?_, hdist, ?_⟩
  · apply Subtype.ext
    change φVal c.1 = p.1
    simp [φVal, α]
  · intro x hx
    apply Subtype.ext
    exact hφ_out x.1 (by simpa [Subtype.dist_eq, dist_eq_norm] using hx)
  · intro y
    have := hdist (h.symm y)
    rwa [h.apply_symm_apply, dist_comm] at this

private lemma dense_preimage_homeomorph {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) {s : Set β} (hs : Dense s) : Dense (e ⁻¹' s) := by
  intro x
  rw [← e.preimage_closure, hs.closure_eq]
  exact Set.mem_univ x

/-- BKKPR Lemma 10.12 (General Position Lemma on `ClosedUnitBall n`): given a closed set `G`
containing `∂Dⁿ` and countable nowhere dense sets `P, Q ⊆ Dⁿ \ G`, for every `η > 0` there is a
homeomorphism `h : Dⁿ ≃ₜ Dⁿ` fixing `G` pointwise, within `η` of the identity, such that `h '' P`
and `Q` are mutually separated. -/
theorem general_position_lemma {n : ℕ}
    (G : Set (ClosedUnitBall n)) (hG_closed : IsClosed G)
    (hG_bdry : BallBdry n ⊆ G)
    (P Q : Set (ClosedUnitBall n))
    (hPG : Disjoint P G) (hQG : Disjoint Q G)
    (hP_count : P.Countable) (hQ_count : Q.Countable)
    (hP_nd : IsNowhereDense P) (hQ_nd : IsNowhereDense Q)
    {η : ℝ} (hη : 0 < η) :
    ∃ h : ClosedUnitBall n ≃ₜ ClosedUnitBall n,
      (∀ x ∈ G, h x = x) ∧
      (∀ x, dist (h x) x < η) ∧
      MutuallySeparated (h '' P) Q := by
  let W : ClosedUnitBall n → Set (ClosedUnitBall n) → Set (HomeoRel (ClosedUnitBall n) G) :=
    fun x₀ K => {h | h.toHomeomorph x₀ ∉ closure K}
  have hW_open : ∀ x₀ K, IsOpen (W x₀ K) := fun x₀ K =>
    isClosed_closure.isOpen_compl.preimage (HomeoRel.continuous_eval x₀)
  have hW_dense : ∀ x₀ ∉ G, ∀ K, IsNowhereDense K → Dense (W x₀ K) := by
    intro x₀ hx₀G K hK_nd f
    rw [Metric.mem_closure_iff]
    intro δ hδ
    let y₀ : ClosedUnitBall n := f.toHomeomorph x₀
    have hy₀G : y₀ ∉ G := by
      intro hyG
      have hfix := f.fix y₀ hyG
      have heq : x₀ = y₀ := f.toHomeomorph.injective (by simpa [y₀] using hfix.symm)
      exact hx₀G (heq ▸ hyG)
    have hy₀_norm : ‖(y₀ : Euc n)‖ < 1 :=
      norm_lt_one_of_notMem_ballBdry (fun hb => hy₀G (hG_bdry hb))
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hG_closed.isOpen_compl y₀ hy₀G
    let r₂ : ℝ := (1 - ‖(y₀ : Euc n)‖) / 2
    have hr₂ : 0 < r₂ := by dsimp [r₂]; linarith
    have hf_symm_uc : UniformContinuous f.toHomeomorph.symm :=
      CompactSpace.uniformContinuous_of_continuous f.toHomeomorph.symm.continuous
    obtain ⟨r₃, hr₃, hr₃_uc⟩ := Metric.uniformContinuous_iff.mp hf_symm_uc (δ / 2) (half_pos hδ)
    let r : ℝ := min (min r₁ r₂) (min (δ / 2) r₃)
    have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (lt_min (half_pos hδ) hr₃)
    have hball_sub : Metric.closedBall (y₀ : Euc n) r ⊆ ClosedUnitBall n := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      rw [Metric.mem_closedBall, dist_zero_right]
      have hr_le : r ≤ r₂ := le_trans (min_le_left _ _) (min_le_right _ _)
      have htri : ‖z‖ ≤ ‖z - (y₀ : Euc n)‖ + ‖(y₀ : Euc n)‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - (y₀ : Euc n)) (y₀ : Euc n)
      dsimp [r₂] at hr_le
      linarith
    have hball_not_sub : ¬ Metric.ball y₀ r ⊆ closure K := by
      intro hsub
      have hy₀_int : y₀ ∈ interior (closure K) :=
        interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self hr)
      rw [hK_nd] at hy₀_int
      exact hy₀_int
    obtain ⟨p, hp_ball, hp_not⟩ := Set.not_subset.mp hball_not_sub
    have hp_dist : dist p y₀ < r := Metric.mem_ball.mp hp_ball
    obtain ⟨φ, hφ_c, hφ_fix, hφ_dist, hφ_symm_dist⟩ :=
      exists_pointPush_closedUnitBall y₀ hr hball_sub p hp_dist
    have hφ_fixG : ∀ x ∈ G, φ x = x := by
      intro x hxG
      apply hφ_fix
      by_contra hlt
      push Not at hlt
      have hx_r₁ : dist x y₀ < r₁ :=
        lt_of_lt_of_le hlt (le_trans (min_le_left _ _) (min_le_left _ _))
      exact hball₁ (Metric.mem_ball.mpr hx_r₁) hxG
    let φRel : HomeoRel (ClosedUnitBall n) G := ⟨φ, hφ_fixG⟩
    let h : HomeoRel (ClosedUnitBall n) G := f.trans φRel
    refine ⟨h, ?_, ?_⟩
    · show h.toHomeomorph x₀ ∉ closure K
      change φ (f.toHomeomorph x₀) ∉ closure K
      simpa [y₀, hφ_c] using hp_not
    · rw [dist_comm, HomeoRel.dist_eq]
      have h1 : dist h.toCont f.toCont < δ / 2 := by
        rw [ContinuousMap.dist_lt_iff (half_pos hδ)]
        intro x
        change dist (φ (f.toHomeomorph x)) (f.toHomeomorph x) < δ / 2
        have hle := hφ_dist (f.toHomeomorph x)
        have hr_le : r ≤ δ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith
      have h2 : dist h.invCont f.invCont < δ / 2 := by
        rw [ContinuousMap.dist_lt_iff (half_pos hδ)]
        intro y
        change dist (f.toHomeomorph.symm (φ.symm y)) (f.toHomeomorph.symm y) < δ / 2
        apply hr₃_uc
        have hle := hφ_symm_dist y
        have hr_le : r ≤ r₃ := le_trans (min_le_right _ _) (min_le_right _ _)
        linarith
      linarith
  have : Countable P := hP_count.to_subtype
  have : Countable Q := hQ_count.to_subtype
  let U : P ⊕ Q → Set (HomeoRel (ClosedUnitBall n) G)
    | Sum.inl c => W c.1 Q
    | Sum.inr d => HomeoRel.symmHomeo ⁻¹' W d.1 P
  have hU_open : ∀ i, IsOpen (U i) := by
    rintro (c | d)
    · exact hW_open c.1 Q
    · exact (hW_open d.1 P).preimage HomeoRel.symmHomeo.continuous
  have hU_dense : ∀ i, Dense (U i) := by
    rintro (c | d)
    · exact hW_dense c.1 (Set.disjoint_left.mp hPG c.2) Q hQ_nd
    · exact dense_preimage_homeomorph HomeoRel.symmHomeo
        (hW_dense d.1 (Set.disjoint_left.mp hQG d.2) P hP_nd)
  have hdense : Dense (⋂ i, U i) := dense_iInter_of_isOpen hU_open hU_dense
  obtain ⟨h, hh_inter, hh_dist⟩ :=
    Metric.mem_closure_iff.mp (hdense (HomeoRel.refl G)) η hη
  refine ⟨h.toHomeomorph, h.fix, ?_, ?_, ?_⟩
  · intro x
    have h1 : dist (h.toHomeomorph x) x ≤ dist h.toCont (HomeoRel.refl G).toCont :=
      ContinuousMap.dist_apply_le_dist (f := h.toCont) (g := (HomeoRel.refl G).toCont) x
    have h2 : dist h.toCont (HomeoRel.refl G).toCont ≤ dist h (HomeoRel.refl G) :=
      HomeoRel.dist_toCont_le h (HomeoRel.refl G)
    rw [dist_comm] at hh_dist
    linarith
  · rw [Set.disjoint_left]
    rintro _ ⟨c, hcP, rfl⟩ hcQ
    exact (Set.mem_iInter.mp hh_inter (Sum.inl ⟨c, hcP⟩)) hcQ
  · rw [Set.disjoint_left]
    intro d hd_cl hdQ
    have hd_mem : h.toHomeomorph.symm d ∈ closure P := by
      rw [← h.toHomeomorph.image_closure] at hd_cl
      rcases hd_cl with ⟨p, hp, hpd⟩
      rwa [← hpd, h.toHomeomorph.symm_apply_apply]
    exact (Set.mem_iInter.mp hh_inter (Sum.inr ⟨d, hdQ⟩)) hd_mem

/-! ## Section 3: Balls, Nowhere Density Helpers, Radial Stretching, and Alexander Trick -/

lemma exists_mem_Ioo_notMem_of_countable {a b : ℝ} (hab : a < b) {S : Set ℝ} (hS : S.Countable) :
    ∃ r ∈ Set.Ioo a b, r ∉ S := by
  have : Countable S := hS.to_subtype
  have hdense : Dense (⋂ s : S, ({s.1}ᶜ : Set ℝ)) :=
    dense_iInter_of_isOpen (fun _ => isOpen_compl_singleton)
      (fun s => dense_compl_singleton s.1)
  obtain ⟨r, hr_Ioo, hr_mem⟩ :=
    hdense.inter_open_nonempty (Set.Ioo a b) isOpen_Ioo ⟨(a + b) / 2, by linarith, by linarith⟩
  exact ⟨r, hr_Ioo, fun hrS => (Set.mem_iInter.mp hr_mem ⟨r, hrS⟩) rfl⟩

lemma countable_singularValues_of_isNull {X Y : Type*} [MetricSpace X] [CompactSpace X]
    {f : X → Y}
    (hnull : IsNullCollection {S : Set X | ∃ y ∈ SingularValues f, S = f ⁻¹' {y}}) :
    (SingularValues f).Countable := by
  have heq : SingularValues f =
      ⋃ k : ℕ, {y ∈ SingularValues f | 1 / ((k : ℝ) + 1) < Metric.diam (f ⁻¹' {y})} := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hy
      rcases hy with ⟨x₁, hx₁, x₂, hx₂, hne⟩
      have hpos : 0 < Metric.diam (f ⁻¹' {y}) :=
        lt_of_lt_of_le (dist_pos.mpr hne)
          (Metric.dist_le_diam_of_mem Metric.isBounded_of_compactSpace hx₁ hx₂)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      exact ⟨k, ⟨x₁, hx₁, x₂, hx₂, hne⟩, hk⟩
    · rintro ⟨_, hy, _⟩
      exact hy
  rw [heq]
  refine Set.countable_iUnion fun k => ?_
  let A_k : Set Y := {y ∈ SingularValues f | 1 / ((k : ℝ) + 1) < Metric.diam (f ⁻¹' {y})}
  have hfin : {S ∈ {S : Set X | ∃ y ∈ SingularValues f, S = f ⁻¹' {y}} |
      1 / ((k : ℝ) + 1) < Metric.diam S}.Finite := hnull _ (by positivity)
  have himg_fin : ((fun y : Y => f ⁻¹' {y}) '' A_k).Finite := by
    refine hfin.subset ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy.1, rfl⟩, hy.2⟩
  have hinj : Set.InjOn (fun y : Y => f ⁻¹' {y}) A_k := by
    intro y₁ hy₁ y₂ hy₂ hEq
    rcases hy₁.1 with ⟨x₁, hx₁, -⟩
    have hEq' : f ⁻¹' {y₁} = f ⁻¹' {y₂} := hEq
    have hx₂ : x₁ ∈ f ⁻¹' {y₂} := hEq' ▸ hx₁
    exact hx₁.symm.trans hx₂
  exact (Set.Finite.of_finite_image himg_fin hinj).countable

lemma isNowhereDense_mono {Z : Type*} [TopologicalSpace Z] {A B : Set Z}
    (hB : IsNowhereDense B) (hAB : A ⊆ B) : IsNowhereDense A := by
  rw [IsNowhereDense, Set.eq_empty_iff_forall_notMem]
  intro x hx
  have hx' : x ∈ interior (closure B) := interior_mono (closure_mono hAB) hx
  rw [hB] at hx'
  exact hx'

lemma isNowhereDense_image_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) {A : Set X} (hA : IsNowhereDense A) : IsNowhereDense (h '' A) := by
  rw [IsNowhereDense, ← h.image_closure, ← h.image_interior, hA, Set.image_empty]

lemma isNowhereDense_image_val_of_isClosed {Z : Type*} [TopologicalSpace Z] {V : Set Z}
    (hV : IsClosed V) {K : Set V} (hK : IsNowhereDense K) :
    IsNowhereDense (((↑) : V → Z) '' K) := by
  rw [IsNowhereDense, Set.eq_empty_iff_forall_notMem]
  intro z hz
  have hz_cl : z ∈ closure (((↑) : V → Z) '' K) := interior_subset hz
  have hsubV : closure (((↑) : V → Z) '' K) ⊆ V :=
    closure_minimal (fun _ ⟨x, _, hx⟩ => hx ▸ x.2) hV
  let x : V := ⟨z, hsubV hz_cl⟩
  have hopen : IsOpen (((↑) : V → Z) ⁻¹' interior (closure (((↑) : V → Z) '' K))) :=
    isOpen_interior.preimage continuous_subtype_val
  have hsub_cl : ((↑) : V → Z) ⁻¹' interior (closure (((↑) : V → Z) '' K)) ⊆ closure K := by
    intro w hw
    have hw_cl : w.1 ∈ closure (((↑) : V → Z) '' K) := interior_subset hw
    rw [Topology.IsInducing.subtypeVal'.closure_eq_preimage_closure_image]
    exact hw_cl
  have hx_int : x ∈ interior (closure K) := interior_maximal hsub_cl hopen hz
  rw [hK] at hx_int
  exact hx_int

lemma interior_closedBall_closedUnitBall {n : ℕ} (a : ClosedUnitBall n) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall (a : Euc n) r ⊆ OpenUnitBall n) :
    interior (Metric.closedBall a r : Set (ClosedUnitBall n)) = Metric.ball a r := by
  apply Set.Subset.antisymm
  · intro x hx
    have hx_le : dist x a ≤ r := Metric.mem_closedBall.mp (interior_subset hx)
    refine Metric.mem_ball.mpr (lt_of_le_of_ne hx_le ?_)
    intro heq
    have hx_open : ‖(x : Euc n)‖ < 1 := by
      have hx_mem : (x : Euc n) ∈ Metric.closedBall (a : Euc n) r := by
        simpa [Metric.mem_closedBall, Subtype.dist_eq] using hx_le
      simpa [OpenUnitBall, Metric.mem_ball, dist_zero_right] using hsub hx_mem
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    let t : ℝ := min (δ / (2 * r)) ((1 - ‖(x : Euc n)‖) / (2 * r))
    have ht_pos : 0 < t := lt_min (by positivity) (div_pos (by linarith) (by positivity))
    let yVal : Euc n := (x : Euc n) + t • ((x : Euc n) - (a : Euc n))
    have hxa_norm : ‖(x : Euc n) - (a : Euc n)‖ = r := by
      simpa [Subtype.dist_eq, dist_eq_norm] using heq
    have hy_mem : yVal ∈ ClosedUnitBall n := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have ht_le : t ≤ (1 - ‖(x : Euc n)‖) / (2 * r) := min_le_right _ _
      calc
        ‖yVal‖ ≤ ‖(x : Euc n)‖ + ‖t • ((x : Euc n) - (a : Euc n))‖ := norm_add_le _ _
        _ = ‖(x : Euc n)‖ + t * r := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hxa_norm]
        _ ≤ ‖(x : Euc n)‖ + (1 - ‖(x : Euc n)‖) / 2 := by
            have : t * r ≤ (1 - ‖(x : Euc n)‖) / 2 := by
              have hmul := mul_le_mul_of_nonneg_right ht_le hr.le
              have hcancel : (1 - ‖(x : Euc n)‖) / (2 * r) * r = (1 - ‖(x : Euc n)‖) / 2 := by
                field_simp [hr.ne']
              linarith
            linarith
        _ ≤ 1 := by linarith
    let y : ClosedUnitBall n := ⟨yVal, hy_mem⟩
    have hy_ball : y ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
      have hsub_y : yVal - (x : Euc n) = t • ((x : Euc n) - (a : Euc n)) := by
        simp only [yVal, add_sub_cancel_left]
      rw [hsub_y, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hxa_norm]
      have ht_le : t ≤ δ / (2 * r) := min_le_left _ _
      have hmul := mul_le_mul_of_nonneg_right ht_le hr.le
      have hcancel : δ / (2 * r) * r = δ / 2 := by field_simp [hr.ne']
      linarith
    have hy_in : dist y a ≤ r := Metric.mem_closedBall.mp (interior_subset (hball hy_ball))
    have hy_dist : dist y a = (1 + t) * r := by
      rw [Subtype.dist_eq, dist_eq_norm]
      have hya : yVal - (a : Euc n) = (1 + t) • ((x : Euc n) - (a : Euc n)) := by
        simp only [yVal, add_smul, one_smul]; abel
      rw [hya, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hxa_norm]
    rw [hy_dist] at hy_in
    nlinarith
  · exact interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball

lemma frontier_closedBall_closedUnitBall {n : ℕ} (a : ClosedUnitBall n) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall (a : Euc n) r ⊆ OpenUnitBall n) :
    frontier (Metric.closedBall a r : Set (ClosedUnitBall n)) = Metric.sphere a r := by
  rw [frontier, Metric.isClosed_closedBall.closure_eq,
    interior_closedBall_closedUnitBall a hr hsub]
  ext x
  simp only [Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, Metric.mem_sphere, not_lt]
  exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨h.le, h.ge⟩⟩

lemma closure_ball_closedUnitBall {n : ℕ} (a : ClosedUnitBall n) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall (a : Euc n) r ⊆ OpenUnitBall n) :
    closure (Metric.ball a r : Set (ClosedUnitBall n)) = Metric.closedBall a r := by
  apply Set.Subset.antisymm
  · exact closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hxa : x = a
    · subst hxa
      exact ⟨x, Metric.mem_ball_self hr, by simpa using hε⟩
    · have hpos : 0 < dist x a := dist_pos.mpr hxa
      have hle : dist x a ≤ r := Metric.mem_closedBall.mp hx
      let t : ℝ := min (1 / 2) (ε / (2 * dist x a))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
      have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      let yVal : Euc n := (a : Euc n) + (1 - t) • ((x : Euc n) - (a : Euc n))
      have hy_dist : ‖yVal - (a : Euc n)‖ = (1 - t) * dist x a := by
        rw [show yVal - (a : Euc n) = (1 - t) • ((x : Euc n) - (a : Euc n)) by simp [yVal],
          norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), Subtype.dist_eq, dist_eq_norm]
      have hy_ball_euc : yVal ∈ Metric.closedBall (a : Euc n) r := by
        rw [Metric.mem_closedBall, dist_eq_norm, hy_dist]
        nlinarith
      let y : ClosedUnitBall n := ⟨yVal, Metric.ball_subset_closedBall (hsub hy_ball_euc)⟩
      refine ⟨y, ?_, ?_⟩
      · rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, hy_dist]
        nlinarith
      · rw [Subtype.dist_eq, dist_eq_norm]
        have hxy : (x : Euc n) - yVal = t • ((x : Euc n) - (a : Euc n)) := by
          simp only [yVal, sub_smul, one_smul]; abel
        rw [hxy, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
        have ht_le : t ≤ ε / (2 * dist x a) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_right ht_le hpos.le
        have hcancel : ε / (2 * dist x a) * dist x a = ε / 2 := by field_simp [hpos.ne']
        have hnorm_eq : ‖(x : Euc n) - (a : Euc n)‖ = dist x a := by
          rw [Subtype.dist_eq, dist_eq_norm]
        rw [hnorm_eq]
        linarith

lemma isNowhereDense_preimage_val_closedBall {n : ℕ} (a : ClosedUnitBall n) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall (a : Euc n) r ⊆ OpenUnitBall n)
    {S : Set (ClosedUnitBall n)} (hS : IsNowhereDense S) :
    IsNowhereDense (((↑) : ↥(Metric.closedBall a r) → ClosedUnitBall n) ⁻¹' S) := by
  let V : Set (ClosedUnitBall n) := Metric.closedBall a r
  rw [IsNowhereDense, Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨W, hW_open, hW_eq⟩ :=
    isOpen_induced_iff.mp (isOpen_interior (s := closure (((↑) : V → ClosedUnitBall n) ⁻¹' S)))
  have hxW : x.1 ∈ W := by
    have : x ∈ ((↑) : V → ClosedUnitBall n) ⁻¹' W := hW_eq.symm ▸ hx
    exact this
  have hx_cl : x.1 ∈ closure (Metric.ball a r : Set (ClosedUnitBall n)) := by
    rw [closure_ball_closedUnitBall a hr hsub]; exact x.2
  obtain ⟨z, hzW, hz_ball⟩ := mem_closure_iff.mp hx_cl W hW_open hxW
  have hopen_int : IsOpen (W ∩ Metric.ball a r) := hW_open.inter Metric.isOpen_ball
  have hsub_clS : W ∩ Metric.ball a r ⊆ closure S := by
    intro w ⟨hwW, hw_ball⟩
    let wV : V := ⟨w, Metric.ball_subset_closedBall hw_ball⟩
    have hw_int : wV ∈ interior (closure (((↑) : V → ClosedUnitBall n) ⁻¹' S)) := by
      rw [← hW_eq]; exact hwW
    have hw_cl : wV ∈ closure (((↑) : V → ClosedUnitBall n) ⁻¹' S) := interior_subset hw_int
    rw [Topology.IsInducing.subtypeVal'.closure_eq_preimage_closure_image] at hw_cl
    exact closure_mono (Set.image_preimage_subset _ _) hw_cl
  have hz_int : z ∈ interior (closure S) := interior_maximal hsub_clS hopen_int ⟨hzW, hz_ball⟩
  rw [hS] at hz_int
  exact hz_int

/-- Affine scaling homeomorphism `Dⁿ ≃ₜ closedBall a r` mapping `∂Dⁿ` onto `sphere a r`. -/
noncomputable def affineBallHomeo {n : ℕ} (a : ClosedUnitBall n) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall (a : Euc n) r ⊆ ClosedUnitBall n) :
    ClosedUnitBall n ≃ₜ ↥(Metric.closedBall a r) where
  toFun x :=
    ⟨⟨(a : Euc n) + r • (x : Euc n), hsub (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hr]
      have hx := norm_le_one_of_closedUnitBall x
      nlinarith)⟩, by
      rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hr]
      have hx := norm_le_one_of_closedUnitBall x
      nlinarith⟩
  invFun y :=
    ⟨r⁻¹ • ((y.1 : Euc n) - (a : Euc n)), by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr)]
      have hy : ‖(y.1 : Euc n) - (a : Euc n)‖ ≤ r := by
        have h' : dist y.1 a ≤ r := Metric.mem_closedBall.mp y.2
        rwa [Subtype.dist_eq, dist_eq_norm] at h'
      calc
        r⁻¹ * ‖(y.1 : Euc n) - (a : Euc n)‖ ≤ r⁻¹ * r := by gcongr
        _ = 1 := inv_mul_cancel₀ hr.ne'⟩
  left_inv x := by
    apply Subtype.ext
    simp [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne']
  right_inv y := by
    apply Subtype.ext; apply Subtype.ext
    simp [smul_smul, mul_inv_cancel₀ hr.ne']
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_const.add (Continuous.const_smul continuous_subtype_val r)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact Continuous.const_smul
      ((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const) r⁻¹

lemma affineBallHomeo_mem_sphere_iff {n : ℕ} (a : ClosedUnitBall n) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall (a : Euc n) r ⊆ ClosedUnitBall n) (x : ClosedUnitBall n) :
    (affineBallHomeo a hr hsub x).1 ∈ Metric.sphere a r ↔ x ∈ BallBdry n := by
  rw [Metric.mem_sphere, Subtype.dist_eq, dist_eq_norm, mem_ballBdry_iff]
  change ‖((a : Euc n) + r • (x : Euc n)) - (a : Euc n)‖ = r ↔ ‖(x : Euc n)‖ = 1
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  constructor
  · intro h; nlinarith
  · intro h; rw [h, mul_one]

/-- Exit radius `ρ(a, u) > 0` where the ray `t ↦ a + t • u` hits `UnitSphere n`. -/
private noncomputable def rayExitRadius {n : ℕ} (a : Euc n) (u : UnitSphere n) : ℝ :=
  -inner ℝ a (u : Euc n) + Real.sqrt ((inner ℝ a (u : Euc n)) ^ 2 + (1 - ‖a‖ ^ 2))

/-- Underlying radial stretching function on `Euc n`. -/
private noncomputable def radialStretchVal {n : ℕ} (a : Euc n) (r_U r_V : ℝ) (x : Euc n) : Euc n :=
  if hx : x = a then a
  else
    let u := unitDir a x hx
    let t := ‖x - a‖
    let s := t + max (t - r_U) 0 * ((rayExitRadius a u - r_V) / (r_V - r_U))
    a + s • (u : Euc n)

private lemma rayExitRadius_sq {n : ℕ} (a : Euc n) (u : UnitSphere n) (t : ℝ) :
    ‖a + t • (u : Euc n)‖ ^ 2 =
      (t + inner ℝ a (u : Euc n)) ^ 2 -
        ((inner ℝ a (u : Euc n)) ^ 2 + (1 - ‖a‖ ^ 2)) + 1 := by
  rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, norm_unitSphere, mul_one,
    sq_abs]
  ring

private lemma rayExitRadius_le_iff {n : ℕ} {a : Euc n} (ha : ‖a‖ < 1) (u : UnitSphere n)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖a + t • (u : Euc n)‖ ≤ 1 ↔ t ≤ rayExitRadius a u := by
  set b := inner ℝ a (u : Euc n)
  set D := Real.sqrt (b ^ 2 + (1 - ‖a‖ ^ 2))
  have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by nlinarith)
  have hD2 : D ^ 2 = b ^ 2 + (1 - ‖a‖ ^ 2) := Real.sq_sqrt (by nlinarith)
  have hDb : |b| < D := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg b) (by linarith)
  have htb : -D < t + b := by linarith [neg_le_abs b]
  change ‖a + t • (u : Euc n)‖ ≤ 1 ↔ t ≤ -b + D
  constructor
  · intro hle
    have hsq : ‖a + t • (u : Euc n)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (a + t • (u : Euc n))]
    rw [rayExitRadius_sq a u t, ← hD2] at hsq
    have : (t + b) ^ 2 ≤ D ^ 2 := by linarith
    nlinarith
  · intro hle
    have hsq : (t + b) ^ 2 ≤ D ^ 2 := by nlinarith
    have hnorm_sq : ‖a + t • (u : Euc n)‖ ^ 2 ≤ 1 := by
      rw [rayExitRadius_sq a u t, ← hD2]; linarith
    nlinarith [norm_nonneg (a + t • (u : Euc n))]

private lemma rayExitRadius_eq_iff {n : ℕ} {a : Euc n} (ha : ‖a‖ < 1) (u : UnitSphere n)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖a + t • (u : Euc n)‖ = 1 ↔ t = rayExitRadius a u := by
  set b := inner ℝ a (u : Euc n)
  set D := Real.sqrt (b ^ 2 + (1 - ‖a‖ ^ 2))
  have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by nlinarith)
  have hD2 : D ^ 2 = b ^ 2 + (1 - ‖a‖ ^ 2) := Real.sq_sqrt (by nlinarith)
  have hDb : |b| < D := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg b) (by linarith)
  have htb : -D < t + b := by linarith [neg_le_abs b]
  change ‖a + t • (u : Euc n)‖ = 1 ↔ t = -b + D
  constructor
  · intro h
    have hsq : ‖a + t • (u : Euc n)‖ ^ 2 = 1 := by rw [h]; norm_num
    rw [rayExitRadius_sq a u t, ← hD2] at hsq
    have : (t + b) ^ 2 = D ^ 2 := by linarith
    nlinarith
  · intro h
    have hsq : ‖a + t • (u : Euc n)‖ ^ 2 = 1 := by
      rw [rayExitRadius_sq a u t, ← hD2, h]; ring
    nlinarith [norm_nonneg (a + t • (u : Euc n))]

private lemma rayExitRadius_gt_of_closedBall_sub {n : ℕ} {a : Euc n} {r_V : ℝ} (hrV : 0 < r_V)
    (hsub : Metric.closedBall a r_V ⊆ OpenUnitBall n) (u : UnitSphere n) :
    r_V < rayExitRadius a u := by
  have ha : ‖a‖ < 1 := by
    have h := hsub (Metric.mem_closedBall_self hrV.le)
    simpa [OpenUnitBall, Metric.mem_ball, dist_zero_right] using h
  have hmem : a + r_V • (u : Euc n) ∈ Metric.closedBall a r_V := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hrV, norm_unitSphere, mul_one]
  have hlt1 : ‖a + r_V • (u : Euc n)‖ < 1 := by
    simpa [OpenUnitBall, Metric.mem_ball, dist_zero_right] using hsub hmem
  have hle : r_V ≤ rayExitRadius a u := (rayExitRadius_le_iff ha u hrV.le).mp hlt1.le
  refine lt_of_le_of_ne hle fun heq => ?_
  have h1 := (rayExitRadius_eq_iff ha u hrV.le).mpr heq
  linarith

/-- Radial Ball-to-Disc Stretching: given `a` and `0 < r_U < r_V` with
`closedBall a r_V ⊆ OpenUnitBall n`, constructs a homeomorphism `closedBall a r_V ≃ₜ Dⁿ`
that is the identity on `closedBall a r_U` and maps `sphere a r_V` onto `∂Dⁿ`. -/
theorem exists_radialStretchHomeo {n : ℕ} (a : ClosedUnitBall n)
    {r_U r_V : ℝ} (hrU : 0 < r_U) (hrUV : r_U < r_V)
    (hsub : Metric.closedBall (a : Euc n) r_V ⊆ OpenUnitBall n) :
    ∃ i : ↥(Metric.closedBall a r_V) ≃ₜ ClosedUnitBall n,
      (∀ x : ↥(Metric.closedBall a r_V), x.1 ∈ Metric.closedBall a r_U → i x = x.1) ∧
      (∀ x : ↥(Metric.closedBall a r_V), i x ∈ BallBdry n ↔ x.1 ∈ Metric.sphere a r_V) := by
  have hrV : 0 < r_V := lt_trans hrU hrUV
  have ha_norm : ‖(a : Euc n)‖ < 1 := by
    have h := hsub (Metric.mem_closedBall_self hrV.le)
    simpa [OpenUnitBall, Metric.mem_ball, dist_zero_right] using h
  have hρ_gt : ∀ u : UnitSphere n, r_V < rayExitRadius (a : Euc n) u :=
    rayExitRadius_gt_of_closedBall_sub hrV hsub
  have hρ_cont : Continuous (rayExitRadius (a : Euc n)) := by
    have hinn : Continuous (fun u : UnitSphere n => inner ℝ (a : Euc n) (u : Euc n)) :=
      continuous_const.inner continuous_subtype_val
    exact hinn.neg.add (Real.continuous_sqrt.comp ((hinn.pow 2).add continuous_const))
  let lam : UnitSphere n → ℝ → ℝ := fun u t =>
    t + max (t - r_U) 0 * ((rayExitRadius (a : Euc n) u - r_V) / (r_V - r_U))
  have hlam_ge : ∀ u t, t ≤ lam u t := fun u t => by
    dsimp [lam]
    have h1 : 0 ≤ max (t - r_U) 0 := le_max_right _ _
    have h2 : 0 ≤ (rayExitRadius (a : Euc n) u - r_V) / (r_V - r_U) :=
      div_nonneg (sub_nonneg.mpr (hρ_gt u).le) (sub_pos.mpr hrUV).le
    nlinarith
  have hlam_le_ρ : ∀ u t, t ≤ r_V → lam u t ≤ rayExitRadius (a : Euc n) u := by
    intro u t ht
    dsimp [lam]
    have h1 : max (t - r_U) 0 ≤ r_V - r_U := max_le (by linarith) (by linarith)
    have h2 : 0 ≤ (rayExitRadius (a : Euc n) u - r_V) / (r_V - r_U) :=
      div_nonneg (sub_nonneg.mpr (hρ_gt u).le) (sub_pos.mpr hrUV).le
    have hmul := mul_le_mul_of_nonneg_right h1 h2
    have hcancel : (r_V - r_U) * ((rayExitRadius (a : Euc n) u - r_V) / (r_V - r_U)) =
        rayExitRadius (a : Euc n) u - r_V := by field_simp [(sub_pos.mpr hrUV).ne']
    linarith
  have hlam_strictMono : ∀ u, StrictMono (lam u) := by
    intro u t₁ t₂ ht
    dsimp [lam]
    have h1 : max (t₁ - r_U) 0 ≤ max (t₂ - r_U) 0 := max_le_max_right 0 (by linarith)
    have h2 : 0 ≤ (rayExitRadius (a : Euc n) u - r_V) / (r_V - r_U) :=
      div_nonneg (sub_nonneg.mpr (hρ_gt u).le) (sub_pos.mpr hrUV).le
    nlinarith
  have hval_mem : ∀ x : ↥(Metric.closedBall a r_V),
      radialStretchVal (a : Euc n) r_U r_V x.1.1 ∈ ClosedUnitBall n := by
    intro x
    unfold radialStretchVal
    split_ifs with hx
    · exact a.2
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hxle : ‖x.1.1 - (a : Euc n)‖ ≤ r_V := by
        have h' : dist x.1 a ≤ r_V := Metric.mem_closedBall.mp x.2
        rwa [Subtype.dist_eq, dist_eq_norm] at h'
      have hlam0 : 0 ≤ lam (unitDir (a : Euc n) x.1.1 hx) ‖x.1.1 - (a : Euc n)‖ :=
        le_trans (norm_nonneg _) (hlam_ge _ _)
      exact (rayExitRadius_le_iff ha_norm _ hlam0).mpr (hlam_le_ρ _ _ hxle)
  let toFun : ↥(Metric.closedBall a r_V) → ClosedUnitBall n :=
    fun x => ⟨radialStretchVal (a : Euc n) r_U r_V x.1.1, hval_mem x⟩
  have hid_on_U : ∀ x : Euc n, ‖x - (a : Euc n)‖ ≤ r_U →
      radialStretchVal (a : Euc n) r_U r_V x = x := by
    intro x hx
    unfold radialStretchVal
    split_ifs with hxa
    · exact hxa.symm
    · simp only [max_eq_right (sub_nonpos.mpr hx), zero_mul, add_zero, unitDir_spec]
  have hcont : Continuous toFun := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxa : x.1.1 = (a : Euc n)
    · have hev : ∀ᶠ y : ↥(Metric.closedBall a r_V) in nhds x,
          radialStretchVal (a : Euc n) r_U r_V y.1.1 = y.1.1 := by
        have hopen : IsOpen {y : ↥(Metric.closedBall a r_V) | dist y.1 a < r_U} :=
          isOpen_Iio.preimage (continuous_subtype_val.dist continuous_const)
        filter_upwards [hopen.mem_nhds (show dist x.1 a < r_U by
          rw [Subtype.dist_eq, hxa, dist_self]; exact hrU)] with y hy
        exact hid_on_U y.1.1 (by simpa [Subtype.dist_eq, dist_eq_norm] using le_of_lt hy)
      exact (continuous_subtype_val.comp continuous_subtype_val).continuousAt.congr
        (hev.mono fun y hy => hy.symm)
    · let Uopen : Set ↥(Metric.closedBall a r_V) := {y | y.1.1 ≠ (a : Euc n)}
      have hUopen : IsOpen Uopen :=
        isOpen_ne.preimage (continuous_subtype_val.comp continuous_subtype_val)
      let dirCont : Uopen → UnitSphere n := fun y => unitDir (a : Euc n) y.1.1.1 y.2
      have hdirCont : Continuous dirCont :=
        Continuous.subtype_mk
          ((continuousOn_unitDir_val (a : Euc n)).comp_continuous
            (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
            (fun y => y.2)) _
      let g : Uopen → Euc n := fun y =>
        (a : Euc n) + lam (dirCont y) ‖y.1.1.1 - (a : Euc n)‖ • (dirCont y : Euc n)
      have hg_cont : Continuous g := by
        have hnorm_c : Continuous (fun y : Uopen => ‖y.1.1.1 - (a : Euc n)‖) :=
          ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).sub
            continuous_const).norm
        have hlam_c : Continuous (fun y : Uopen => lam (dirCont y) ‖y.1.1.1 - (a : Euc n)‖) :=
          hnorm_c.add (((hnorm_c.sub continuous_const).max continuous_const).mul
            (((hρ_cont.comp hdirCont).sub continuous_const).div_const (r_V - r_U)))
        exact continuous_const.add (hlam_c.smul (continuous_subtype_val.comp hdirCont))
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ :=
        Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := ⟨x, hxa⟩)) ε hε
      obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.isOpen_iff.mp hUopen x hxa
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy => ?_⟩
      have hy_open : y ∈ Uopen := hδ₂_spec (lt_of_lt_of_le hy (min_le_right _ _))
      have h1 : radialStretchVal (a : Euc n) r_U r_V y.1.1 = g ⟨y, hy_open⟩ := by
        simp [radialStretchVal, g, dirCont, lam, show y.1.1 ≠ (a : Euc n) from hy_open]
      have h2 : radialStretchVal (a : Euc n) r_U r_V x.1.1 = g ⟨x, hxa⟩ := by
        simp [radialStretchVal, g, dirCont, lam, hxa]
      rw [h1, h2]
      exact hδ₁_spec (lt_of_lt_of_le hy (min_le_left _ _))
  have hinj : Function.Injective toFun := by
    intro x y hxy
    have hval : radialStretchVal (a : Euc n) r_U r_V x.1.1 =
        radialStretchVal (a : Euc n) r_U r_V y.1.1 := congrArg Subtype.val hxy
    by_cases hxa : x.1.1 = (a : Euc n) <;> by_cases hya : y.1.1 = (a : Euc n)
    · exact Subtype.ext (Subtype.ext (hxa.trans hya.symm))
    · exfalso
      simp only [radialStretchVal, dite_eq_left hxa, dite_eq_right hya] at hval
      have hpos : 0 < lam (unitDir (a : Euc n) y.1.1 hya) ‖y.1.1 - (a : Euc n)‖ :=
        lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hya)) (hlam_ge _ _)
      exact add_smul_ne_center (a : Euc n) hpos _ hval.symm
    · exfalso
      simp only [radialStretchVal, dite_eq_right hxa, dite_eq_left hya] at hval
      have hpos : 0 < lam (unitDir (a : Euc n) x.1.1 hxa) ‖x.1.1 - (a : Euc n)‖ :=
        lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hxa)) (hlam_ge _ _)
      exact add_smul_ne_center (a : Euc n) hpos _ hval
    · simp only [radialStretchVal, dite_eq_right hxa, dite_eq_right hya] at hval
      have hlam_x : 0 < lam (unitDir (a : Euc n) x.1.1 hxa) ‖x.1.1 - (a : Euc n)‖ :=
        lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hxa)) (hlam_ge _ _)
      have hlam_y : 0 < lam (unitDir (a : Euc n) y.1.1 hya) ‖y.1.1 - (a : Euc n)‖ :=
        lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hya)) (hlam_ge _ _)
      have hne_x := add_smul_ne_center (a : Euc n) hlam_x (unitDir (a : Euc n) x.1.1 hxa)
      have hne_y := add_smul_ne_center (a : Euc n) hlam_y (unitDir (a : Euc n) y.1.1 hya)
      have hdir : unitDir (a : Euc n) x.1.1 hxa = unitDir (a : Euc n) y.1.1 hya := by
        have hx1 := unitDir_add_smul (a : Euc n) hlam_x (unitDir (a : Euc n) x.1.1 hxa) hne_x
        have hy1 := unitDir_add_smul (a : Euc n) hlam_y (unitDir (a : Euc n) y.1.1 hya) hne_y
        rw [← hx1, ← hy1]; congr 1
      have hnorm_eq :
          lam (unitDir (a : Euc n) x.1.1 hxa) ‖x.1.1 - (a : Euc n)‖ =
            lam (unitDir (a : Euc n) x.1.1 hxa) ‖y.1.1 - (a : Euc n)‖ := by
        have h1 := congrArg (fun v => ‖v - (a : Euc n)‖) hval
        rw [norm_add_smul_sub, norm_add_smul_sub, abs_of_pos hlam_x, abs_of_pos hlam_y] at h1
        simpa [hdir] using h1
      have hrad : ‖x.1.1 - (a : Euc n)‖ = ‖y.1.1 - (a : Euc n)‖ :=
        (hlam_strictMono _).injective hnorm_eq
      apply Subtype.ext; apply Subtype.ext
      rw [← unitDir_spec (a : Euc n) x.1.1 hxa, ← unitDir_spec (a : Euc n) y.1.1 hya, hrad, hdir]
  have hsurj : Function.Surjective toFun := by
    intro y
    by_cases hya : y.1 = (a : Euc n)
    · refine ⟨⟨a, Metric.mem_closedBall_self hrV.le⟩, Subtype.ext ?_⟩
      simp [toFun, radialStretchVal, hya]
    · let u : UnitSphere n := unitDir (a : Euc n) y.1 hya
      let s : ℝ := ‖y.1 - (a : Euc n)‖
      have hs_pos : 0 < s := norm_pos_iff.mpr (sub_ne_zero.mpr hya)
      have hs_le_ρ : s ≤ rayExitRadius (a : Euc n) u := by
        have hy1 : ‖(a : Euc n) + s • (u : Euc n)‖ ≤ 1 := by
          rw [unitDir_spec]; exact norm_le_one_of_closedUnitBall y
        exact (rayExitRadius_le_iff ha_norm u hs_pos.le).mp hy1
      have hρ_gt_rU : r_U < rayExitRadius (a : Euc n) u := lt_trans hrUV (hρ_gt u)
      let t : ℝ :=
        if s ≤ r_U then s else r_U + (s - r_U) * ((r_V - r_U) / (rayExitRadius (a : Euc n) u - r_U))
      have ht_pos : 0 < t := by
        dsimp only [t]
        split_ifs with h
        · exact hs_pos
        · have : 0 < (s - r_U) * ((r_V - r_U) / (rayExitRadius (a : Euc n) u - r_U)) :=
            mul_pos (by linarith) (div_pos (sub_pos.mpr hrUV) (sub_pos.mpr hρ_gt_rU))
          linarith
      have ht_le_rV : t ≤ r_V := by
        dsimp only [t]
        split_ifs with h
        · linarith
        · have h1 : s - r_U ≤ rayExitRadius (a : Euc n) u - r_U := by linarith
          have h2 : 0 ≤ (r_V - r_U) / (rayExitRadius (a : Euc n) u - r_U) :=
            div_nonneg (sub_pos.mpr hrUV).le (sub_pos.mpr hρ_gt_rU).le
          have hmul := mul_le_mul_of_nonneg_right h1 h2
          have hcancel :
              (rayExitRadius (a : Euc n) u - r_U) *
                ((r_V - r_U) / (rayExitRadius (a : Euc n) u - r_U)) = r_V - r_U := by
            field_simp [(sub_pos.mpr hρ_gt_rU).ne']
          linarith
      have hlam_t : lam u t = s := by
        dsimp only [lam, t]
        split_ifs with h
        · rw [max_eq_right (sub_nonpos.mpr h), zero_mul, add_zero]
        · push Not at h
          have hsub_pos : 0 ≤ (s - r_U) * ((r_V - r_U) / (rayExitRadius (a : Euc n) u - r_U)) :=
            mul_nonneg (by linarith) (div_nonneg (sub_pos.mpr hrUV).le (sub_pos.mpr hρ_gt_rU).le)
          have hmax :
              max (r_U + (s - r_U) * ((r_V - r_U) / (rayExitRadius (a : Euc n) u - r_U)) - r_U) 0 =
                (s - r_U) * ((r_V - r_U) / (rayExitRadius (a : Euc n) u - r_U)) := by
            rw [add_sub_cancel_left]; exact max_eq_left hsub_pos
          rw [hmax]
          have hne1 : r_V - r_U ≠ 0 := (sub_pos.mpr hrUV).ne'
          have hne2 : rayExitRadius (a : Euc n) u - r_U ≠ 0 := (sub_pos.mpr hρ_gt_rU).ne'
          field_simp [hne1, hne2]
          ring
      let xVal : Euc n := (a : Euc n) + t • (u : Euc n)
      have hx_mem_V : xVal ∈ Metric.closedBall (a : Euc n) r_V := by
        rw [Metric.mem_closedBall, dist_eq_norm, norm_add_smul_sub, abs_of_pos ht_pos]
        exact ht_le_rV
      let x : ↥(Metric.closedBall a r_V) :=
        ⟨⟨xVal, Metric.ball_subset_closedBall (hsub hx_mem_V)⟩, by
          simpa [Metric.mem_closedBall, Subtype.dist_eq] using hx_mem_V⟩
      refine ⟨x, Subtype.ext ?_⟩
      show radialStretchVal (a : Euc n) r_U r_V xVal = y.1
      have hxa : xVal ≠ (a : Euc n) := add_smul_ne_center (a : Euc n) ht_pos u
      unfold radialStretchVal
      rw [dite_eq_right hxa]
      have hdir : unitDir (a : Euc n) xVal hxa = u := unitDir_add_smul (a : Euc n) ht_pos u hxa
      have hnorm_x : ‖xVal - (a : Euc n)‖ = t := by
        rw [norm_add_smul_sub, abs_of_pos ht_pos]
      rw [hdir, hnorm_x]
      change (a : Euc n) + lam u t • (u : Euc n) = y.1
      rw [hlam_t]
      exact unitDir_spec (a : Euc n) y.1 hya
  have : CompactSpace ↥(Metric.closedBall a r_V) :=
    isCompact_iff_compactSpace.mp Metric.isClosed_closedBall.isCompact
  let i : ↥(Metric.closedBall a r_V) ≃ₜ ClosedUnitBall n :=
    hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toFun ⟨hinj, hsurj⟩)
  refine ⟨i, ?_, ?_⟩
  · intro x hxU
    apply Subtype.ext
    have hle : ‖x.1.1 - (a : Euc n)‖ ≤ r_U := by
      have h' : dist x.1 a ≤ r_U := Metric.mem_closedBall.mp hxU
      rwa [Subtype.dist_eq, dist_eq_norm] at h'
    exact hid_on_U x.1.1 hle
  · intro x
    rw [mem_ballBdry_iff, Metric.mem_sphere, Subtype.dist_eq, dist_eq_norm]
    change ‖radialStretchVal (a : Euc n) r_U r_V x.1.1‖ = 1 ↔ ‖x.1.1 - (a : Euc n)‖ = r_V
    unfold radialStretchVal
    split_ifs with hxa
    · rw [hxa, sub_self, norm_zero]
      exact ⟨fun h => by linarith, fun h => by linarith⟩
    · set u := unitDir (a : Euc n) x.1.1 hxa
      set t := ‖x.1.1 - (a : Euc n)‖
      have ht_le : t ≤ r_V := by
        have h' : dist x.1 a ≤ r_V := Metric.mem_closedBall.mp x.2
        rwa [Subtype.dist_eq, dist_eq_norm] at h'
      have hlam0 : 0 ≤ lam u t := le_trans (norm_nonneg _) (hlam_ge u t)
      change ‖(a : Euc n) + lam u t • (u : Euc n)‖ = 1 ↔ t = r_V
      rw [rayExitRadius_eq_iff ha_norm u hlam0]
      constructor
      · intro heq
        by_contra hne
        have hlt : t < r_V := lt_of_le_of_ne ht_le hne
        have hstrict := hlam_strictMono u hlt
        have hrV_eq : lam u r_V = rayExitRadius (a : Euc n) u := by
          dsimp [lam]
          rw [max_eq_left (sub_nonneg.mpr hrUV.le)]
          field_simp [(sub_pos.mpr hrUV).ne']
          ring
        linarith
      · intro heq
        rw [heq]
        dsimp [lam]
        rw [max_eq_left (sub_nonneg.mpr hrUV.le)]
        field_simp [(sub_pos.mpr hrUV).ne']
        ring

/-- Unit radial direction in `BallBdry n` for a nonzero vector `x : Euc n`. -/
private noncomputable def bdryDir {n : ℕ} (x : Euc n) (hx : x ≠ 0) : BallBdry n :=
  ⟨⟨‖x‖⁻¹ • x, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv,
      norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩, by
    rw [mem_ballBdry_iff, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

/-- Underlying radial cone function for the Alexander Trick on `ClosedUnitBall n`. -/
private noncomputable def alexanderVal {n : ℕ} (φ : BallBdry n ≃ₜ BallBdry n)
    (x : ClosedUnitBall n) : Euc n :=
  if hx : (x : Euc n) = 0 then 0
  else ‖(x : Euc n)‖ • ((φ (bdryDir (x : Euc n) hx) : ClosedUnitBall n) : Euc n)

private lemma norm_alexanderVal {n : ℕ} (φ : BallBdry n ≃ₜ BallBdry n)
    (x : ClosedUnitBall n) : ‖alexanderVal φ x‖ = ‖(x : Euc n)‖ := by
  unfold alexanderVal
  split_ifs with hx
  · simp [hx]
  · rw [norm_smul, norm_norm, (mem_ballBdry_iff (φ _).1).mp (φ _).2, mul_one]

private noncomputable def alexanderFun {n : ℕ} (φ : BallBdry n ≃ₜ BallBdry n)
    (x : ClosedUnitBall n) : ClosedUnitBall n :=
  ⟨alexanderVal φ x, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_alexanderVal]
    exact norm_le_one_of_closedUnitBall x⟩

private lemma continuous_alexanderFun {n : ℕ} (φ : BallBdry n ≃ₜ BallBdry n) :
    Continuous (alexanderFun φ) := by
  refine Continuous.subtype_mk ?_ _
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : (x : Euc n) = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun y hy => ?_⟩
    have h0 : alexanderVal φ x = 0 := by simp [alexanderVal, hx]
    rw [h0, dist_zero_right, norm_alexanderVal]
    simpa [Subtype.dist_eq, hx, dist_zero_right] using hy
  · let Uopen : Set (ClosedUnitBall n) := {y | (y : Euc n) ≠ 0}
    have hUopen : IsOpen Uopen := isOpen_ne.preimage continuous_subtype_val
    let uMap : Uopen → BallBdry n := fun y => bdryDir (y.1 : Euc n) y.2
    have huMap_cont : Continuous uMap := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      have hval : Continuous (fun y : Uopen => (y.1 : Euc n)) :=
        continuous_subtype_val.comp continuous_subtype_val
      exact (hval.norm.inv₀ fun y => norm_ne_zero_iff.mpr y.2).smul hval
    let g : Uopen → Euc n := fun y =>
      ‖(y.1 : Euc n)‖ • ((φ (uMap y) : ClosedUnitBall n) : Euc n)
    have hg_cont : Continuous g :=
      (continuous_subtype_val.comp continuous_subtype_val).norm.smul
        (continuous_subtype_val.comp (continuous_subtype_val.comp (φ.continuous.comp huMap_cont)))
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ :=
      Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := ⟨x, hx⟩)) ε hε
    obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.isOpen_iff.mp hUopen x hx
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy => ?_⟩
    have hy_open : y ∈ Uopen := hδ₂_spec (lt_of_lt_of_le hy (min_le_right _ _))
    have h1 : alexanderVal φ y = g ⟨y, hy_open⟩ := by
      simp [alexanderVal, g, uMap, show (y : Euc n) ≠ 0 from hy_open]
    have h2 : alexanderVal φ x = g ⟨x, hx⟩ := by
      simp [alexanderVal, g, uMap, hx]
    rw [h1, h2]
    exact hδ₁_spec (lt_of_lt_of_le hy (min_le_left _ _))

private lemma alexanderFun_left_inv {n : ℕ} (φ : BallBdry n ≃ₜ BallBdry n)
    (x : ClosedUnitBall n) : alexanderFun φ.symm (alexanderFun φ x) = x := by
  apply Subtype.ext
  change alexanderVal φ.symm (alexanderFun φ x) = (x : Euc n)
  by_cases hx : (x : Euc n) = 0
  · have h0 : (alexanderFun φ x : Euc n) = 0 := by simp [alexanderFun, alexanderVal, hx]
    simp [alexanderVal, h0, hx]
  · have hnorm : ‖(alexanderFun φ x : Euc n)‖ = ‖(x : Euc n)‖ := norm_alexanderVal φ x
    have hne : (alexanderFun φ x : Euc n) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm
      exact hx (norm_eq_zero.mp hnorm.symm)
    have hpos : ‖(x : Euc n)‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    let u : BallBdry n := bdryDir (x : Euc n) hx
    have hfx : (alexanderFun φ x : Euc n) = ‖(x : Euc n)‖ • ((φ u : ClosedUnitBall n) : Euc n) := by
      simp [alexanderFun, alexanderVal, hx, u]
    unfold alexanderVal
    rw [dite_eq_right hne]
    have hu_eq : bdryDir (alexanderFun φ x : Euc n) hne = φ u := by
      apply Subtype.ext; apply Subtype.ext
      change ‖(alexanderFun φ x : Euc n)‖⁻¹ • (alexanderFun φ x : Euc n) = ((φ u).1 : Euc n)
      rw [hnorm, hfx, smul_smul, inv_mul_cancel₀ hpos, one_smul]
    rw [hu_eq, φ.symm_apply_apply, hnorm]
    change ‖(x : Euc n)‖ • (‖(x : Euc n)‖⁻¹ • (x : Euc n)) = (x : Euc n)
    rw [smul_smul, mul_inv_cancel₀ hpos, one_smul]

/-- The Alexander Trick on `ClosedUnitBall n`: extends any self-homeomorphism
`φ : BallBdry n ≃ₜ BallBdry n` radially to a homeomorphism `Dⁿ ≃ₜ Dⁿ`. -/
noncomputable def alexanderHomeo {n : ℕ} (φ : BallBdry n ≃ₜ BallBdry n) :
    ClosedUnitBall n ≃ₜ ClosedUnitBall n where
  toFun := alexanderFun φ
  invFun := alexanderFun φ.symm
  left_inv := alexanderFun_left_inv φ
  right_inv y := by simpa using alexanderFun_left_inv φ.symm y
  continuous_toFun := continuous_alexanderFun φ
  continuous_invFun := continuous_alexanderFun φ.symm

lemma alexanderHomeo_apply_ballBdry {n : ℕ} (φ : BallBdry n ≃ₜ BallBdry n) (x : BallBdry n) :
    alexanderHomeo φ x.1 = (φ x).1 := by
  have hx1 : ‖(x.1 : Euc n)‖ = 1 := (mem_ballBdry_iff x.1).mp x.2
  have hx0 : (x.1 : Euc n) ≠ 0 := by intro h; simp [h] at hx1
  apply Subtype.ext
  change alexanderVal φ x.1 = ((φ x).1 : Euc n)
  unfold alexanderVal
  rw [dite_eq_right hx0]
  have hu : bdryDir (x.1 : Euc n) hx0 = x := by
    apply Subtype.ext; apply Subtype.ext
    change ‖(x.1 : Euc n)‖⁻¹ • (x.1 : Euc n) = (x.1 : Euc n)
    simp [hx1]
  rw [hu, hx1, one_smul]

/-! ## Section 4: Admissible Diagrams and the Main Reduction Lemma (BKKPR §10.3) -/

private lemma isNullCollection_union {X : Type*} [PseudoMetricSpace X] {C₁ C₂ : Set (Set X)}
    (h₁ : IsNullCollection C₁) (h₂ : IsNullCollection C₂) :
    IsNullCollection (C₁ ∪ C₂) := by
  intro ε hε
  refine ((h₁ ε hε).union (h₂ ε hε)).subset ?_
  rintro S ⟨hS | hS, hdiam⟩
  · exact Or.inl ⟨hS, hdiam⟩
  · exact Or.inr ⟨hS, hdiam⟩

/-- BKKPR Definition 10.4: an admissible diagram `(R, R⁻¹; r, s)` on `Dⁿ = ClosedUnitBall n`
relative to closed subsets `F, E ⊆ Dⁿ` containing `∂Dⁿ` and a homeomorphism `f_bdry : F ≃ₜ E`. -/
structure AdmissibleDiagram (n : ℕ) (F E : Set (ClosedUnitBall n)) (f_bdry : F ≃ₜ E) where
  R : Rel (ClosedUnitBall n) (ClosedUnitBall n)
  r : C(ClosedUnitBall n, ClosedUnitBall n)
  s : C(ClosedUnitBall n, ClosedUnitBall n)
  F_closed : IsClosed F
  E_closed : IsClosed E
  bdry_sub_F : BallBdry n ⊆ F
  bdry_sub_E : BallBdry n ⊆ E
  R_closed : IsClosed R
  R_total : R.IsTotal
  R_surj : R.IsSurj
  r_surj : Function.Surjective r
  s_surj : Function.Surjective s
  comm : ∀ x y, (x, y) ∈ R → s y = r x
  r_null : IsNullCollection {S : Set (ClosedUnitBall n) | ∃ z ∈ SingularValues r, S = r ⁻¹' {z}}
  s_null : IsNullCollection {S : Set (ClosedUnitBall n) | ∃ z ∈ SingularValues s, S = s ⁻¹' {z}}
  r_nd : IsNowhereDense (SingularValues r)
  s_nd : IsNowhereDense (SingularValues s)
  R_on_F : ∀ (x : F) (y : ClosedUnitBall n), (x.1, y) ∈ R ↔ y = (f_bdry x).1
  R_on_E : ∀ (y : E) (x : ClosedUnitBall n), (x, y.1) ∈ R ↔ x = (f_bdry.symm y).1
  r_inj_F : ∀ x₁ x₂, r x₁ = r x₂ → x₁ ∈ F → x₁ = x₂
  s_inj_E : ∀ y₁ y₂, s y₁ = s y₂ → y₁ ∈ E → y₁ = y₂
  r_preimage_bdry : r ⁻¹' BallBdry n = BallBdry n
  s_preimage_bdry : s ⁻¹' BallBdry n = BallBdry n
  sep_AB :
    MutuallySeparated (SingularValues r \ SingularValues s) (SingularValues s \ SingularValues r)
  sep_AC :
    MutuallySeparated (SingularValues r \ SingularValues s) (SingularValues r ∩ SingularValues s)
  sep_BC :
    MutuallySeparated (SingularValues s \ SingularValues r) (SingularValues r ∩ SingularValues s)
  R_on_C :
    ∃ e : ↥(r ⁻¹' (SingularValues r ∩ SingularValues s)) ≃ₜ
          ↥(s ⁻¹' (SingularValues r ∩ SingularValues s)),
      ∀ (x : ↥(r ⁻¹' (SingularValues r ∩ SingularValues s))) (y : ClosedUnitBall n),
        (x.1, y) ∈ R ↔ y = (e x).1

namespace AdmissibleDiagram

variable {n : ℕ} {F E : Set (ClosedUnitBall n)} {f_bdry : F ≃ₜ E}

/-- `A = Sing(r) \ Sing(s)`. -/
def A (D : AdmissibleDiagram n F E f_bdry) : Set (ClosedUnitBall n) :=
  SingularValues D.r \ SingularValues D.s

/-- `B = Sing(s) \ Sing(r)`. -/
def B (D : AdmissibleDiagram n F E f_bdry) : Set (ClosedUnitBall n) :=
  SingularValues D.s \ SingularValues D.r

/-- `C = Sing(r) ∩ Sing(s)`. -/
def C (D : AdmissibleDiagram n F E f_bdry) : Set (ClosedUnitBall n) :=
  SingularValues D.r ∩ SingularValues D.s

/-- Symmetry of admissible diagrams: `(R, R⁻¹; r, s) ↦ (R⁻¹, R; s, r)`. -/
noncomputable def transpose (D : AdmissibleDiagram n F E f_bdry) :
    AdmissibleDiagram n E F f_bdry.symm where
  R := D.R.inv
  r := D.s
  s := D.r
  F_closed := D.E_closed
  E_closed := D.F_closed
  bdry_sub_F := D.bdry_sub_E
  bdry_sub_E := D.bdry_sub_F
  R_closed := Rel.isClosed_inv.mpr D.R_closed
  R_total := D.R_surj
  R_surj := D.R_total
  r_surj := D.s_surj
  s_surj := D.r_surj
  comm y x h := (D.comm x y h).symm
  r_null := D.s_null
  s_null := D.r_null
  r_nd := D.s_nd
  s_nd := D.r_nd
  R_on_F := D.R_on_E
  R_on_E x y := by simpa using D.R_on_F x y
  r_inj_F := D.s_inj_E
  s_inj_E := D.r_inj_F
  r_preimage_bdry := D.s_preimage_bdry
  s_preimage_bdry := D.r_preimage_bdry
  sep_AB := D.sep_AB.symm
  sep_AC := by rw [Set.inter_comm]; exact D.sep_BC
  sep_BC := by rw [Set.inter_comm]; exact D.sep_AC
  R_on_C := by
    obtain ⟨e, he⟩ := D.R_on_C
    have hEqC : SingularValues D.s ∩ SingularValues D.r = SingularValues D.r ∩ SingularValues D.s :=
      Set.inter_comm _ _
    let e_s : ↥(D.s ⁻¹' (SingularValues D.s ∩ SingularValues D.r)) ≃ₜ
        ↥(D.s ⁻¹' (SingularValues D.r ∩ SingularValues D.s)) :=
      Homeomorph.setCongr (congrArg (fun S => D.s ⁻¹' S) hEqC)
    let e_r : ↥(D.r ⁻¹' (SingularValues D.r ∩ SingularValues D.s)) ≃ₜ
        ↥(D.r ⁻¹' (SingularValues D.s ∩ SingularValues D.r)) :=
      Homeomorph.setCongr (congrArg (fun S => D.r ⁻¹' S) hEqC.symm)
    refine ⟨e_s.trans (e.symm.trans e_r), fun y x => ?_⟩
    constructor
    · intro hyx
      have hxy : (x, y.1) ∈ D.R := hyx
      have hrx : D.r x ∈ SingularValues D.r ∩ SingularValues D.s := by
        rw [← D.comm x y.1 hxy, ← hEqC]; exact y.2
      have hye : y.1 = (e ⟨x, hrx⟩).1 := (he ⟨x, hrx⟩ y.1).mp hxy
      have hsub : e_s y = e ⟨x, hrx⟩ := Subtype.ext hye
      have hinv : e.symm (e_s y) = ⟨x, hrx⟩ := by rw [hsub, e.symm_apply_apply]
      change x = (e_r (e.symm (e_s y))).1
      rw [hinv]
      rfl
    · intro hxeq
      change x = (e_r (e.symm (e_s y))).1 at hxeq
      have hx_mem : (e.symm (e_s y)).1 = x := hxeq.symm
      have hxy : ((e.symm (e_s y)).1, y.1) ∈ D.R := by
        rw [he (e.symm (e_s y)) y.1, e.apply_symm_apply]
        rfl
      exact hx_mem ▸ hxy

lemma r_image_F_eq_s_image_E (D : AdmissibleDiagram n F E f_bdry) : D.r '' F = D.s '' E := by
  ext z
  constructor
  · rintro ⟨x, hxF, rfl⟩
    let y : E := f_bdry ⟨x, hxF⟩
    have hxy : (x, y.1) ∈ D.R := (D.R_on_F ⟨x, hxF⟩ y.1).mpr rfl
    exact ⟨y.1, y.2, D.comm x y.1 hxy⟩
  · rintro ⟨y, hyE, rfl⟩
    let x : F := f_bdry.symm ⟨y, hyE⟩
    have hxy : (x.1, y) ∈ D.R := (D.R_on_E ⟨y, hyE⟩ x.1).mpr rfl
    exact ⟨x.1, x.2, (D.comm x.1 y hxy).symm⟩

lemma bdry_sub_s_image_E (D : AdmissibleDiagram n F E f_bdry) : BallBdry n ⊆ D.s '' E := by
  intro z hz
  obtain ⟨y, hy⟩ := D.s_surj z
  have hyB : y ∈ BallBdry n := by
    rw [← D.s_preimage_bdry]
    exact show D.s y ∈ BallBdry n from hy ▸ hz
  exact ⟨y, D.bdry_sub_E hyB, hy⟩

lemma disjoint_r_image_F_singularValues_r (D : AdmissibleDiagram n F E f_bdry) :
    Disjoint (D.r '' F) (SingularValues D.r) := by
  rw [Set.disjoint_left]
  rintro z ⟨x, hxF, rfl⟩ ⟨x₁, hx₁, x₂, hx₂, hne⟩
  have h1 : x = x₁ := D.r_inj_F x x₁ hx₁.symm hxF
  have h2 : x = x₂ := D.r_inj_F x x₂ hx₂.symm hxF
  exact hne (h1.symm.trans h2)

lemma disjoint_s_image_E_singularValues_s (D : AdmissibleDiagram n F E f_bdry) :
    Disjoint (D.s '' E) (SingularValues D.s) :=
  D.transpose.disjoint_r_image_F_singularValues_r

lemma disjoint_ballBdry_singularValues_r (D : AdmissibleDiagram n F E f_bdry) :
    Disjoint (BallBdry n) (SingularValues D.r) := by
  have hsub : BallBdry n ⊆ D.r '' F := by
    rw [D.r_image_F_eq_s_image_E]; exact D.bdry_sub_s_image_E
  exact D.disjoint_r_image_F_singularValues_r.mono_left hsub

lemma disjoint_A_closure_singularValues_s (D : AdmissibleDiagram n F E f_bdry) :
    Disjoint D.A (closure (SingularValues D.s)) := by
  have hEq : SingularValues D.s = D.B ∪ D.C := by
    ext z; simp only [B, C, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  rw [hEq, closure_union, Set.disjoint_union_right]
  exact ⟨D.sep_AB.1, D.sep_AC.1⟩

/-- BKKPR Lemma 10.5: `s(Sing(R)) = A = Sing(r) \ Sing(s)`. -/
theorem singularValues_image_s (D : AdmissibleDiagram n F E f_bdry) :
    D.s '' D.R.singularValues = D.A := by
  ext z
  constructor
  · rintro ⟨y, ⟨x₁, hx₁, x₂, hx₂, hne⟩, rfl⟩
    have hr1 : D.r x₁ = D.s y := (D.comm x₁ y hx₁).symm
    have hr2 : D.r x₂ = D.s y := (D.comm x₂ y hx₂).symm
    refine ⟨⟨x₁, hr1, x₂, hr2, hne⟩, fun hys => ?_⟩
    have hC : D.s y ∈ D.C := ⟨⟨x₁, hr1, x₂, hr2, hne⟩, hys⟩
    obtain ⟨e, he⟩ := D.R_on_C
    have hx₁C : x₁ ∈ D.r ⁻¹' D.C := by show D.r x₁ ∈ D.C; rwa [hr1]
    have hx₂C : x₂ ∈ D.r ⁻¹' D.C := by show D.r x₂ ∈ D.C; rwa [hr2]
    have he1 : y = (e ⟨x₁, hx₁C⟩).1 := (he ⟨x₁, hx₁C⟩ y).mp hx₁
    have he2 : y = (e ⟨x₂, hx₂C⟩).1 := (he ⟨x₂, hx₂C⟩ y).mp hx₂
    have heq : (⟨x₁, hx₁C⟩ : ↥(D.r ⁻¹' D.C)) = ⟨x₂, hx₂C⟩ :=
      e.injective (Subtype.ext (he1.symm.trans he2))
    exact hne (congrArg Subtype.val heq)
  · rintro ⟨⟨x₁, hx₁, x₂, hx₂, hne⟩, hzs⟩
    obtain ⟨y₁, hy₁⟩ := D.R_total x₁
    obtain ⟨y₂, hy₂⟩ := D.R_total x₂
    have hs1 : D.s y₁ = z := (D.comm x₁ y₁ hy₁).trans hx₁
    have hs2 : D.s y₂ = z := (D.comm x₂ y₂ hy₂).trans hx₂
    have hy_eq : y₁ = y₂ := by
      by_contra hne_y
      exact hzs ⟨y₁, hs1, y₂, hs2, hne_y⟩
    subst hy_eq
    exact ⟨y₁, ⟨x₁, hy₁, x₂, hy₂, hne⟩, hs1⟩

/-- BKKPR Lemma 10.5 (dual): `r(Sing(R⁻¹)) = B = Sing(s) \ Sing(r)`. -/
theorem singularValues_image_r (D : AdmissibleDiagram n F E f_bdry) :
    D.r '' D.R.inv.singularValues = D.B :=
  D.transpose.singularValues_image_s

lemma rightFiber_sub_r_preimage (D : AdmissibleDiagram n F E f_bdry) (y : ClosedUnitBall n) :
    D.R.rightFiber y ⊆ D.r ⁻¹' {D.s y} := fun x hx => (D.comm x y hx).symm

lemma hd_lt_of_A_eps_empty (D : AdmissibleDiagram n F E f_bdry) {ε : ℝ} (hε : 0 < ε)
    (hA : ∀ a ∈ D.A, Metric.diam (D.r ⁻¹' {a}) < ε) :
    ∀ y : ClosedUnitBall n, Metric.diam (D.R.rightFiber y) < ε := by
  intro y
  by_cases hsing : y ∈ D.R.singularValues
  · have hsyA : D.s y ∈ D.A := by
      rw [← D.singularValues_image_s]; exact ⟨y, hsing, rfl⟩
    have hle := Metric.diam_mono (D.rightFiber_sub_r_preimage y) Metric.isBounded_of_compactSpace
    exact lt_of_le_of_lt hle (hA (D.s y) hsyA)
  · have hsub : (D.R.rightFiber y).Subsingleton := by
      intro x₁ hx₁ x₂ hx₂
      by_contra hne
      exact hsing ⟨x₁, hx₁, x₂, hx₂, hne⟩
    rw [Metric.diam_subsingleton hsub]
    exact hε

lemma A_eps_finite (D : AdmissibleDiagram n F E f_bdry) {ε : ℝ} (hε : 0 < ε) :
    {a ∈ D.A | ε ≤ Metric.diam (D.r ⁻¹' {a})}.Finite := by
  have hfin : {S ∈ {S : Set (ClosedUnitBall n) | ∃ z ∈ SingularValues D.r, S = D.r ⁻¹' {z}} |
      ε ≤ Metric.diam S}.Finite := D.r_null.finite_ge hε
  let T : Set (ClosedUnitBall n) := {a ∈ D.A | ε ≤ Metric.diam (D.r ⁻¹' {a})}
  have himg : ((fun a => D.r ⁻¹' {a}) '' T).Finite := by
    refine hfin.subset ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha.1.1, rfl⟩, ha.2⟩
  have hinj : Set.InjOn (fun a => D.r ⁻¹' {a}) T := by
    intro a₁ ha₁ a₂ ha₂ hEq
    rcases ha₁.1.1 with ⟨x₁, hx₁, -⟩
    have hEq' : D.r ⁻¹' {a₁} = D.r ⁻¹' {a₂} := hEq
    have hx₂ : x₁ ∈ D.r ⁻¹' {a₂} := hEq' ▸ hx₁
    exact hx₁.symm.trans hx₂
  exact Set.Finite.of_finite_image himg hinj

end AdmissibleDiagram

/-- BKKPR Lemma 10.7: transfer of mutual separation from `P = i((Sing(r) \ U) ∩ V)` and
`Q = Sing(r) \ U` to `Sing(r) \ U` and `i⁻¹(Sing(r)) \ U`. -/
private lemma lemma_10_7 {n : ℕ}
    (a : ClosedUnitBall n) {r_U r_V : ℝ} (_hrU : 0 < r_U) (hrUV : r_U < r_V)
    (_hV_sub : Metric.closedBall (a : Euc n) r_V ⊆ OpenUnitBall n)
    (Sr : Set (ClosedUnitBall n))
    (hdisj_bdry : Disjoint (BallBdry n) Sr)
    (i : ↥(Metric.closedBall a r_V) ≃ₜ ClosedUnitBall n)
    (hi_U : ∀ x : ↥(Metric.closedBall a r_V), x.1 ∈ Metric.closedBall a r_U → i x = x.1)
    (hi_bdry : ∀ x : ↥(Metric.closedBall a r_V), i x ∈ BallBdry n ↔ x.1 ∈ Metric.sphere a r_V)
    (hsep_PQ :
      MutuallySeparated
        (i '' (((↑) : ↥(Metric.closedBall a r_V) → ClosedUnitBall n) ⁻¹'
          (Sr \ Metric.closedBall a r_U)))
        (Sr \ Metric.closedBall a r_U)) :
    let I_r : Set (ClosedUnitBall n) :=
      ((↑) : ↥(Metric.closedBall a r_V) → ClosedUnitBall n) '' (i.symm '' Sr)
    (I_r ⊆ Metric.ball a r_V) ∧
    (I_r ∩ Metric.closedBall a r_U = Sr ∩ Metric.closedBall a r_U) ∧
    MutuallySeparated (Sr \ Metric.closedBall a r_U) (I_r \ Metric.closedBall a r_U) := by
  let V : Set (ClosedUnitBall n) := Metric.closedBall a r_V
  let U : Set (ClosedUnitBall n) := Metric.closedBall a r_U
  let I_r : Set (ClosedUnitBall n) := ((↑) : ↥V → ClosedUnitBall n) '' (i.symm '' Sr)
  have hUV : U ⊆ V := Metric.closedBall_subset_closedBall hrUV.le
  have hmem_Ir : ∀ x : ↥V, x.1 ∈ I_r ↔ i x ∈ Sr := by
    intro x
    constructor
    · rintro ⟨_, ⟨z, hzSr, rfl⟩, hEq⟩
      have hx : x = i.symm z := Subtype.ext hEq.symm
      rw [hx, i.apply_symm_apply]; exact hzSr
    · intro hix
      exact ⟨i.symm (i x), ⟨i x, hix, rfl⟩, by simp⟩
  have hmem_U_iff : ∀ x : ↥V, x.1 ∈ U ↔ i x ∈ U := by
    intro x
    constructor
    · intro hxU; rw [hi_U x hxU]; exact hxU
    · intro hixU
      let uV : ↥V := ⟨i x, hUV hixU⟩
      have hEq : i uV = i x := hi_U uV hixU
      have hxu : uV = x := i.injective hEq
      have : x.1 = i x := (congrArg Subtype.val hxu).symm
      rwa [this]
  have hIr_sub_ball : I_r ⊆ Metric.ball a r_V := by
    rintro _ ⟨x, ⟨z, hzSr, rfl⟩, rfl⟩
    have hle : dist (i.symm z).1 a ≤ r_V := Metric.mem_closedBall.mp (i.symm z).2
    refine Metric.mem_ball.mpr (lt_of_le_of_ne hle fun heq => ?_)
    have hbd : i (i.symm z) ∈ BallBdry n := (hi_bdry (i.symm z)).mpr (Metric.mem_sphere.mpr heq)
    rw [i.apply_symm_apply] at hbd
    exact Set.disjoint_left.mp hdisj_bdry hbd hzSr
  have hIr_inter_U : I_r ∩ U = Sr ∩ U := by
    ext z
    constructor
    · rintro ⟨hzIr, hzU⟩
      have h1 := (hmem_Ir ⟨z, hUV hzU⟩).mp hzIr
      rw [hi_U ⟨z, hUV hzU⟩ hzU] at h1
      exact ⟨h1, hzU⟩
    · rintro ⟨hzSr, hzU⟩
      refine ⟨?_, hzU⟩
      rw [hmem_Ir ⟨z, hUV hzU⟩, hi_U ⟨z, hUV hzU⟩ hzU]
      exact hzSr
  have hsep : MutuallySeparated (Sr \ U) (I_r \ U) := by
    let Q : Set (ClosedUnitBall n) := Sr \ U
    let P : Set (ClosedUnitBall n) := i '' (((↑) : ↥V → ClosedUnitBall n) ⁻¹' Q)
    have hpre_IrQ : ((↑) : ↥V → ClosedUnitBall n) ⁻¹' (I_r \ U) = i ⁻¹' Q := by
      ext x
      simp only [Set.mem_preimage, Set.mem_sdiff, Q]
      rw [hmem_Ir x, hmem_U_iff x]
    constructor
    · rw [Set.disjoint_left]
      intro z hzQ hz_cl
      have hIr_subV : I_r \ U ⊆ V := fun w hw => Metric.ball_subset_closedBall (hIr_sub_ball hw.1)
      have hzV : z ∈ V := closure_minimal hIr_subV Metric.isClosed_closedBall hz_cl
      let x : ↥V := ⟨z, hzV⟩
      have hixP : i x ∈ P := ⟨x, hzQ, rfl⟩
      have hx_cl : x ∈ closure (((↑) : ↥V → ClosedUnitBall n) ⁻¹' (I_r \ U)) := by
        rw [Topology.IsInducing.subtypeVal'.closure_eq_preimage_closure_image]
        have himg : ((↑) : ↥V → ClosedUnitBall n) '' (((↑) : ↥V → ClosedUnitBall n) ⁻¹' (I_r \ U)) =
            I_r \ U := by
          ext w
          constructor
          · rintro ⟨v, hv, rfl⟩; exact hv
          · intro hw; exact ⟨⟨w, hIr_subV hw⟩, hw, rfl⟩
        rw [himg]
        exact hz_cl
      rw [hpre_IrQ, ← i.preimage_closure] at hx_cl
      exact Set.disjoint_left.mp hsep_PQ.1 hixP hx_cl
    · rw [Set.disjoint_left]
      intro z hz_cl hzIrU
      have hz_ball : z ∈ Metric.ball a r_V := hIr_sub_ball hzIrU.1
      let x : ↥V := ⟨z, Metric.ball_subset_closedBall hz_ball⟩
      have hixQ : i x ∈ Q := by
        have hx_pre : x ∈ ((↑) : ↥V → ClosedUnitBall n) ⁻¹' (I_r \ U) := hzIrU
        rwa [hpre_IrQ] at hx_pre
      have hx_cl : x ∈ closure (((↑) : ↥V → ClosedUnitBall n) ⁻¹' Q) := by
        rw [mem_closure_iff]
        intro W_V hW_V hxWV
        obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.mp hW_V
        have hopen_int : IsOpen (W ∩ Metric.ball a r_V) := hW_open.inter Metric.isOpen_ball
        obtain ⟨w, ⟨hwW, hw_ball⟩, hwQ⟩ :=
          mem_closure_iff.mp hz_cl (W ∩ Metric.ball a r_V) hopen_int ⟨hxWV, hz_ball⟩
        exact ⟨⟨w, Metric.ball_subset_closedBall hw_ball⟩, hwW, hwQ⟩
      have hix_clP : i x ∈ closure P := by
        change i x ∈ closure (i '' (((↑) : ↥V → ClosedUnitBall n) ⁻¹' Q))
        rw [← i.image_closure]
        exact ⟨x, hx_cl, rfl⟩
      exact Set.disjoint_left.mp hsep_PQ.2 hix_clP hixQ
  exact ⟨hIr_sub_ball, hIr_inter_U, hsep⟩

/-- Pure set-topology verification of the mutual separation of `A₁, B₁, C₁` in BKKPR Lemma 10.9. -/
private lemma mutuallySeparated_ABC_step {Z : Type*} [TopologicalSpace Z]
    {Sr Ss Ir U : Set Z}
    (hU_closed : IsClosed U)
    (hSr_frU : Disjoint Sr (frontier U))
    (hSs_U : Disjoint Ss U)
    (hIr_U : Ir ∩ U = Sr ∩ U)
    (hsep_10_7 : MutuallySeparated (Sr \ U) (Ir \ U))
    (hsep_AB : MutuallySeparated (Sr \ Ss) (Ss \ Sr))
    (hsep_AC : MutuallySeparated (Sr \ Ss) (Sr ∩ Ss))
    (hsep_BC : MutuallySeparated (Ss \ Sr) (Sr ∩ Ss)) :
    let Ss₁ := Ss ∪ Ir
    (Sr \ Ss₁ = (Sr \ Ss) \ U) ∧
    (Ss₁ \ Sr = (Ss \ Sr) ∪ (Ir \ U)) ∧
    (Sr ∩ Ss₁ = (Sr ∩ Ss) ∪ ((Sr \ Ss) ∩ U)) ∧
    MutuallySeparated (Sr \ Ss₁) (Ss₁ \ Sr) ∧
    MutuallySeparated (Sr \ Ss₁) (Sr ∩ Ss₁) ∧
    MutuallySeparated (Ss₁ \ Sr) (Sr ∩ Ss₁) := by
  let A := Sr \ Ss
  let B := Ss \ Sr
  let C := Sr ∩ Ss
  let Ss₁ := Ss ∪ Ir
  have hdisj_SrU_IrU : Disjoint (Sr \ U) (Ir \ U) := hsep_10_7.disjoint
  have hA₁_eq : Sr \ Ss₁ = A \ U := by
    ext z
    simp only [Ss₁, A, Set.mem_sdiff, Set.mem_union, not_or]
    constructor
    · rintro ⟨hzSr, hzSs, hzIr⟩
      refine ⟨⟨hzSr, hzSs⟩, fun hzU => hzIr ?_⟩
      have : z ∈ Ir ∩ U := hIr_U.symm ▸ ⟨hzSr, hzU⟩
      exact this.1
    · rintro ⟨⟨hzSr, hzSs⟩, hzU⟩
      refine ⟨hzSr, hzSs, fun hzIr => ?_⟩
      exact Set.disjoint_left.mp hdisj_SrU_IrU ⟨hzSr, hzU⟩ ⟨hzIr, hzU⟩
  have hB₁_eq : Ss₁ \ Sr = B ∪ (Ir \ U) := by
    ext z
    simp only [Ss₁, B, Set.mem_sdiff, Set.mem_union]
    constructor
    · rintro ⟨hzSs | hzIr, hzSr⟩
      · exact Or.inl ⟨hzSs, hzSr⟩
      · refine Or.inr ⟨hzIr, fun hzU => hzSr ?_⟩
        have : z ∈ Sr ∩ U := hIr_U ▸ ⟨hzIr, hzU⟩
        exact this.1
    · rintro (⟨hzSs, hzSr⟩ | ⟨hzIr, hzU⟩)
      · exact ⟨Or.inl hzSs, hzSr⟩
      · refine ⟨Or.inr hzIr, fun hzSr => ?_⟩
        exact Set.disjoint_left.mp hdisj_SrU_IrU ⟨hzSr, hzU⟩ ⟨hzIr, hzU⟩
  have hC₁_eq : Sr ∩ Ss₁ = C ∪ (A ∩ U) := by
    ext z
    simp only [Ss₁, C, A, Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]
    constructor
    · rintro ⟨hzSr, hzSs | hzIr⟩
      · exact Or.inl ⟨hzSr, hzSs⟩
      · by_cases hzU : z ∈ U
        · exact Or.inr ⟨⟨hzSr, fun hzSs => Set.disjoint_left.mp hSs_U hzSs hzU⟩, hzU⟩
        · exact (Set.disjoint_left.mp hdisj_SrU_IrU ⟨hzSr, hzU⟩ ⟨hzIr, hzU⟩).elim
    · rintro (⟨hzSr, hzSs⟩ | ⟨⟨hzSr, _⟩, hzU⟩)
      · exact ⟨hzSr, Or.inl hzSs⟩
      · have : z ∈ Ir ∩ U := hIr_U.symm ▸ ⟨hzSr, hzU⟩
        exact ⟨hzSr, Or.inr this.1⟩
  have hC_sub_SrU : C ⊆ Sr \ U := fun z hz => ⟨hz.1, fun hzU => Set.disjoint_left.mp hSs_U hz.2 hzU⟩
  have hAU_clUc : Disjoint (A ∩ U) (closure Uᶜ) := by
    rw [Set.disjoint_left]
    intro z ⟨⟨hzSr, _⟩, hzU⟩ hz_clUc
    have hz_fr : z ∈ frontier U := by
      rw [frontier_eq_closure_inter_closure, hU_closed.closure_eq]
      exact ⟨hzU, hz_clUc⟩
    exact Set.disjoint_left.mp hSr_frU hzSr hz_fr
  have hcl_AU_subU : closure (A ∩ U) ⊆ U := closure_minimal Set.inter_subset_right hU_closed
  have hsep_A₁B₁ : MutuallySeparated (A \ U) (B ∪ (Ir \ U)) := by
    constructor
    · rw [closure_union, Set.disjoint_union_right]
      exact ⟨hsep_AB.1.mono_left Set.sdiff_subset,
        hsep_10_7.1.mono_left (Set.sdiff_subset_sdiff_left Set.sdiff_subset)⟩
    · rw [Set.disjoint_union_right]
      exact ⟨hsep_AB.2.mono_left (closure_mono Set.sdiff_subset),
        hsep_10_7.2.mono_left (closure_mono (Set.sdiff_subset_sdiff_left Set.sdiff_subset))⟩
  have hsep_A₁C₁ : MutuallySeparated (A \ U) (C ∪ (A ∩ U)) := by
    constructor
    · rw [closure_union, Set.disjoint_union_right]
      refine ⟨hsep_AC.1.mono_left Set.sdiff_subset, ?_⟩
      exact Set.disjoint_sdiff_left.mono_right hcl_AU_subU
    · rw [Set.disjoint_union_right]
      refine ⟨hsep_AC.2.mono_left (closure_mono Set.sdiff_subset), ?_⟩
      exact hAU_clUc.symm.mono_left (closure_mono (fun z hz => hz.2))
  have hsep_B₁C₁ : MutuallySeparated (B ∪ (Ir \ U)) (C ∪ (A ∩ U)) := by
    constructor
    · rw [closure_union, Set.disjoint_union_left, Set.disjoint_union_right,
        Set.disjoint_union_right]
      refine ⟨⟨hsep_BC.1, hsep_AB.2.symm.mono_right (closure_mono Set.inter_subset_left)⟩,
        ⟨hsep_10_7.2.symm.mono_right (closure_mono hC_sub_SrU),
          Set.disjoint_sdiff_left.mono_right hcl_AU_subU⟩⟩
    · rw [closure_union, Set.disjoint_union_left, Set.disjoint_union_right,
        Set.disjoint_union_right]
      refine ⟨⟨hsep_BC.2, hsep_AB.1.symm.mono_right Set.inter_subset_left⟩,
        ⟨hsep_10_7.1.symm.mono_right hC_sub_SrU,
          hAU_clUc.symm.mono_left (closure_mono (fun z hz => hz.2))⟩⟩
  refine ⟨hA₁_eq, hB₁_eq, hC₁_eq, ?_, ?_, ?_⟩
  · rwa [hA₁_eq, hB₁_eq]
  · rwa [hA₁_eq, hC₁_eq]
  · rwa [hB₁_eq, hC₁_eq]

/-- Helper for BKKPR Lemma 10.6: choose nested radii `0 < r_U < r_V` around `a ∈ D.A` avoiding
`closure (Sing s) ∪ s(E)`, staying in `OpenUnitBall n`, keeping `r⁻¹(V) × s⁻¹(V) ⊆ Ω`, and with
both boundary spheres disjoint from `Sing(r)`. -/
private lemma admissible_elim_choose_radii {n : ℕ}
    {F E : Set (ClosedUnitBall n)} {f_bdry : F ≃ₜ E}
    (D : AdmissibleDiagram n F E f_bdry)
    {Ω : Set (ClosedUnitBall n × ClosedUnitBall n)} (hΩ_open : IsOpen Ω) (hRΩ : D.R ⊆ Ω)
    {a : ClosedUnitBall n} (haA : a ∈ D.A) :
    ∃ r_U r_V : ℝ,
      0 < r_U ∧ r_U < r_V ∧
      Metric.closedBall (a : Euc n) r_V ⊆ OpenUnitBall n ∧
      Disjoint (Metric.closedBall a r_V) (closure (SingularValues D.s) ∪ D.s '' E) ∧
      ((D.r ⁻¹' Metric.closedBall a r_V) ×ˢ (D.s ⁻¹' Metric.closedBall a r_V) ⊆ Ω) ∧
      Disjoint (SingularValues D.r) (Metric.sphere a r_V) ∧
      Disjoint (SingularValues D.r) (Metric.sphere a r_U) := by
  have ha_not_bad : a ∉ closure (SingularValues D.s) ∪ D.s '' E := by
    rintro (h1 | h2)
    · exact Set.disjoint_left.mp D.disjoint_A_closure_singularValues_s haA h1
    · rw [← D.r_image_F_eq_s_image_E] at h2
      exact Set.disjoint_left.mp D.disjoint_r_image_F_singularValues_r h2 haA.1
  have hbad_closed : IsClosed (closure (SingularValues D.s) ∪ D.s '' E) :=
    isClosed_closure.union (D.E_closed.isCompact.image D.s.continuous).isClosed
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hbad_closed.isOpen_compl a ha_not_bad
  have ha_norm : ‖(a : Euc n)‖ < 1 :=
    norm_lt_one_of_notMem_ballBdry fun hb => ha_not_bad (Or.inr (D.bdry_sub_s_image_E hb))
  let r₂ : ℝ := (1 - ‖(a : Euc n)‖) / 2
  have hr₂ : 0 < r₂ := by dsimp [r₂]; linarith
  have hr₃_ex : ∃ r₃ > 0, (D.r ⁻¹' Metric.closedBall a r₃) ×ˢ (D.s ⁻¹' Metric.closedBall a r₃) ⊆ Ω := by
    have hfib_sub : (D.r ⁻¹' {a}) ×ˢ (D.s ⁻¹' {a}) ⊆ Ω := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      obtain ⟨y', hy'⟩ := D.R_total x
      have hsy' : D.s y' = a := (D.comm x y' hy').trans hx
      have hy_eq : y = y' := by
        by_contra hne
        exact haA.2 ⟨y, hy, y', hsy', hne⟩
      exact hRΩ (hy_eq ▸ hy')
    rcases Ωᶜ.eq_empty_or_nonempty with hce | hcne
    · refine ⟨1, one_pos, fun p _ => ?_⟩
      by_contra hp
      have : p ∈ (∅ : Set (ClosedUnitBall n × ClosedUnitBall n)) := hce ▸ hp
      exact this
    · let φ : ClosedUnitBall n × ClosedUnitBall n → ℝ :=
        fun p => max (dist (D.r p.1) a) (dist (D.s p.2) a)
      have hφ_cont : Continuous φ :=
        ((D.r.continuous.comp continuous_fst).dist continuous_const).max
          ((D.s.continuous.comp continuous_snd).dist continuous_const)
      obtain ⟨q, hq_comp, hq_min⟩ :=
        hΩ_open.isClosed_compl.isCompact.exists_isMinOn hcne hφ_cont.continuousOn
      have hφ_pos : 0 < φ q := by
        by_contra hle
        push Not at hle
        have h1 : D.r q.1 = a := dist_le_zero.mp (le_trans (le_max_left _ _) hle)
        have h2 : D.s q.2 = a := dist_le_zero.mp (le_trans (le_max_right _ _) hle)
        exact hq_comp (hfib_sub ⟨h1, h2⟩)
      refine ⟨φ q / 2, half_pos hφ_pos, fun p ⟨hp1, hp2⟩ => ?_⟩
      by_contra hpΩ
      have hle : φ q ≤ φ p := hq_min hpΩ
      have hmax : φ p ≤ φ q / 2 := max_le (Metric.mem_closedBall.mp hp1) (Metric.mem_closedBall.mp hp2)
      linarith
  obtain ⟨r₃, hr₃, hr₃_sub⟩ := hr₃_ex
  let r_max : ℝ := min (min (r₁ / 2) r₂) r₃
  have hr_max : 0 < r_max := lt_min (lt_min (half_pos hr₁) hr₂) hr₃
  have hDists_count : ((fun z : ClosedUnitBall n => dist z a) '' SingularValues D.r).Countable :=
    (countable_singularValues_of_isNull D.r_null).image _
  obtain ⟨r_V, hrV_Ioo, hrV_not⟩ := exists_mem_Ioo_notMem_of_countable hr_max hDists_count
  have hrV_pos : 0 < r_V := hrV_Ioo.1
  obtain ⟨r_U, hrU_Ioo, hrU_not⟩ := exists_mem_Ioo_notMem_of_countable hrV_pos hDists_count
  refine ⟨r_U, r_V, hrU_Ioo.1, hrU_Ioo.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_zero_right]
    have hrV_le_r₂ : r_V ≤ r₂ := le_trans hrV_Ioo.2.le (le_trans (min_le_left _ _) (min_le_right _ _))
    have htri : ‖z‖ ≤ ‖z - (a : Euc n)‖ + ‖(a : Euc n)‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - (a : Euc n)) (a : Euc n)
    dsimp [r₂] at hrV_le_r₂
    linarith
  · rw [Set.disjoint_left]
    intro z hzV hzbad
    have hrV_lt_r₁ : r_V < r₁ :=
      lt_of_lt_of_le hrV_Ioo.2
        (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (half_lt_self hr₁).le))
    have hz_ball : z ∈ Metric.ball a r₁ :=
      Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hzV) hrV_lt_r₁)
    exact hball₁ hz_ball hzbad
  · have hVr₃ : Metric.closedBall a r_V ⊆ Metric.closedBall a r₃ :=
      Metric.closedBall_subset_closedBall (le_trans hrV_Ioo.2.le (min_le_right _ _))
    exact Set.Subset.trans (Set.prod_mono (Set.preimage_mono hVr₃) (Set.preimage_mono hVr₃)) hr₃_sub
  · rw [Set.disjoint_left]
    intro z hzSr hzsph
    exact hrV_not ⟨z, hzSr, Metric.mem_sphere.mp hzsph⟩
  · rw [Set.disjoint_left]
    intro z hzSr hzsph
    exact hrU_not ⟨z, hzSr, Metric.mem_sphere.mp hzsph⟩

/-- Helper for BKKPR Lemma 10.9(j): glues the homeomorphisms `j` on `r⁻¹(A ∩ U)` and `e` on
`r⁻¹(C)` to obtain a homeomorphism `e₁ : r⁻¹(C₁) ≃ₜ s₁⁻¹(C₁)` matching `R₁`. -/
private lemma admissible_elim_glue_C {n : ℕ}
    (a : ClosedUnitBall n) {r_U r_V : ℝ} (hrUV : r_U < r_V)
    (r s s₁ : C(ClosedUnitBall n, ClosedUnitBall n))
    (R R₁ : Rel (ClosedUnitBall n) (ClosedUnitBall n))
    (i : ↥(Metric.closedBall a r_V) ≃ₜ ClosedUnitBall n)
    (j : ClosedUnitBall n ≃ₜ ↥(s ⁻¹' Metric.closedBall a r_V))
    (A C C₁ : Set (ClosedUnitBall n))
    (hC₁_desc : C₁ = C ∪ (A ∩ Metric.closedBall a r_U))
    (hC_notV : ∀ z ∈ C, z ∉ Metric.closedBall a r_V)
    (hAU_ballU : ∀ z ∈ A ∩ Metric.closedBall a r_U, z ∈ Metric.ball a r_U)
    (hi_U : ∀ x : ↥(Metric.closedBall a r_V), x.1 ∈ Metric.closedBall a r_U → i x = x.1)
    (hs₁_out : ∀ y, y ∉ s ⁻¹' Metric.closedBall a r_V → s₁ y = s y)
    (hs₁_in : ∀ y (hy : y ∈ s ⁻¹' Metric.closedBall a r_V), s₁ y = (i.symm (r (j.symm ⟨y, hy⟩))).1)
    (hs₁_mem_V : ∀ y ∈ s ⁻¹' Metric.closedBall a r_V, s₁ y ∈ Metric.closedBall a r_V)
    (hs₁_apply_j : ∀ x, s₁ (j x).1 = (i.symm (r x)).1)
    (hR₁_in : ∀ x y, r x ∈ Metric.ball a r_U → ((x, y) ∈ R₁ ↔ y = (j x).1))
    (hR₁_out : ∀ x y, r x ∉ Metric.closedBall a r_V → ((x, y) ∈ R₁ ↔ (x, y) ∈ R))
    (e : ↥(r ⁻¹' C) ≃ₜ ↥(s ⁻¹' C))
    (he : ∀ (x : ↥(r ⁻¹' C)) (y : ClosedUnitBall n), (x.1, y) ∈ R ↔ y = (e x).1) :
    ∃ e₁ : ↥(r ⁻¹' C₁) ≃ₜ ↥(s₁ ⁻¹' C₁),
      ∀ (x : ↥(r ⁻¹' C₁)) (y : ClosedUnitBall n), (x.1, y) ∈ R₁ ↔ y = (e₁ x).1 := by
  classical
  let V : Set (ClosedUnitBall n) := Metric.closedBall a r_V
  let U : Set (ClosedUnitBall n) := Metric.closedBall a r_U
  have hUV : U ⊆ V := Metric.closedBall_subset_closedBall hrUV.le
  have hU_ballV : U ⊆ Metric.ball a r_V := Metric.closedBall_subset_ball hrUV
  have hC_sub_C₁ : C ⊆ C₁ := by rw [hC₁_desc]; exact Set.subset_union_left
  have hr_mem_C_of_notU : ∀ x : ↥(r ⁻¹' C₁), r x.1 ∉ U → r x.1 ∈ C := fun x hxU => by
    have hxC₁ : r x.1 ∈ C ∪ (A ∩ U) := by rw [← hC₁_desc]; exact x.2
    exact hxC₁.resolve_right fun h => hxU h.2
  have hs₁_mem_C_of_notU : ∀ y : ↥(s₁ ⁻¹' C₁), s₁ y.1 ∉ U → s₁ y.1 ∈ C := fun y hyU => by
    have hyC₁ : s₁ y.1 ∈ C ∪ (A ∩ U) := by rw [← hC₁_desc]; exact y.2
    exact hyC₁.resolve_right fun h => hyU h.2
  have hy_in_sV_of_U : ∀ y : ↥(s₁ ⁻¹' C₁), s₁ y.1 ∈ U → y.1 ∈ s ⁻¹' V := by
    intro y hyU
    by_contra hy_notV
    exact hy_notV (show s y.1 ∈ V from (hs₁_out y.1 hy_notV) ▸ hUV hyU)
  have hy_in_sC_of_notU : ∀ y : ↥(s₁ ⁻¹' C₁), s₁ y.1 ∉ U → y.1 ∈ s ⁻¹' C := by
    intro y hyU
    have hyC : s₁ y.1 ∈ C := hs₁_mem_C_of_notU y hyU
    have hy_notV : y.1 ∉ s ⁻¹' V := fun hyV => hC_notV (s₁ y.1) hyC (hs₁_mem_V y.1 hyV)
    show s y.1 ∈ C; rwa [← hs₁_out y.1 hy_notV]
  have hs₁_j_on_U : ∀ x : ClosedUnitBall n, r x ∈ U → s₁ (j x).1 = r x := by
    intro x hxU
    rw [hs₁_apply_j x]
    have h1 : i.symm (r x) = ⟨r x, hUV hxU⟩ := by
      apply i.injective; rw [i.apply_symm_apply, hi_U ⟨r x, hUV hxU⟩ hxU]
    exact congrArg Subtype.val h1
  have hr_jinv_on_U : ∀ y : ClosedUnitBall n, (hyV : y ∈ s ⁻¹' V) → s₁ y ∈ U →
      r (j.symm ⟨y, hyV⟩) = s₁ y := by
    intro y hyV hyU
    have h1 : (i.symm (r (j.symm ⟨y, hyV⟩))).1 = s₁ y := (hs₁_in y hyV).symm
    have h2 : i.symm (r (j.symm ⟨y, hyV⟩)) = ⟨s₁ y, hUV hyU⟩ := Subtype.ext h1
    have h3 := congrArg i h2
    rwa [i.apply_symm_apply, hi_U ⟨s₁ y, hUV hyU⟩ hyU] at h3
  let e₁Fun : ↥(r ⁻¹' C₁) → ↥(s₁ ⁻¹' C₁) := fun x =>
    if hxU : r x.1 ∈ U then
      ⟨(j x.1).1, by show s₁ (j x.1).1 ∈ C₁; rw [hs₁_j_on_U x.1 hxU]; exact x.2⟩
    else
      ⟨(e ⟨x.1, hr_mem_C_of_notU x hxU⟩).1, by
        have hyC : s (e ⟨x.1, hr_mem_C_of_notU x hxU⟩).1 ∈ C :=
          (e ⟨x.1, hr_mem_C_of_notU x hxU⟩).2
        have hy_notV : (e ⟨x.1, hr_mem_C_of_notU x hxU⟩).1 ∉ s ⁻¹' V :=
          fun h => hC_notV _ hyC h
        show s₁ (e ⟨x.1, hr_mem_C_of_notU x hxU⟩).1 ∈ C₁
        rw [hs₁_out _ hy_notV]
        exact hC_sub_C₁ hyC⟩
  let e₁Inv : ↥(s₁ ⁻¹' C₁) → ↥(r ⁻¹' C₁) := fun y =>
    if hyU : s₁ y.1 ∈ U then
      ⟨j.symm ⟨y.1, hy_in_sV_of_U y hyU⟩, by
        show r (j.symm ⟨y.1, hy_in_sV_of_U y hyU⟩) ∈ C₁
        rw [hr_jinv_on_U y.1 (hy_in_sV_of_U y hyU) hyU]
        exact y.2⟩
    else
      ⟨(e.symm ⟨y.1, hy_in_sC_of_notU y hyU⟩).1,
        hC_sub_C₁ (e.symm ⟨y.1, hy_in_sC_of_notU y hyU⟩).2⟩
  have he₁_left : ∀ x, e₁Inv (e₁Fun x) = x := by
    intro x
    apply Subtype.ext
    by_cases hxU : r x.1 ∈ U
    · have hfx : (e₁Fun x).1 = (j x.1).1 := by simp [e₁Fun, hxU]
      have hsU : s₁ (e₁Fun x).1 ∈ U := by rw [hfx, hs₁_j_on_U x.1 hxU]; exact hxU
      change (e₁Inv (e₁Fun x)).1 = x.1
      have heval : (e₁Inv (e₁Fun x)).1 = j.symm ⟨(e₁Fun x).1, hy_in_sV_of_U (e₁Fun x) hsU⟩ := by
        simp [e₁Inv, hsU]
      rw [heval]
      have hsub : (⟨(e₁Fun x).1, hy_in_sV_of_U (e₁Fun x) hsU⟩ : ↥(s ⁻¹' V)) = j x.1 :=
        Subtype.ext hfx
      rw [hsub, j.symm_apply_apply]
    · have hxC : r x.1 ∈ C := hr_mem_C_of_notU x hxU
      have hfx : (e₁Fun x).1 = (e ⟨x.1, hxC⟩).1 := by simp [e₁Fun, hxU]
      have hyC : s (e ⟨x.1, hxC⟩).1 ∈ C := (e ⟨x.1, hxC⟩).2
      have hy_notV : (e ⟨x.1, hxC⟩).1 ∉ s ⁻¹' V := fun h => hC_notV _ hyC h
      have hs_eq : s₁ (e₁Fun x).1 = s (e ⟨x.1, hxC⟩).1 := by rw [hfx, hs₁_out _ hy_notV]
      have hs_notU : s₁ (e₁Fun x).1 ∉ U := fun hU => hC_notV _ hyC (hs_eq ▸ hUV hU)
      have heval : (e₁Inv (e₁Fun x)).1 = (e.symm ⟨(e₁Fun x).1, hy_in_sC_of_notU (e₁Fun x) hs_notU⟩).1 := by
        simp [e₁Inv, hs_notU]
      rw [heval]
      have hsub : (⟨(e₁Fun x).1, hy_in_sC_of_notU (e₁Fun x) hs_notU⟩ : ↥(s ⁻¹' C)) =
          e ⟨x.1, hxC⟩ := Subtype.ext hfx
      rw [hsub, e.symm_apply_apply]
  have he₁_right : ∀ y, e₁Fun (e₁Inv y) = y := by
    intro y
    apply Subtype.ext
    by_cases hyU : s₁ y.1 ∈ U
    · have hyV : y.1 ∈ s ⁻¹' V := hy_in_sV_of_U y hyU
      have hgy : (e₁Inv y).1 = j.symm ⟨y.1, hyV⟩ := by simp [e₁Inv, hyU]
      have hrU : r (e₁Inv y).1 ∈ U := by rw [hgy, hr_jinv_on_U y.1 hyV hyU]; exact hyU
      have heval : (e₁Fun (e₁Inv y)).1 = (j (e₁Inv y).1).1 := by simp [e₁Fun, hrU]
      rw [heval, hgy, j.apply_symm_apply]
    · have hyC : y.1 ∈ s ⁻¹' C := hy_in_sC_of_notU y hyU
      have hgy : (e₁Inv y).1 = (e.symm ⟨y.1, hyC⟩).1 := by simp [e₁Inv, hyU]
      have hxC : r (e.symm ⟨y.1, hyC⟩).1 ∈ C := (e.symm ⟨y.1, hyC⟩).2
      have hr_notU : r (e₁Inv y).1 ∉ U := fun hU => hC_notV _ hxC (hgy ▸ hUV hU)
      have heval : (e₁Fun (e₁Inv y)).1 = (e ⟨(e₁Inv y).1, hr_mem_C_of_notU (e₁Inv y) hr_notU⟩).1 := by
        simp [e₁Fun, hr_notU]
      rw [heval]
      have hsub : (⟨(e₁Inv y).1, hr_mem_C_of_notU (e₁Inv y) hr_notU⟩ : ↥(r ⁻¹' C)) =
          e.symm ⟨y.1, hyC⟩ := Subtype.ext hgy
      rw [hsub, e.apply_symm_apply]
  have he₁_cont : Continuous e₁Fun := by
    let K_in : Set ↥(r ⁻¹' C₁) := {x | r x.1 ∈ U}
    let K_out : Set ↥(r ⁻¹' C₁) := {x | r x.1 ∉ Metric.ball a r_V}
    have hK_in : IsClosed K_in :=
      Metric.isClosed_closedBall.preimage (r.continuous.comp continuous_subtype_val)
    have hK_out : IsClosed K_out :=
      (Metric.isOpen_ball.preimage (r.continuous.comp continuous_subtype_val)).isClosed_compl
    have hunion : K_in ∪ K_out = Set.univ := by
      ext x
      simp only [K_in, K_out, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hxC₁ : r x.1 ∈ C ∪ (A ∩ U) := by rw [← hC₁_desc]; exact x.2
      rcases hxC₁ with hC | hAU
      · exact Or.inr fun h => hC_notV _ hC (Metric.ball_subset_closedBall h)
      · exact Or.inl hAU.2
    have hc_in : ContinuousOn e₁Fun K_in := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.subtype_mk
        ((continuous_subtype_val.comp (j.continuous.comp
          (continuous_subtype_val.comp continuous_subtype_val))).congr fun x => ?_) _
      have hxU : r x.1.1 ∈ U := x.2
      change (j x.1.1).1 = (e₁Fun x.1).1
      simp [e₁Fun, hxU]
    have hc_out : ContinuousOn e₁Fun K_out := by
      rw [continuousOn_iff_continuous_domRestrict]
      have htoC : Continuous (fun x : ↥K_out =>
          (⟨x.1.1, hr_mem_C_of_notU x.1 (fun hU => x.2 (hU_ballV hU))⟩ : ↥(r ⁻¹' C))) :=
        Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
      refine Continuous.subtype_mk
        ((continuous_subtype_val.comp (e.continuous.comp htoC)).congr fun x => ?_) _
      have hx_notU : r x.1.1 ∉ U := fun hU => x.2 (hU_ballV hU)
      change (e ⟨x.1.1, hr_mem_C_of_notU x.1 hx_notU⟩).1 = (e₁Fun x.1).1
      simp [e₁Fun, hx_notU]
    rw [← continuousOn_univ, ← hunion]
    exact hc_in.union_of_isClosed hc_out hK_in hK_out
  have he₁Inv_cont : Continuous e₁Inv := by
    let L_in : Set ↥(s₁ ⁻¹' C₁) := {y | s₁ y.1 ∈ U}
    let L_out : Set ↥(s₁ ⁻¹' C₁) := {y | s₁ y.1 ∉ Metric.ball a r_V}
    have hL_in : IsClosed L_in :=
      Metric.isClosed_closedBall.preimage (s₁.continuous.comp continuous_subtype_val)
    have hL_out : IsClosed L_out :=
      (Metric.isOpen_ball.preimage (s₁.continuous.comp continuous_subtype_val)).isClosed_compl
    have hunion : L_in ∪ L_out = Set.univ := by
      ext y
      simp only [L_in, L_out, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hyC₁ : s₁ y.1 ∈ C ∪ (A ∩ U) := by rw [← hC₁_desc]; exact y.2
      rcases hyC₁ with hC | hAU
      · exact Or.inr fun h => hC_notV _ hC (Metric.ball_subset_closedBall h)
      · exact Or.inl hAU.2
    have hc_in : ContinuousOn e₁Inv L_in := by
      rw [continuousOn_iff_continuous_domRestrict]
      have htoV : Continuous (fun y : ↥L_in =>
          (⟨y.1.1, hy_in_sV_of_U y.1 y.2⟩ : ↥(s ⁻¹' V))) :=
        Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
      refine Continuous.subtype_mk
        ((j.symm.continuous.comp htoV).congr fun y => ?_) _
      have hyU : s₁ y.1.1 ∈ U := y.2
      change j.symm ⟨y.1.1, hy_in_sV_of_U y.1 hyU⟩ = (e₁Inv y.1).1
      simp [e₁Inv, hyU]
    have hc_out : ContinuousOn e₁Inv L_out := by
      rw [continuousOn_iff_continuous_domRestrict]
      have htoC : Continuous (fun y : ↥L_out =>
          (⟨y.1.1, hy_in_sC_of_notU y.1 (fun hU => y.2 (hU_ballV hU))⟩ : ↥(s ⁻¹' C))) :=
        Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
      refine Continuous.subtype_mk
        ((continuous_subtype_val.comp (e.symm.continuous.comp htoC)).congr fun y => ?_) _
      have hy_notU : s₁ y.1.1 ∉ U := fun hU => y.2 (hU_ballV hU)
      change (e.symm ⟨y.1.1, hy_in_sC_of_notU y.1 hy_notU⟩).1 = (e₁Inv y.1).1
      simp [e₁Inv, hy_notU]
    rw [← continuousOn_univ, ← hunion]
    exact hc_in.union_of_isClosed hc_out hL_in hL_out
  let e₁ : ↥(r ⁻¹' C₁) ≃ₜ ↥(s₁ ⁻¹' C₁) :=
    { toFun := e₁Fun
      invFun := e₁Inv
      left_inv := he₁_left
      right_inv := he₁_right
      continuous_toFun := he₁_cont
      continuous_invFun := he₁Inv_cont }
  refine ⟨e₁, fun x y => ?_⟩
  by_cases hxU : r x.1 ∈ U
  · have hxAU : r x.1 ∈ A ∩ U :=
      (hC₁_desc ▸ x.2 : r x.1 ∈ C ∪ (A ∩ U)).resolve_left fun hC => hC_notV _ hC (hUV hxU)
    have he₁x : (e₁ x).1 = (j x.1).1 := by simp [e₁, e₁Fun, hxU]
    rw [he₁x]
    exact hR₁_in x.1 y (hAU_ballU _ hxAU)
  · have hxC : r x.1 ∈ C := hr_mem_C_of_notU x hxU
    have he₁x : (e₁ x).1 = (e ⟨x.1, hxC⟩).1 := by simp [e₁, e₁Fun, hxU]
    rw [he₁x, hR₁_out x.1 y (hC_notV _ hxC)]
    exact he ⟨x.1, hxC⟩ y

/-- Single-point elimination step of BKKPR Lemma 10.6 (incorporating Lemmas 10.7, 10.8, 10.9):
eliminates a single point `a ∈ D.A` while keeping `r` fixed and staying inside an open
neighborhood `Ω ⊇ D.R`. -/
private theorem admissible_elim_point {n : ℕ}
    {F E : Set (ClosedUnitBall n)} {f_bdry : F ≃ₜ E}
    (D : AdmissibleDiagram n F E f_bdry)
    {Ω : Set (ClosedUnitBall n × ClosedUnitBall n)} (hΩ_open : IsOpen Ω) (hRΩ : D.R ⊆ Ω)
    {a : ClosedUnitBall n} (haA : a ∈ D.A) :
    ∃ D₁ : AdmissibleDiagram n F E f_bdry,
      D₁.r = D.r ∧ D₁.R ⊆ Ω ∧ D₁.A ⊆ D.A \ {a} := by
  classical
  -- Step 1: Choose nested balls `U ⊆ int(V)` around `a`.
  obtain ⟨r_U, r_V, hrU_pos, hrUV, hV_openBall, hV_disj_bad, hV_prod_Ω, hSr_sphV, hSr_sphU⟩ :=
    admissible_elim_choose_radii D hΩ_open hRΩ haA
  have hrV_pos : 0 < r_V := lt_trans hrU_pos hrUV
  let V : Set (ClosedUnitBall n) := Metric.closedBall a r_V
  let U : Set (ClosedUnitBall n) := Metric.closedBall a r_U
  have hUV : U ⊆ V := Metric.closedBall_subset_closedBall hrUV.le
  have hV_closedBall : Metric.closedBall (a : Euc n) r_V ⊆ ClosedUnitBall n :=
    Set.Subset.trans hV_openBall Metric.ball_subset_closedBall
  have hU_openBall : Metric.closedBall (a : Euc n) r_U ⊆ OpenUnitBall n :=
    Set.Subset.trans (Metric.closedBall_subset_closedBall hrUV.le) hV_openBall
  have hV_disj_Ss : Disjoint V (SingularValues D.s) :=
    (hV_disj_bad.mono_right Set.subset_union_left).mono_right subset_closure
  have hV_disj_sE : Disjoint V (D.s '' E) := hV_disj_bad.mono_right Set.subset_union_right
  have hV_disj_rF : Disjoint V (D.r '' F) := D.r_image_F_eq_s_image_E.symm ▸ hV_disj_sE
  have hV_disj_bdry : Disjoint V (BallBdry n) := hV_disj_sE.mono_right D.bdry_sub_s_image_E
  have hfrU_eq : frontier U = Metric.sphere a r_U :=
    frontier_closedBall_closedUnitBall a hrU_pos hU_openBall
  -- Step 2: Homeomorphism `s_V : s⁻¹(V) ≃ₜ V`.
  let sVFun : ↥(D.s ⁻¹' V) → ↥V := fun y => ⟨D.s y.1, y.2⟩
  have hsV_cont : Continuous sVFun :=
    Continuous.subtype_mk (D.s.continuous.comp continuous_subtype_val) _
  have hsV_inj : Function.Injective sVFun := by
    intro y₁ y₂ hEq
    by_contra hne
    have hval : D.s y₁.1 = D.s y₂.1 := congrArg Subtype.val hEq
    have hsing : D.s y₁.1 ∈ SingularValues D.s :=
      ⟨y₁.1, rfl, y₂.1, hval.symm, fun h => hne (Subtype.ext h)⟩
    exact Set.disjoint_left.mp hV_disj_Ss y₁.2 hsing
  have hsV_surj : Function.Surjective sVFun := by
    intro v
    obtain ⟨y, hy⟩ := D.s_surj v.1
    exact ⟨⟨y, by show D.s y ∈ V; rw [hy]; exact v.2⟩, Subtype.ext hy⟩
  have : CompactSpace ↥(D.s ⁻¹' V) :=
    isCompact_iff_compactSpace.mp (Metric.isClosed_closedBall.preimage D.s.continuous).isCompact
  let s_V : ↥(D.s ⁻¹' V) ≃ₜ ↥V :=
    hsV_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective sVFun ⟨hsV_inj, hsV_surj⟩)
  -- Step 3: Radial stretching `i₀ : V ≃ₜ Dⁿ` and general-position perturbation `i = h_gp ∘ i₀`.
  obtain ⟨i₀, hi₀_U, hi₀_bdry⟩ := exists_radialStretchHomeo a hrU_pos hrUV hV_openBall
  let G : Set (ClosedUnitBall n) := BallBdry n ∪ U
  let Q : Set (ClosedUnitBall n) := SingularValues D.r \ U
  let P₀ : Set (ClosedUnitBall n) := i₀ '' (((↑) : ↥V → ClosedUnitBall n) ⁻¹' Q)
  have hG_closed : IsClosed G := (isClosed_ballBdry n).union Metric.isClosed_closedBall
  have hQ_disj_G : Disjoint Q G := by
    rw [Set.disjoint_union_right]
    exact ⟨D.disjoint_ballBdry_singularValues_r.symm.mono_left Set.sdiff_subset,
      Set.disjoint_sdiff_left⟩
  have hP₀_disj_G : Disjoint P₀ G := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hxQ, rfl⟩ (hbd | hU)
    · have hxsph : x.1 ∈ Metric.sphere a r_V := (hi₀_bdry x).mp hbd
      exact Set.disjoint_left.mp hSr_sphV hxQ.1 hxsph
    · let uV : ↥V := ⟨i₀ x, hUV hU⟩
      have hEq : i₀ uV = i₀ x := hi₀_U uV hU
      have hxu : x.1 = i₀ x := (congrArg Subtype.val (i₀.injective hEq)).symm
      exact hxQ.2 (hxu.symm ▸ hU)
  have hQ_count : Q.Countable :=
    (countable_singularValues_of_isNull D.r_null).mono Set.sdiff_subset
  have hP₀_count : P₀.Countable :=
    (hQ_count.preimage_of_injOn (Subtype.val_injective.injOn)).image i₀
  have hQ_nd : IsNowhereDense Q := isNowhereDense_mono D.r_nd Set.sdiff_subset
  have hP₀_nd : IsNowhereDense P₀ :=
    isNowhereDense_image_homeomorph i₀
      (isNowhereDense_preimage_val_closedBall a hrV_pos hV_openBall hQ_nd)
  obtain ⟨h_gp, hgp_fix, -, hgp_sep⟩ :=
    general_position_lemma G hG_closed Set.subset_union_left P₀ Q hP₀_disj_G hQ_disj_G
      hP₀_count hQ_count hP₀_nd hQ_nd one_pos
  let i : ↥V ≃ₜ ClosedUnitBall n := i₀.trans h_gp
  have hi_U : ∀ x : ↥V, x.1 ∈ U → i x = x.1 := by
    intro x hxU
    change h_gp (i₀ x) = x.1
    rw [hi₀_U x hxU, hgp_fix x.1 (Or.inr hxU)]
  have hi_bdry : ∀ x : ↥V, i x ∈ BallBdry n ↔ x.1 ∈ Metric.sphere a r_V := by
    intro x
    change h_gp (i₀ x) ∈ BallBdry n ↔ x.1 ∈ Metric.sphere a r_V
    rw [← hi₀_bdry x]
    constructor
    · intro hbd
      have hfix := hgp_fix (h_gp (i₀ x)) (Or.inl hbd)
      have hEq : i₀ x = h_gp (i₀ x) := h_gp.injective hfix.symm
      rwa [hEq]
    · intro hbd
      rw [hgp_fix (i₀ x) (Or.inl hbd)]
      exact hbd
  have hi_sep : MutuallySeparated (i '' (((↑) : ↥V → ClosedUnitBall n) ⁻¹' Q)) Q := by
    have hEq : i '' (((↑) : ↥V → ClosedUnitBall n) ⁻¹' Q) = h_gp '' P₀ := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨i₀ x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    rwa [hEq]
  -- Step 4: Apply Lemma 10.7.
  obtain ⟨hIr_sub_ball, hIr_inter_U, hsep_10_7⟩ :=
    lemma_10_7 a hrU_pos hrUV hV_openBall (SingularValues D.r)
      D.disjoint_ballBdry_singularValues_r i hi_U hi_bdry hi_sep
  let I_r : Set (ClosedUnitBall n) := ((↑) : ↥V → ClosedUnitBall n) '' (i.symm '' SingularValues D.r)
  -- Step 5: Construct `j : Dⁿ ≃ₜ s⁻¹(V)` via the Alexander Trick.
  let rBdryFun : BallBdry n → BallBdry n := fun x =>
    ⟨D.r x.1, by
      have : x.1 ∈ D.r ⁻¹' BallBdry n := D.r_preimage_bdry.symm ▸ x.2
      exact this⟩
  have hrBdry_cont : Continuous rBdryFun :=
    Continuous.subtype_mk (D.r.continuous.comp continuous_subtype_val) _
  have hrBdry_inj : Function.Injective rBdryFun := by
    intro x₁ x₂ hEq
    exact Subtype.ext (D.r_inj_F x₁.1 x₂.1 (congrArg Subtype.val hEq) (D.bdry_sub_F x₁.2))
  have hrBdry_surj : Function.Surjective rBdryFun := by
    intro y
    obtain ⟨x, hx⟩ := D.r_surj y.1
    have hxB : x ∈ BallBdry n := by
      rw [← D.r_preimage_bdry]
      exact show D.r x ∈ BallBdry n from hx ▸ y.2
    exact ⟨⟨x, hxB⟩, Subtype.ext hx⟩
  have : CompactSpace (BallBdry n) := isCompact_iff_compactSpace.mp (isClosed_ballBdry n).isCompact
  let r_bdry : BallBdry n ≃ₜ BallBdry n :=
    hrBdry_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective rBdryFun ⟨hrBdry_inj, hrBdry_surj⟩)
  -- Keep only the boundary property of the affine homeomorphism, so that the kernel never unfolds its formula.
  obtain ⟨ballHomeo, hballHomeo⟩ : ∃ b : ClosedUnitBall n ≃ₜ ↥V,
      ∀ x : ClosedUnitBall n, (b x).1 ∈ Metric.sphere a r_V ↔ x ∈ BallBdry n :=
    ⟨affineBallHomeo a hrV_pos hV_closedBall, affineBallHomeo_mem_sphere_iff a hrV_pos hV_closedBall⟩
  let φFun : BallBdry n → BallBdry n := fun x =>
    ⟨ballHomeo.symm (i.symm (r_bdry x).1), by
      have hsph : (i.symm (r_bdry x).1).1 ∈ Metric.sphere a r_V := by
        rw [← hi_bdry, i.apply_symm_apply]; exact (r_bdry x).2
      rw [← hballHomeo]
      simpa using hsph⟩
  let φInv : BallBdry n → BallBdry n := fun y =>
    r_bdry.symm ⟨i (ballHomeo y.1),
      (hi_bdry (ballHomeo y.1)).mpr
        ((hballHomeo y.1).mpr y.2)⟩
  let φ : BallBdry n ≃ₜ BallBdry n :=
    { toFun := φFun
      invFun := φInv
      left_inv := fun x => by
        apply r_bdry.injective
        change r_bdry (r_bdry.symm _) = r_bdry x
        rw [r_bdry.apply_symm_apply]
        apply Subtype.ext
        simp [φFun]
      right_inv := fun y => by
        apply Subtype.ext
        change ballHomeo.symm (i.symm (r_bdry (r_bdry.symm _)).1) = y.1
        simp
      continuous_toFun :=
        Continuous.subtype_mk
          (ballHomeo.symm.continuous.comp
            (i.symm.continuous.comp (continuous_subtype_val.comp r_bdry.continuous))) _
      continuous_invFun :=
        r_bdry.symm.continuous.comp
          (Continuous.subtype_mk
            (i.continuous.comp (ballHomeo.continuous.comp continuous_subtype_val)) _) }
  obtain ⟨alex, halex⟩ : ∃ A : ClosedUnitBall n ≃ₜ ClosedUnitBall n,
      ∀ x : BallBdry n, A x.1 = (φ x).1 := ⟨alexanderHomeo φ, alexanderHomeo_apply_ballBdry φ⟩
  let j : ClosedUnitBall n ≃ₜ ↥(D.s ⁻¹' V) :=
    alex.trans (ballHomeo.trans s_V.symm)
  have hj_bdry : ∀ x : ClosedUnitBall n, x ∈ BallBdry n → D.s (j x).1 = (i.symm (D.r x)).1 := by
    intro x hx
    have h1 : alex x = (φ ⟨x, hx⟩).1 := halex ⟨x, hx⟩
    have h2 : j x = s_V.symm (i.symm (D.r x)) := by
      change s_V.symm (ballHomeo (alex x)) = s_V.symm (i.symm (D.r x))
      rw [h1]
      change s_V.symm (ballHomeo (ballHomeo.symm (i.symm (r_bdry ⟨x, hx⟩).1))) =
        s_V.symm (i.symm (D.r x))
      rw [ballHomeo.apply_symm_apply]
      rfl
    have h3 : s_V (j x) = i.symm (D.r x) := by rw [h2, s_V.apply_symm_apply]
    exact congrArg Subtype.val h3
  have hs1_bdry_match : ∀ y : ↥(D.s ⁻¹' V), D.s y.1 ∈ Metric.sphere a r_V →
      (i.symm (D.r (j.symm y))).1 = D.s y.1 := by
    intro y hy_sph
    have hzB : i (s_V y) ∈ BallBdry n := (hi_bdry (s_V y)).mpr hy_sph
    let x : BallBdry n := r_bdry.symm ⟨i (s_V y), hzB⟩
    have hrx : D.r x.1 = i (s_V y) := congrArg Subtype.val (r_bdry.apply_symm_apply ⟨i (s_V y), hzB⟩)
    have hsjx : D.s (j x.1).1 = D.s y.1 := by
      rw [hj_bdry x.1 x.2, hrx, i.symm_apply_apply]; rfl
    have hjx_eq : j x.1 = y := s_V.injective (Subtype.ext hsjx)
    have hjinv : j.symm y = x.1 := by rw [← hjx_eq, j.symm_apply_apply]
    rw [hjinv, hrx, i.symm_apply_apply]; rfl
  -- Step 6: Define `s₁ : C(Dⁿ, Dⁿ)` and prove continuity.
  let s₁Fun : ClosedUnitBall n → ClosedUnitBall n := fun y =>
    if hy : y ∈ D.s ⁻¹' V then (i.symm (D.r (j.symm ⟨y, hy⟩))).1 else D.s y
  have hs₁_on_out : ∀ y : ClosedUnitBall n, D.s y ∉ Metric.ball a r_V → s₁Fun y = D.s y := by
    intro y hy
    dsimp only [s₁Fun]
    split_ifs with hyV
    · have hle : dist (D.s y) a ≤ r_V := Metric.mem_closedBall.mp hyV
      have hge : r_V ≤ dist (D.s y) a := not_lt.mp (fun hlt => hy (Metric.mem_ball.mpr hlt))
      exact hs1_bdry_match ⟨y, hyV⟩ (Metric.mem_sphere.mpr (le_antisymm hle hge))
    · rfl
  have hs₁_cont : Continuous s₁Fun := by
    let K₁ : Set (ClosedUnitBall n) := D.s ⁻¹' V
    let K₂ : Set (ClosedUnitBall n) := (D.s ⁻¹' Metric.ball a r_V)ᶜ
    have hK₁ : IsClosed K₁ := Metric.isClosed_closedBall.preimage D.s.continuous
    have hK₂ : IsClosed K₂ := (Metric.isOpen_ball.preimage D.s.continuous).isClosed_compl
    have hunion : K₁ ∪ K₂ = Set.univ := by
      ext y; simp only [K₁, K₂, Set.mem_union, Set.mem_compl_iff, Set.mem_preimage, Set.mem_univ,
        iff_true]
      by_cases hy : D.s y ∈ Metric.ball a r_V
      · exact Or.inl (Metric.ball_subset_closedBall hy)
      · exact Or.inr hy
    have hc₁ : ContinuousOn s₁Fun K₁ := by
      have hcont_sub : Continuous (fun y : ↥K₁ => (i.symm (D.r (j.symm y))).1) :=
        continuous_subtype_val.comp (i.symm.continuous.comp (D.r.continuous.comp j.symm.continuous))
      rw [continuousOn_iff_continuous_domRestrict]
      refine hcont_sub.congr fun y => ?_
      change (i.symm (D.r (j.symm y))).1 = s₁Fun y.1
      dsimp only [s₁Fun]
      rw [dite_eq_left y.2]
    have hc₂ : ContinuousOn s₁Fun K₂ :=
      D.s.continuous.continuousOn.congr fun y hy => hs₁_on_out y hy
    rw [← continuousOn_univ, ← hunion]
    exact hc₁.union_of_isClosed hc₂ hK₁ hK₂
  let s₁ : C(ClosedUnitBall n, ClosedUnitBall n) := ⟨s₁Fun, hs₁_cont⟩
  have hs₁_out_eq : ∀ y, y ∉ D.s ⁻¹' V → s₁ y = D.s y := fun y hy => by
    change s₁Fun y = D.s y
    dsimp only [s₁Fun]
    rw [dite_eq_right hy]
  have hs₁_in_eq : ∀ y (hy : y ∈ D.s ⁻¹' V), s₁ y = (i.symm (D.r (j.symm ⟨y, hy⟩))).1 := fun y hy => by
    change s₁Fun y = _
    dsimp only [s₁Fun]
    rw [dite_eq_left hy]
  have hs₁_mem_V : ∀ y ∈ D.s ⁻¹' V, s₁ y ∈ V := fun y hy => by
    rw [hs₁_in_eq y hy]; exact (i.symm (D.r (j.symm ⟨y, hy⟩))).2
  have hs₁_apply_j : ∀ x : ClosedUnitBall n, s₁ (j x).1 = (i.symm (D.r x)).1 := fun x => by
    rw [hs₁_in_eq (j x).1 (j x).2, j.symm_apply_apply]
  have hs₁_preimage_out : ∀ z : ClosedUnitBall n, z ∉ V → s₁ ⁻¹' {z} = D.s ⁻¹' {z} := by
    intro z hzV
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hy
      have hy_notV : y ∉ D.s ⁻¹' V := fun hyV => hzV (hy ▸ hs₁_mem_V y hyV)
      rwa [← hs₁_out_eq y hy_notV]
    · intro hy
      have hy_notV : y ∉ D.s ⁻¹' V := fun hyV => hzV (hy ▸ hyV)
      rwa [hs₁_out_eq y hy_notV]
  have hs₁_preimage_in : ∀ v : ↥V, s₁ ⁻¹' {v.1} = (fun x => (j x).1) '' (D.r ⁻¹' {i v}) := by
    intro v
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image]
    constructor
    · intro hy
      have hyV : y ∈ D.s ⁻¹' V := by
        by_contra hy_notV
        exact hy_notV (show D.s y ∈ V from ((hs₁_out_eq y hy_notV).symm.trans hy).symm ▸ v.2)
      refine ⟨j.symm ⟨y, hyV⟩, ?_, by simp⟩
      have h1 : (i.symm (D.r (j.symm ⟨y, hyV⟩))).1 = v.1 := (hs₁_in_eq y hyV).symm.trans hy
      have h2 : i.symm (D.r (j.symm ⟨y, hyV⟩)) = v := Subtype.ext h1
      simpa using congrArg i h2
    · rintro ⟨x, hx, rfl⟩
      rw [hs₁_apply_j x, show D.r x = i v from hx, i.symm_apply_apply]
  have hs₁_surj : Function.Surjective s₁ := by
    intro z
    by_cases hzV : z ∈ V
    · obtain ⟨x, hx⟩ := D.r_surj (i ⟨z, hzV⟩)
      exact ⟨(j x).1, by rw [hs₁_apply_j x, hx, i.symm_apply_apply]⟩
    · obtain ⟨y, hy⟩ := D.s_surj z
      have hy_notV : y ∉ D.s ⁻¹' V := fun hyV => hzV (hy ▸ hyV)
      exact ⟨y, by rw [hs₁_out_eq y hy_notV, hy]⟩
  -- Step 7: Define `R₁` as the union of three closed pieces (Lemma 10.8).
  let R₁_out : Rel (ClosedUnitBall n) (ClosedUnitBall n) :=
    {p | D.r p.1 ∉ Metric.ball a r_V ∧ p ∈ D.R}
  let R₁_ann : Rel (ClosedUnitBall n) (ClosedUnitBall n) :=
    {p | D.r p.1 ∈ V \ Metric.ball a r_U ∧ p.2 ∈ D.s ⁻¹' V ∧ s₁ p.2 = D.r p.1}
  let R₁_in : Rel (ClosedUnitBall n) (ClosedUnitBall n) :=
    {p | D.r p.1 ∈ U ∧ p.2 = (j p.1).1}
  let R₁ : Rel (ClosedUnitBall n) (ClosedUnitBall n) := (R₁_out ∪ R₁_ann) ∪ R₁_in
  have hR₁_closed : IsClosed R₁ := by
    have hc_out : IsClosed R₁_out :=
      ((Metric.isOpen_ball.preimage (D.r.continuous.comp continuous_fst)).isClosed_compl).inter
        D.R_closed
    have hc_ann : IsClosed R₁_ann :=
      ((Metric.isClosed_closedBall.sdiff Metric.isOpen_ball).preimage
        (D.r.continuous.comp continuous_fst)).inter
      ((Metric.isClosed_closedBall.preimage (D.s.continuous.comp continuous_snd)).inter
        (isClosed_eq (s₁.continuous.comp continuous_snd) (D.r.continuous.comp continuous_fst)))
    have hc_in : IsClosed R₁_in :=
      (Metric.isClosed_closedBall.preimage (D.r.continuous.comp continuous_fst)).inter
        (isClosed_eq continuous_snd (continuous_subtype_val.comp (j.continuous.comp continuous_fst)))
    exact (hc_out.union hc_ann).union hc_in
  have hR₁_sub_Ω : R₁ ⊆ Ω := by
    rintro ⟨x, y⟩ ((h | h) | h)
    · exact hRΩ h.2
    · exact hV_prod_Ω ⟨h.1.1, h.2.1⟩
    · have hyj : y = (j x).1 := h.2
      exact hV_prod_Ω ⟨hUV h.1, hyj ▸ (j x).2⟩
  have hR₁_comm : ∀ x y, (x, y) ∈ R₁ → s₁ y = D.r x := by
    rintro x y ((h | h) | h)
    · have hsy : D.s y = D.r x := D.comm x y h.2
      change s₁Fun y = D.r x
      rw [hs₁_on_out y (hsy.symm ▸ h.1), hsy]
    · exact h.2.2
    · have hyj : y = (j x).1 := h.2
      rw [hyj, hs₁_apply_j x]
      have hsymm : i.symm (D.r x) = ⟨D.r x, hUV h.1⟩ := by
        apply i.injective
        rw [i.apply_symm_apply, hi_U ⟨D.r x, hUV h.1⟩ h.1]
      exact congrArg Subtype.val hsymm
  have hR₁_total : R₁.IsTotal := by
    intro x
    by_cases hball : D.r x ∈ Metric.ball a r_V
    · by_cases hU : D.r x ∈ U
      · exact ⟨(j x).1, Or.inr ⟨hU, rfl⟩⟩
      · have hnotballU : D.r x ∉ Metric.ball a r_U := fun h => hU (Metric.ball_subset_closedBall h)
        obtain ⟨x', hx'⟩ := D.r_surj (i ⟨D.r x, Metric.ball_subset_closedBall hball⟩)
        refine ⟨(j x').1, Or.inl (Or.inr ⟨⟨Metric.ball_subset_closedBall hball, hnotballU⟩,
          (j x').2, ?_⟩)⟩
        rw [hs₁_apply_j x', hx', i.symm_apply_apply]
    · obtain ⟨y, hy⟩ := D.R_total x
      exact ⟨y, Or.inl (Or.inl ⟨hball, hy⟩)⟩
  have hR₁_surj : R₁.IsSurj := by
    intro y
    by_cases hyV : y ∈ D.s ⁻¹' V
    · by_cases hyU : s₁ y ∈ U
      · let x : ClosedUnitBall n := j.symm ⟨y, hyV⟩
        have hrx : D.r x = s₁ y := by
          have h1 : (i.symm (D.r x)).1 = s₁ y := (hs₁_in_eq y hyV).symm
          have h2 : i.symm (D.r x) = ⟨s₁ y, hUV hyU⟩ := Subtype.ext h1
          have h3 := congrArg i h2
          rwa [i.apply_symm_apply, hi_U ⟨s₁ y, hUV hyU⟩ hyU] at h3
        exact ⟨x, Or.inr ⟨hrx.symm ▸ hyU, by simp [x]⟩⟩
      · have hnotballU : s₁ y ∉ Metric.ball a r_U := fun h => hyU (Metric.ball_subset_closedBall h)
        obtain ⟨x, hx⟩ := D.r_surj (s₁ y)
        exact ⟨x, Or.inl (Or.inr ⟨⟨hx.symm ▸ hs₁_mem_V y hyV, hx.symm ▸ hnotballU⟩, hyV, hx.symm⟩)⟩
    · obtain ⟨x, hx⟩ := D.R_surj y
      have hrx : D.r x = D.s y := (D.comm x y hx).symm
      have hnotballV : D.r x ∉ Metric.ball a r_V :=
        fun h => hyV (show D.s y ∈ V from hrx ▸ Metric.ball_subset_closedBall h)
      exact ⟨x, Or.inl (Or.inl ⟨hnotballV, hx⟩)⟩
  -- Step 8: Boundary and singular-value properties (Lemma 10.9).
  have hR₁_on_F : ∀ (x : F) (y : ClosedUnitBall n), (x.1, y) ∈ R₁ ↔ y = (f_bdry x).1 := by
    intro x y
    have hrx_notV : D.r x.1 ∉ V := fun h => Set.disjoint_left.mp hV_disj_rF h ⟨x.1, x.2, rfl⟩
    have hrx_notBallV : D.r x.1 ∉ Metric.ball a r_V := fun h => hrx_notV (Metric.ball_subset_closedBall h)
    have hrx_notU : D.r x.1 ∉ U := fun h => hrx_notV (hUV h)
    constructor
    · rintro ((h | h) | h)
      · exact (D.R_on_F x y).mp h.2
      · exact (hrx_notV h.1.1).elim
      · exact (hrx_notU h.1).elim
    · intro hy
      exact Or.inl (Or.inl ⟨hrx_notBallV, (D.R_on_F x y).mpr hy⟩)
  have hR₁_on_E : ∀ (y : E) (x : ClosedUnitBall n), (x, y.1) ∈ R₁ ↔ x = (f_bdry.symm y).1 := by
    intro y x
    have hy_notV : y.1 ∉ D.s ⁻¹' V := fun h => Set.disjoint_left.mp hV_disj_sE h ⟨y.1, y.2, rfl⟩
    constructor
    · rintro ((h | h) | h)
      · exact (D.R_on_E y x).mp h.2
      · exact (hy_notV h.2.1).elim
      · have hyj : y.1 = (j x).1 := h.2
        exact (hy_notV (hyj ▸ (j x).2)).elim
    · intro hx
      have hxy : (x, y.1) ∈ D.R := (D.R_on_E y x).mpr hx
      have hrx_notBallV : D.r x ∉ Metric.ball a r_V := by
        rw [← D.comm x y.1 hxy]
        exact fun h => hy_notV (show D.s y.1 ∈ V from Metric.ball_subset_closedBall h)
      exact Or.inl (Or.inl ⟨hrx_notBallV, hxy⟩)
  have hs₁_inj_E : ∀ y₁ y₂, s₁ y₁ = s₁ y₂ → y₁ ∈ E → y₁ = y₂ := by
    intro y₁ y₂ hEq hy₁E
    have hy₁_notV : y₁ ∉ D.s ⁻¹' V := fun h => Set.disjoint_left.mp hV_disj_sE h ⟨y₁, hy₁E, rfl⟩
    have hs₁y₁ : s₁ y₁ = D.s y₁ := hs₁_out_eq y₁ hy₁_notV
    have hy₂_notV : y₂ ∉ D.s ⁻¹' V := by
      intro hy₂V
      have hmemV : D.s y₁ ∈ V := hs₁y₁ ▸ hEq ▸ hs₁_mem_V y₂ hy₂V
      exact Set.disjoint_left.mp hV_disj_sE hmemV ⟨y₁, hy₁E, rfl⟩
    have hs₁y₂ : s₁ y₂ = D.s y₂ := hs₁_out_eq y₂ hy₂_notV
    exact D.s_inj_E y₁ y₂ (hs₁y₁.symm.trans (hEq.trans hs₁y₂)) hy₁E
  have hs₁_preimage_bdry : s₁ ⁻¹' BallBdry n = BallBdry n := by
    ext y
    simp only [Set.mem_preimage]
    constructor
    · intro hyB
      have hy_notV : y ∉ D.s ⁻¹' V := fun hyV => Set.disjoint_left.mp hV_disj_bdry (hs₁_mem_V y hyV) hyB
      rw [← D.s_preimage_bdry]
      exact show D.s y ∈ BallBdry n from (hs₁_out_eq y hy_notV) ▸ hyB
    · intro hyB
      have hy_notV : y ∉ D.s ⁻¹' V :=
        fun hyV => Set.disjoint_left.mp hV_disj_sE hyV ⟨y, D.bdry_sub_E hyB, rfl⟩
      rw [hs₁_out_eq y hy_notV]
      have : y ∈ D.s ⁻¹' BallBdry n := D.s_preimage_bdry.symm ▸ hyB
      exact this
  have hSing_s₁ : SingularValues s₁ = SingularValues D.s ∪ I_r := by
    ext z
    by_cases hzV : z ∈ V
    · have hz_notSs : z ∉ SingularValues D.s := fun h => Set.disjoint_left.mp hV_disj_Ss hzV h
      have hpre := hs₁_preimage_in ⟨z, hzV⟩
      have hj_inj : Function.Injective (fun x : ClosedUnitBall n => (j x).1) :=
        Subtype.val_injective.comp j.injective
      have hnontriv : (((fun x : ClosedUnitBall n => (j x).1) '' (D.r ⁻¹' {i ⟨z, hzV⟩})).Nontrivial) ↔
          (D.r ⁻¹' {i ⟨z, hzV⟩}).Nontrivial := by
        constructor
        · rintro ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, hne⟩
          exact ⟨x₁, hx₁, x₂, hx₂, fun h => hne (by rw [h])⟩
        · rintro ⟨x₁, hx₁, x₂, hx₂, hne⟩
          exact ⟨(j x₁).1, ⟨x₁, hx₁, rfl⟩, (j x₂).1, ⟨x₂, hx₂, rfl⟩, fun h => hne (hj_inj h)⟩
      constructor
      · intro hz_sing
        right
        have hiz : i ⟨z, hzV⟩ ∈ SingularValues D.r := by
          have hz' : (s₁ ⁻¹' {z}).Nontrivial := hz_sing
          rw [hpre, hnontriv] at hz'
          exact hz'
        exact ⟨i.symm (i ⟨z, hzV⟩), ⟨i ⟨z, hzV⟩, hiz, rfl⟩, by simp⟩
      · rintro (hzSs | ⟨_, ⟨w, hw, rfl⟩, hEq⟩)
        · exact (hz_notSs hzSs).elim
        · have h1 : i.symm w = ⟨z, hzV⟩ := Subtype.ext hEq
          have h2 : w = i ⟨z, hzV⟩ := by rw [← h1, i.apply_symm_apply]
          show (s₁ ⁻¹' {z}).Nontrivial
          rw [hpre, hnontriv, ← h2]
          exact hw
    · have hz_notIr : z ∉ I_r := fun h => hzV (Metric.ball_subset_closedBall (hIr_sub_ball h))
      simp only [SingularValues, Set.mem_ofPred_eq, Set.mem_union, hz_notIr, or_false]
      rw [hs₁_preimage_out z hzV]
  have hs₁_null : IsNullCollection {S : Set (ClosedUnitBall n) | ∃ z ∈ SingularValues s₁, S = s₁ ⁻¹' {z}} := by
    let C₂ := (fun S => (fun x => (j x).1) '' S) ''
      {S : Set (ClosedUnitBall n) | ∃ z ∈ SingularValues D.r, S = D.r ⁻¹' {z}}
    have hC₂_null : IsNullCollection C₂ :=
      D.r_null.image_of_uniformContinuous
        (CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp j.continuous))
        (fun _ _ => Metric.isBounded_of_compactSpace)
    refine (isNullCollection_union D.s_null hC₂_null).mono ?_
    rintro S ⟨z, hz, rfl⟩
    rw [hSing_s₁] at hz
    rcases hz with hzSs | hzIr
    · left
      have hz_notV : z ∉ V := fun h => Set.disjoint_left.mp hV_disj_Ss h hzSs
      exact ⟨z, hzSs, hs₁_preimage_out z hz_notV⟩
    · right
      have hzV : z ∈ V := Metric.ball_subset_closedBall (hIr_sub_ball hzIr)
      rcases hzIr with ⟨_, ⟨w, hw, rfl⟩, hEq⟩
      have h1 : i.symm w = ⟨z, hzV⟩ := Subtype.ext hEq
      have hiw : i ⟨z, hzV⟩ = w := by rw [← h1, i.apply_symm_apply]
      refine ⟨D.r ⁻¹' {w}, ⟨w, hw, rfl⟩, ?_⟩
      rw [← hiw, hs₁_preimage_in ⟨z, hzV⟩]
  have hs₁_nd : IsNowhereDense (SingularValues s₁) := by
    rw [hSing_s₁]
    exact D.s_nd.union
      (isNowhereDense_image_val_of_isClosed Metric.isClosed_closedBall
        (isNowhereDense_image_homeomorph i.symm D.r_nd))
  have hSs_U : Disjoint (SingularValues D.s) U := hV_disj_Ss.symm.mono_right hUV
  obtain ⟨hA₁_eq, hB₁_eq, hC₁_eq, hsep_A₁B₁, hsep_A₁C₁, hsep_B₁C₁⟩ :=
    mutuallySeparated_ABC_step Metric.isClosed_closedBall (hfrU_eq.symm ▸ hSr_sphU)
      hSs_U hIr_inter_U hsep_10_7 D.sep_AB D.sep_AC D.sep_BC
  -- Step 9: Glue homeomorphism on `C₁` via `admissible_elim_glue_C`.
  obtain ⟨e, he⟩ := D.R_on_C
  have hR₁_on_C₁ : ∃ e₁ : ↥(D.r ⁻¹' (SingularValues D.r ∩ SingularValues s₁)) ≃ₜ
      ↥(s₁ ⁻¹' (SingularValues D.r ∩ SingularValues s₁)),
      ∀ (x : ↥(D.r ⁻¹' (SingularValues D.r ∩ SingularValues s₁))) (y : ClosedUnitBall n),
        (x.1, y) ∈ R₁ ↔ y = (e₁ x).1 := by
    refine admissible_elim_glue_C a hrUV D.r D.s s₁ D.R R₁ i j D.A D.C
      (SingularValues D.r ∩ SingularValues s₁) ?_ ?_ ?_ hi_U hs₁_out_eq hs₁_in_eq hs₁_mem_V
      hs₁_apply_j ?_ ?_ e he
    · rw [hSing_s₁]; exact hC₁_eq
    · intro z hz hV; exact Set.disjoint_left.mp hV_disj_Ss hV hz.2
    · intro z ⟨hzA, hzU⟩
      refine Metric.mem_ball.mpr (lt_of_le_of_ne (Metric.mem_closedBall.mp hzU) fun heq => ?_)
      exact Set.disjoint_left.mp hSr_sphU hzA.1 (Metric.mem_sphere.mpr heq)
    · intro x y hx_ballU
      have hxU : D.r x ∈ U := Metric.ball_subset_closedBall hx_ballU
      have hx_ballV : D.r x ∈ Metric.ball a r_V := Metric.closedBall_subset_ball hrUV hxU
      constructor
      · rintro ((h | h) | h)
        · exact (h.1 hx_ballV).elim
        · exact (h.1.2 hx_ballU).elim
        · exact h.2
      · intro hy; exact Or.inr ⟨hxU, hy⟩
    · intro x y hx_notV
      have hx_notBallV : D.r x ∉ Metric.ball a r_V := fun h => hx_notV (Metric.ball_subset_closedBall h)
      have hx_notU : D.r x ∉ U := fun h => hx_notV (hUV h)
      constructor
      · rintro ((h | h) | h)
        · exact h.2
        · exact (hx_notV h.1.1).elim
        · exact (hx_notU h.1).elim
      · intro hxy; exact Or.inl (Or.inl ⟨hx_notBallV, hxy⟩)
  let D₁ : AdmissibleDiagram n F E f_bdry :=
    { R := R₁
      r := D.r
      s := s₁
      F_closed := D.F_closed
      E_closed := D.E_closed
      bdry_sub_F := D.bdry_sub_F
      bdry_sub_E := D.bdry_sub_E
      R_closed := hR₁_closed
      R_total := hR₁_total
      R_surj := hR₁_surj
      r_surj := D.r_surj
      s_surj := hs₁_surj
      comm := hR₁_comm
      r_null := D.r_null
      s_null := hs₁_null
      r_nd := D.r_nd
      s_nd := hs₁_nd
      R_on_F := hR₁_on_F
      R_on_E := hR₁_on_E
      r_inj_F := D.r_inj_F
      s_inj_E := hs₁_inj_E
      r_preimage_bdry := D.r_preimage_bdry
      s_preimage_bdry := hs₁_preimage_bdry
      sep_AB := by rw [hSing_s₁]; exact hsep_A₁B₁
      sep_AC := by rw [hSing_s₁]; exact hsep_A₁C₁
      sep_BC := by rw [hSing_s₁]; exact hsep_B₁C₁
      R_on_C := hR₁_on_C₁ }
  refine ⟨D₁, rfl, hR₁_sub_Ω, ?_⟩
  intro z hz
  have hzA₁ : z ∈ D.A \ U := by
    have : D₁.A = D.A \ U := by
      dsimp only [AdmissibleDiagram.A, D₁]
      rw [hSing_s₁]
      exact hA₁_eq
    rwa [this] at hz
  refine ⟨hzA₁.1, fun hza => hzA₁.2 ?_⟩
  rw [Set.mem_singleton_iff.mp hza]
  exact Metric.mem_closedBall_self hrU_pos.le

/-- BKKPR Lemma 10.6 (Main Reduction Lemma): given an admissible diagram `(R, R⁻¹; r, s)`,
an open neighborhood `Ω ⊇ R`, and `ε > 0`, there is an admissible diagram `(R', R'⁻¹; r', s')`
with `r' = r`, `R' ⊆ Ω`, and horizontal defect `< ε`. -/
theorem admissible_hd_shrink {n : ℕ}
    {F E : Set (ClosedUnitBall n)} {f_bdry : F ≃ₜ E}
    (D : AdmissibleDiagram n F E f_bdry)
    {Ω : Set (ClosedUnitBall n × ClosedUnitBall n)} (hΩ_open : IsOpen Ω) (hRΩ : D.R ⊆ Ω)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D' : AdmissibleDiagram n F E f_bdry,
      D'.r = D.r ∧ D'.R ⊆ Ω ∧ ∀ y : ClosedUnitBall n, Metric.diam (D'.R.rightFiber y) < ε := by
  have hind : ∀ m : ℕ, ∀ (D₀ : AdmissibleDiagram n F E f_bdry),
      D₀.R ⊆ Ω → (D₀.A_eps_finite hε).toFinset.card ≤ m →
      ∃ D' : AdmissibleDiagram n F E f_bdry,
        D'.r = D₀.r ∧ D'.R ⊆ Ω ∧ ∀ y : ClosedUnitBall n, Metric.diam (D'.R.rightFiber y) < ε := by
    intro m
    induction m with
    | zero =>
      intro D₀ hD₀Ω hcard
      refine ⟨D₀, rfl, hD₀Ω, D₀.hd_lt_of_A_eps_empty hε fun a haA => ?_⟩
      by_contra hge
      push Not at hge
      have hmem : a ∈ (D₀.A_eps_finite hε).toFinset :=
        (Set.Finite.mem_toFinset _).mpr ⟨haA, hge⟩
      have hpos : 0 < (D₀.A_eps_finite hε).toFinset.card := Finset.card_pos.mpr ⟨a, hmem⟩
      omega
    | succ m ih =>
      intro D₀ hD₀Ω hcard
      by_cases hempty : (D₀.A_eps_finite hε).toFinset = ∅
      · refine ⟨D₀, rfl, hD₀Ω, D₀.hd_lt_of_A_eps_empty hε fun a haA => ?_⟩
        by_contra hge
        push Not at hge
        have hmem : a ∈ (D₀.A_eps_finite hε).toFinset :=
          (Set.Finite.mem_toFinset _).mpr ⟨haA, hge⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty a hmem
      · obtain ⟨a, ha_fin⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        have ha_mem : a ∈ {a ∈ D₀.A | ε ≤ Metric.diam (D₀.r ⁻¹' {a})} :=
          (Set.Finite.mem_toFinset (D₀.A_eps_finite hε)).mp ha_fin
        obtain ⟨D₁, hD₁r, hD₁Ω, hD₁A⟩ := admissible_elim_point D₀ hΩ_open hD₀Ω ha_mem.1
        have hsub_fin : (D₁.A_eps_finite hε).toFinset ⊆ (D₀.A_eps_finite hε).toFinset.erase a := by
          intro z hz
          have hz1 : z ∈ {z ∈ D₁.A | ε ≤ Metric.diam (D₁.r ⁻¹' {z})} :=
            (Set.Finite.mem_toFinset (D₁.A_eps_finite hε)).mp hz
          have hzA : z ∈ D₀.A \ {a} := hD₁A hz1.1
          rw [Finset.mem_erase, Set.Finite.mem_toFinset]
          exact ⟨fun h => hzA.2 (Set.mem_singleton_iff.mpr h), hzA.1, hD₁r ▸ hz1.2⟩
        have hcard₁ : (D₁.A_eps_finite hε).toFinset.card ≤ m := by
          have hle := Finset.card_le_card hsub_fin
          rw [Finset.card_erase_of_mem ha_fin] at hle
          omega
        obtain ⟨D', hD'r, hD'Ω, hD'hd⟩ := ih D₁ hD₁Ω hcard₁
        exact ⟨D', hD'r.trans hD₁r, hD'Ω, hD'hd⟩
  exact hind (D.A_eps_finite hε).toFinset.card D hRΩ le_rfl

/-! ## Section 5: Proof of the Ball to Ball Theorem (BKKPR §10.4: Theorem 10.1 = Theorem 26.5) -/

/-- One combined horizontal + vertical shrinking step with Ancel's Lemma 2 (BKKPR §10.4). -/
private theorem admissible_double_step {n : ℕ}
    {F E : Set (ClosedUnitBall n)} {f_bdry : F ≃ₜ E}
    (D : AdmissibleDiagram n F E f_bdry)
    {Ω : Set (ClosedUnitBall n × ClosedUnitBall n)} (hΩ_open : IsOpen Ω) (hRΩ : D.R ⊆ Ω)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (D' : AdmissibleDiagram n F E f_bdry) (K : Rel (ClosedUnitBall n) (ClosedUnitBall n)),
      IsClosed K ∧ D'.R ⊆ interior K ∧ K ⊆ Ω ∧
      (∀ y : ClosedUnitBall n, Metric.diam (K.rightFiber y) < δ) ∧
      (∀ x : ClosedUnitBall n, Metric.diam (K.leftFiber x) < δ) := by
  obtain ⟨D₁, -, hD₁Ω, hD₁_hd⟩ := admissible_hd_shrink D hΩ_open hRΩ hδ
  obtain ⟨K₁, hK₁_closed, hR₁_int, hK₁_Ω, hK₁_hd⟩ :=
    Rel.exists_closed_nhd_hd_lt D₁.R_closed hΩ_open hD₁Ω hδ hD₁_hd
  have hΩ₁_open : IsOpen (interior K₁.inv) := isOpen_interior
  have hS₁_sub : D₁.transpose.R ⊆ interior K₁.inv := by
    rw [Rel.interior_inv]
    exact Rel.inv_mono hR₁_int
  obtain ⟨B₂, -, hB₂_sub, hB₂_hd⟩ := admissible_hd_shrink D₁.transpose hΩ₁_open hS₁_sub hδ
  obtain ⟨K₂, hK₂_closed, hB₂_int, hK₂_sub, hK₂_hd⟩ :=
    Rel.exists_closed_nhd_hd_lt B₂.R_closed hΩ₁_open hB₂_sub hδ hB₂_hd
  have hK₂_inv_sub_K₁ : K₂.inv ⊆ K₁ := by
    intro p hp
    have hp' : (p.2, p.1) ∈ K₁.inv := interior_subset (hK₂_sub hp)
    exact hp'
  have hD'_R_eq : B₂.transpose.R = B₂.R.inv := rfl
  let D' : AdmissibleDiagram n F E f_bdry :=
    { R := B₂.R.inv
      r := B₂.s
      s := B₂.r
      F_closed := B₂.E_closed
      E_closed := B₂.F_closed
      bdry_sub_F := B₂.bdry_sub_E
      bdry_sub_E := B₂.bdry_sub_F
      R_closed := Rel.isClosed_inv.mpr B₂.R_closed
      R_total := B₂.R_surj
      R_surj := B₂.R_total
      r_surj := B₂.s_surj
      s_surj := B₂.r_surj
      comm := fun x y h => (B₂.comm y x h).symm
      r_null := B₂.s_null
      s_null := B₂.r_null
      r_nd := B₂.s_nd
      s_nd := B₂.r_nd
      R_on_F := fun x y => by simpa using B₂.R_on_E x y
      R_on_E := fun y x => by simpa using B₂.R_on_F y x
      r_inj_F := B₂.s_inj_E
      s_inj_E := B₂.r_inj_F
      r_preimage_bdry := B₂.s_preimage_bdry
      s_preimage_bdry := B₂.r_preimage_bdry
      sep_AB := B₂.transpose.sep_AB
      sep_AC := B₂.transpose.sep_AC
      sep_BC := B₂.transpose.sep_BC
      R_on_C := B₂.transpose.R_on_C }
  refine ⟨D', K₂.inv, Rel.isClosed_inv.mpr hK₂_closed, ?_, Set.Subset.trans hK₂_inv_sub_K₁ hK₁_Ω,
    ?_, hK₂_hd⟩
  · rw [Rel.interior_inv]
    exact Rel.inv_mono hB₂_int
  · intro y
    have hsub : K₂.inv.rightFiber y ⊆ K₁.rightFiber y := fun x hx => hK₂_inv_sub_K₁ hx
    exact lt_of_le_of_lt (Metric.diam_mono hsub Metric.isBounded_of_compactSpace) (hK₁_hd y)

/-- State at stage `k` of the BKKPR §10.4 iterative homeomorphism construction. -/
private structure IterState (n : ℕ) (F E : Set (ClosedUnitBall n)) (f_bdry : F ≃ₜ E) (k : ℕ) where
  diag : AdmissibleDiagram n F E f_bdry
  K : Rel (ClosedUnitBall n) (ClosedUnitBall n)
  K_closed : IsClosed K
  R_sub_int : diag.R ⊆ interior K
  hd_lt : ∀ y : ClosedUnitBall n, Metric.diam (K.rightFiber y) < 1 / ((k : ℝ) + 1)
  vd_lt : ∀ x : ClosedUnitBall n, Metric.diam (K.leftFiber x) < 1 / ((k : ℝ) + 1)

/-- BKKPR §10.4: every admissible diagram inside an open set `Ω₀` can be approximated inside `Ω₀`
by a homeomorphism `Dⁿ ≃ₜ Dⁿ` agreeing with `f_bdry` on `F`. -/
theorem admissible_exists_homeomorph {n : ℕ}
    {F E : Set (ClosedUnitBall n)} {f_bdry : F ≃ₜ E}
    (D₀ : AdmissibleDiagram n F E f_bdry)
    {Ω₀ : Set (ClosedUnitBall n × ClosedUnitBall n)} (hΩ₀_open : IsOpen Ω₀) (hR₀Ω₀ : D₀.R ⊆ Ω₀) :
    ∃ h : ClosedUnitBall n ≃ₜ ClosedUnitBall n,
      Rel.graph h ⊆ Ω₀ ∧ ∀ x : F, h x.1 = (f_bdry x).1 := by
  let step0 : {s : IterState n F E f_bdry 0 // s.K ⊆ Ω₀} := by
    have hex := admissible_double_step D₀ hΩ₀_open hR₀Ω₀ (by norm_num : (0 : ℝ) < 1 / ((0 : ℕ) + 1))
    let D' := Classical.choose hex
    let h1 := Classical.choose_spec hex
    let K := Classical.choose h1
    have h2 := Classical.choose_spec h1
    exact ⟨⟨D', K, h2.1, h2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩, h2.2.2.1⟩
  let nextStep : ∀ (k : ℕ) (st : IterState n F E f_bdry k),
      {s : IterState n F E f_bdry (k + 1) // s.K ⊆ interior st.K} :=
    fun k st => by
      have hex := admissible_double_step st.diag isOpen_interior st.R_sub_int
        (by positivity : (0 : ℝ) < 1 / (((k + 1 : ℕ) : ℝ) + 1))
      let D' := Classical.choose hex
      let h1 := Classical.choose_spec hex
      let K := Classical.choose h1
      have h2 := Classical.choose_spec h1
      exact ⟨⟨D', K, h2.1, h2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩, h2.2.2.1⟩
  let seq : (k : ℕ) → IterState n F E f_bdry k :=
    Nat.rec step0.1 (fun k st => (nextStep k st).1)
  have hstep_sub : ∀ k, (seq (k + 1)).K ⊆ (seq k).K := fun k =>
    Set.Subset.trans (nextStep k (seq k)).2 interior_subset
  have hanti : Antitone (fun k => (seq k).K) := antitone_nat_of_succ_le hstep_sub
  have htot : ∀ k, (seq k).K.IsTotal := fun k x => by
    obtain ⟨y, hy⟩ := (seq k).diag.R_total x
    have hK : (x, y) ∈ (seq k).K := interior_subset ((seq k).R_sub_int hy)
    exact ⟨y, hK⟩
  have hsurj : ∀ k, (seq k).K.IsSurj := fun k y => by
    obtain ⟨x, hx⟩ := (seq k).diag.R_surj y
    have hK : (x, y) ∈ (seq k).K := interior_subset ((seq k).R_sub_int hx)
    exact ⟨x, hK⟩
  have hdefect : ∀ δ > 0, ∃ k,
      (∀ y : ClosedUnitBall n, Metric.diam ((seq k).K.rightFiber y) < δ) ∧
      (∀ x : ClosedUnitBall n, Metric.diam ((seq k).K.leftFiber x) < δ) := by
    intro δ hδ
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    exact ⟨k, fun y => lt_trans ((seq k).hd_lt y) hk, fun x => lt_trans ((seq k).vd_lt x) hk⟩
  obtain ⟨h, hgraph⟩ := Rel.exists_homeomorph_of_iInter (fun k => (seq k).K)
    hanti (fun k => (seq k).K_closed) htot hsurj hdefect
  refine ⟨h, ?_, ?_⟩
  · rw [hgraph]
    exact Set.Subset.trans (Set.iInter_subset (fun k => (seq k).K) 0) step0.2
  · intro x
    have hmem : (x.1, (f_bdry x).1) ∈ ⋂ k, (seq k).K := by
      rw [Set.mem_iInter]
      intro k
      have hR : (x.1, (f_bdry x).1) ∈ (seq k).diag.R := ((seq k).diag.R_on_F x (f_bdry x).1).mpr rfl
      exact interior_subset ((seq k).R_sub_int hR)
    rw [← hgraph] at hmem
    exact hmem.symm

/-- Construct the initial admissible diagram `(graph f, (graph f)⁻¹; f, id)` for the
Ball to Ball Theorem (BKKPR §10.3). -/
theorem exists_initialAdmissibleDiagram {n : ℕ}
    (f : C(ClosedUnitBall n, ClosedUnitBall n))
    (hf_surj : Function.Surjective f)
    (hf_bdry : ∀ x : ClosedUnitBall n, (f x : Euc n) ∈ UnitSphere n ↔ (x : Euc n) ∈ UnitSphere n)
    (E : Set (ClosedUnitBall n)) (hE_closed : IsClosed E)
    (hE_bdry : BallBdry n ⊆ E)
    (hnull : IsNullCollection {S : Set (ClosedUnitBall n) | ∃ y ∈ SingularValues f, S = f ⁻¹' {y}})
    (hND : IsNowhereDense (SingularValues f))
    (hE_inj : ∀ x₁ x₂, f x₁ = f x₂ → f x₁ ∈ E → x₁ = x₂) :
    ∃ (f_bdry : ↥(f ⁻¹' E) ≃ₜ ↥E) (D : AdmissibleDiagram n (f ⁻¹' E) E f_bdry),
      D.R = Rel.graph f ∧ ∀ x : ↥(f ⁻¹' E), (f_bdry x).1 = f x.1 := by
  let F : Set (ClosedUnitBall n) := f ⁻¹' E
  have hF_closed : IsClosed F := hE_closed.preimage f.continuous
  have hbdry_F : BallBdry n ⊆ F := fun x hx => hE_bdry ((hf_bdry x).mpr hx)
  have hf_pre_bdry : f ⁻¹' BallBdry n = BallBdry n := by
    ext x; exact hf_bdry x
  let fFun : F → E := fun x => ⟨f x.1, x.2⟩
  have hfFun_cont : Continuous fFun :=
    Continuous.subtype_mk (f.continuous.comp continuous_subtype_val) _
  have hfFun_inj : Function.Injective fFun := fun x₁ x₂ hEq =>
    Subtype.ext (hE_inj x₁.1 x₂.1 (congrArg Subtype.val hEq) x₁.2)
  have hfFun_surj : Function.Surjective fFun := fun y => by
    obtain ⟨x, hx⟩ := hf_surj y.1
    exact ⟨⟨x, show f x ∈ E from hx ▸ y.2⟩, Subtype.ext hx⟩
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF_closed.isCompact
  let f_bdry : F ≃ₜ E :=
    hfFun_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fFun ⟨hfFun_inj, hfFun_surj⟩)
  have hSing_id : SingularValues (ContinuousMap.id (ClosedUnitBall n)) = ∅ := by
    ext y
    simp only [SingularValues, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨x₁, hx₁, x₂, hx₂, hne⟩
    exact hne (hx₁.trans hx₂.symm)
  refine ⟨f_bdry,
    { R := Rel.graph f
      r := f
      s := ContinuousMap.id (ClosedUnitBall n)
      F_closed := hF_closed
      E_closed := hE_closed
      bdry_sub_F := hbdry_F
      bdry_sub_E := hE_bdry
      R_closed := (Rel.isClosed_graph_iff f).mpr f.continuous
      R_total := fun x => ⟨f x, rfl⟩
      R_surj := fun y => by obtain ⟨x, hx⟩ := hf_surj y; exact ⟨x, hx.symm⟩
      r_surj := hf_surj
      s_surj := Function.surjective_id
      comm := fun _ _ h => h
      r_null := hnull
      s_null := by
        intro ε _
        have hempty : {S ∈ {S : Set (ClosedUnitBall n) |
            ∃ z ∈ SingularValues (ContinuousMap.id (ClosedUnitBall n)),
              S = (ContinuousMap.id (ClosedUnitBall n)) ⁻¹' {z}} | ε < Metric.diam S} = ∅ := by
          ext S
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          rintro ⟨z, hz, -⟩
          rw [hSing_id] at hz
          exact hz.elim
        rw [hempty]
        exact Set.finite_empty
      r_nd := hND
      s_nd := by rw [hSing_id]; simp [IsNowhereDense]
      R_on_F := fun x y => Iff.rfl
      R_on_E := fun y x => by
        constructor
        · intro h
          have h1 : f (f_bdry.symm y).1 = y.1 := congrArg Subtype.val (f_bdry.apply_symm_apply y)
          exact hE_inj x (f_bdry.symm y).1 (h.symm.trans h1.symm) (h.symm ▸ y.2)
        · intro h
          rw [h]
          exact (congrArg Subtype.val (f_bdry.apply_symm_apply y)).symm
      r_inj_F := fun x₁ x₂ hEq hx₁ => hE_inj x₁ x₂ hEq hx₁
      s_inj_E := fun _ _ hEq _ => hEq
      r_preimage_bdry := hf_pre_bdry
      s_preimage_bdry := rfl
      sep_AB := by rw [hSing_id]; simp [MutuallySeparated]
      sep_AC := by rw [hSing_id]; simp [MutuallySeparated]
      sep_BC := by rw [hSing_id]; simp [MutuallySeparated]
      R_on_C := by
        rw [hSing_id, Set.inter_empty, Set.preimage_empty, Set.preimage_empty]
        exact ⟨Homeomorph.refl _, fun x _ => x.2.elim⟩ }, rfl, fun _ => rfl⟩

/-- **The Ball to Ball Theorem (BKKPR Chapter 10, Theorem 10.1 = Theorem 26.5)** for arbitrary
dimension `n ≥ 1`: if `f : Dⁿ → Dⁿ` is a continuous surjection preserving `∂Dⁿ`, `E ⊆ Dⁿ` is a
closed set containing `∂Dⁿ` on which `f` is injective over `E`, the collection of inverse sets of
`f` is null, and `SingularValues f` is nowhere dense, then `f` is approximable by homeomorphisms
relative to `f ⁻¹' E`. -/
theorem ball_to_ball_theorem {n : ℕ} (_hn : 1 ≤ n)
    (f : C(ClosedUnitBall n, ClosedUnitBall n))
    (hf_surj : Function.Surjective f)
    (hf_bdry : ∀ x : ClosedUnitBall n, (f x : Euc n) ∈ UnitSphere n ↔ (x : Euc n) ∈ UnitSphere n)
    (E : Set (ClosedUnitBall n)) (hE_closed : IsClosed E)
    (hE_bdry : {x : ClosedUnitBall n | (x : Euc n) ∈ UnitSphere n} ⊆ E)
    (hnull : IsNullCollection {S : Set (ClosedUnitBall n) | ∃ y ∈ SingularValues f, S = f ⁻¹' {y}})
    (hND : IsNowhereDense (SingularValues f))
    (hE_inj : ∀ x₁ x₂, f x₁ = f x₂ → f x₁ ∈ E → x₁ = x₂) :
    ApproximableByHomeomorphsRel f (f ⁻¹' E) := by
  intro ε hε
  obtain ⟨f_bdry, D₀, hR₀, hf_bdry_eq⟩ :=
    exists_initialAdmissibleDiagram f hf_surj hf_bdry E hE_closed hE_bdry hnull hND hE_inj
  let Ω₀ : Set (ClosedUnitBall n × ClosedUnitBall n) := {p | dist p.2 (f p.1) < ε}
  have hΩ₀_open : IsOpen Ω₀ :=
    isOpen_Iio.preimage (continuous_snd.dist (f.continuous.comp continuous_fst))
  have hR₀Ω₀ : D₀.R ⊆ Ω₀ := by
    rw [hR₀]
    rintro ⟨x, y⟩ hxy
    change dist y (f x) < ε
    have hy : y = f x := hxy
    simpa [hy] using hε
  obtain ⟨h, hhΩ₀, hhF⟩ := admissible_exists_homeomorph D₀ hΩ₀_open hR₀Ω₀
  refine ⟨h, ?_, ?_⟩
  · intro x hx
    exact (hhF ⟨x, hx⟩).trans (hf_bdry_eq ⟨x, hx⟩)
  · intro x
    have hmem : (x, h x) ∈ Ω₀ := hhΩ₀ rfl
    exact hmem

/-- **The 4-Dimensional Ball to Ball Theorem (BKKPR Theorem 10.1 = Theorem 26.5, verbatim)**:
a continuous surjective map `f : D⁴ → D⁴` restricting to homeomorphisms `∂D⁴ ≃ₜ ∂D⁴` and
`f⁻¹(E) ≃ₜ E` (for closed `E ⊇ ∂D⁴`) with null inverse sets and nowhere dense singular image is
approximable by homeomorphisms agreeing with `f` on `f⁻¹(E)`. -/
theorem ball_to_ball_theorem_4d
    (f : C(ClosedUnitBall 4, ClosedUnitBall 4))
    (hf_surj : Function.Surjective f)
    (e_bdry : BallBdry 4 ≃ₜ BallBdry 4)
    (he_bdry : ∀ x : BallBdry 4, f x.1 = (e_bdry x).1)
    (E : Set (ClosedUnitBall 4)) (hE_closed : IsClosed E)
    (hE_bdry : BallBdry 4 ⊆ E)
    (eE : ↥(f ⁻¹' E) ≃ₜ ↥E)
    (heE : ∀ x : ↥(f ⁻¹' E), f x.1 = (eE x).1)
    (hnull : IsNullCollection {S : Set (ClosedUnitBall 4) | ∃ y ∈ SingularValues f, S = f ⁻¹' {y}})
    (hND : IsNowhereDense (SingularValues f)) :
    ApproximableByHomeomorphsRel f (f ⁻¹' E) := by
  have hE_inj : ∀ x₁ x₂, f x₁ = f x₂ → f x₁ ∈ E → x₁ = x₂ := by
    intro x₁ x₂ hEq hE₁
    have hE₂ : f x₂ ∈ E := hEq ▸ hE₁
    have h1 : (eE ⟨x₁, hE₁⟩).1 = (eE ⟨x₂, hE₂⟩).1 := (heE ⟨x₁, hE₁⟩).symm.trans (hEq.trans (heE ⟨x₂, hE₂⟩))
    exact congrArg Subtype.val (eE.injective (Subtype.ext h1))
  have hf_bdry : ∀ x : ClosedUnitBall 4,
      (f x : Euc 4) ∈ UnitSphere 4 ↔ (x : Euc 4) ∈ UnitSphere 4 := by
    intro x
    constructor
    · intro hfx
      let x₀ : BallBdry 4 := e_bdry.symm ⟨f x, hfx⟩
      have hfx₀ : f x₀.1 = f x := by
        rw [he_bdry x₀, e_bdry.apply_symm_apply]
      have hx_eq : x₀.1 = x := hE_inj x₀.1 x hfx₀ (hE_bdry (hfx₀.symm ▸ hfx))
      exact hx_eq ▸ x₀.2
    · intro hx
      have hfx : f x = (e_bdry ⟨x, hx⟩).1 := he_bdry ⟨x, hx⟩
      exact hfx ▸ (e_bdry ⟨x, hx⟩).2
  exact ball_to_ball_theorem (by decide : 1 ≤ 4) f hf_surj hf_bdry E hE_closed hE_bdry
    hnull hND hE_inj

end Poincare4DModern.Decomposition
