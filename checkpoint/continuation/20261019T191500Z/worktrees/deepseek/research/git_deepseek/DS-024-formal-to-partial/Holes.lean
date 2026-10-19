/-
Copyright (c) 2026 DeepSeek Lean proof engineer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DS003CorridorsReview
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# DS-024 — suitable holes around a locally finite family of centres

Let `M` be a compact metric space, `p : M` a point, and `f : ι → {p}ᶜ` a locally finite
family of centres on the punctured source.  Given a positive function `ε : ι → ℝ` we
produce

* pairwise disjoint, locally finite open thickenings `U i ∋ f i`, each of whose closures
  is contained in the prescribed thickening `ball (f i) (ε i)` (this is the DS-003
  corridor theorem, applied with `S i = {f i}` and `W i = ball (f i) (ε i)`), and
* pairwise disjoint, locally finite compact *holes* `D i ⊆ U i` — closed balls of positive
  radius around the centres `f i`, also contained in the prescribed thickening
  `ball (f i) (ε i)`.

The hole radius is chosen small enough that the closed ball does not reach the puncture
`p`.  This is essential: `{p}ᶜ` is an *open* subset of the compact space `M`, so its
closed balls of large radius need not be compact; avoiding `p` makes `D i` a closed
subset of the compact space `M`, hence compact.

## The pairwise-distinctness hypothesis

`hLF` alone does **not** imply that the centres `f i` are pairwise distinct (a family
that repeats a point only finitely many times is still locally finite), and the
conclusion is false without injectivity: two indices with the same centre can never be
separated by disjoint `U i`.  We therefore assume `Function.Injective f`.  This is the
"family of centres" hypothesis in the DS-024 contract, made explicit; it is also exactly
the hypothesis needed by `DisjointCorridors.exists_locallyFinite_disjoint_open_thickenings`
(pairwise disjoint closed sets).

The contract's placeholder conjunct `f i ∉ D i ∨ f i ∈ D i` is a tautology and is
dropped.  The meaningful "holes avoid the prescribed centres" property is stated and
proved: `f i ∉ D j` for `i ≠ j` (while the centre of each hole lies in it, `f i ∈ D i`).

The necessity of pairwise distinctness is not merely informal: `repeated_centre_not_separable`
shows that two indices with the same centre admit no pairwise disjoint neighbourhoods, and
`exists_suitable_holes_without_injective_false` instantiates this on the punctured source,
refuting the contract's statement as literally written.

## Provenance

The open thickenings come from the merged DS-003 module `DS003CorridorsReview`
(`DisjointCorridors.exists_locallyFinite_disjoint_open_thickenings`, receipt
`DS-001-DS003-REVIEW/20261018T121304Z`).  The only additional import is
`Mathlib.Topology.EMetricSpace.Paracompact`, which registers that every (pseudo) metric
space is paracompact (needed for the subtype metric space `{p}ᶜ`).  The hypothesis
`[Countable ι]` is carried over from the contract for interface compatibility; it is not
used — the construction works for an arbitrary index type.
-/

open Set Function
open scoped Topology

noncomputable section

/-- Two indices with the same centre can never be separated by pairwise disjoint sets.
Since a constant family over `Bool` is locally finite, this shows that the local
finiteness hypothesis of DS-024 does **not** supply the pairwise distinctness of the
centres, and that the conclusion needs it. -/
theorem repeated_centre_not_separable {X : Type*} [TopologicalSpace X] (q : X) :
    LocallyFinite (fun _ : Bool => ({q} : Set X)) ∧
      ¬ ∃ U : Bool → Set X, (∀ i, q ∈ U i) ∧ (∀ i j, i ≠ j → Disjoint (U i) (U j)) := by
  refine ⟨locallyFinite_of_finite _, ?_⟩
  rintro ⟨U, hmem, hdisj⟩
  exact (Set.disjoint_left.mp (hdisj true false (by decide))) (hmem true) (hmem false)

namespace DS024

/-- **Suitable holes.**  Around a locally finite family `f` of pairwise distinct centres
on the punctured source of a compact metric space `M`, inside the prescribed thickenings
`ball (f i) (ε i)`, there are pairwise disjoint locally finite open thickenings `U i` and
pairwise disjoint locally finite compact holes `D i` (closed balls around the centres),
with `D i ⊆ U i`, `D i ⊆ ball (f i) (ε i)`, and with each hole avoiding every other
prescribed centre: `f i ∉ D j` for `i ≠ j`. -/
theorem exists_suitable_holes {M : Type*} [MetricSpace M] [CompactSpace M] (p : M)
    {ι : Type*} [Countable ι] (f : ι → ({p}ᶜ : Set M))
    (hinj : Function.Injective f)
    (hLF : LocallyFinite (fun i => ({f i} : Set ({p}ᶜ : Set M))))
    (ε : ι → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ (U : ι → Set ({p}ᶜ : Set M)) (D : ι → Set ({p}ᶜ : Set M)),
      (∀ i, IsOpen (U i)) ∧ (∀ i, f i ∈ U i) ∧
      (∀ i, closure (U i) ⊆ Metric.ball (f i) (ε i)) ∧
      (∀ i j, i ≠ j → Disjoint (closure (U i)) (closure (U j))) ∧
      LocallyFinite U ∧
      (∀ i, IsCompact (D i)) ∧ (∀ i, IsClosed (D i)) ∧
      (∀ i, D i ⊆ U i) ∧ (∀ i, D i ⊆ Metric.ball (f i) (ε i)) ∧
      (∀ i, f i ∈ D i) ∧ (∀ i j, i ≠ j → f i ∉ D j) ∧
      (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧ LocallyFinite D := by
  classical
  -- The singleton family is pairwise disjoint, because the centres are distinct.
  have hdisj : ∀ i j : ι, i ≠ j → Disjoint ({f i} : Set ({p}ᶜ : Set M)) ({f j}) := by
    intro i j hij
    rw [Set.disjoint_singleton_left]
    intro h
    exact hij (hinj h)
  -- Step 1 (DS-003): pairwise disjoint locally finite open thickenings around the
  -- centres, with closures inside the prescribed `ε`-balls.
  obtain ⟨U, hUo, hSU, hUclW, hUclDisj, hUlf⟩ :=
    DisjointCorridors.exists_locallyFinite_disjoint_open_thickenings
      (fun i => ({f i} : Set ({p}ᶜ : Set M)))
      (fun i => Metric.ball (f i) (ε i))
      (fun i => isClosed_singleton) hLF hdisj
      (fun i => Metric.isOpen_ball)
      (fun i => by
        rw [Set.singleton_subset_iff]
        exact Metric.mem_ball_self (hε i))
  have hUdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j) := fun i j hij =>
    (hUclDisj i j hij).mono subset_closure subset_closure
  -- Step 2: a positive radius around each centre whose ball lies in `U i`, and which is
  -- small enough to stay inside the prescribed `ε`-ball and to avoid the puncture.
  have hex : ∀ i, ∃ δ : ℝ, 0 < δ ∧ Metric.ball (f i) δ ⊆ U i := fun i =>
    Metric.isOpen_iff.mp (hUo i) (f i) (hSU i (mem_singleton (f i)))
  choose δ hδpos hδball using hex
  have hne_p : ∀ i, ((f i : ({p}ᶜ : Set M)) : M) ≠ p := by
    intro i
    simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using (f i).2
  have hdistpos : ∀ i, 0 < dist ((f i : ({p}ᶜ : Set M)) : M) p := fun i =>
    dist_pos.mpr (hne_p i)
  let r : ι → ℝ := fun i =>
    min (min (δ i / 2) (ε i / 2)) (dist ((f i : ({p}ᶜ : Set M)) : M) p / 2)
  have hrpos : ∀ i, 0 < r i := by
    intro i
    have h1 : 0 < δ i / 2 := by linarith [hδpos i]
    have h2 : 0 < ε i / 2 := by linarith [hε i]
    have h3 : 0 < dist ((f i : ({p}ᶜ : Set M)) : M) p / 2 := by linarith [hdistpos i]
    exact lt_min (lt_min h1 h2) h3
  have hrδ : ∀ i, r i < δ i := by
    intro i
    have h2 : r i ≤ min (δ i / 2) (ε i / 2) := min_le_left _ _
    have h3 : min (δ i / 2) (ε i / 2) ≤ δ i / 2 := min_le_left _ _
    linarith [hδpos i]
  have hrε : ∀ i, r i < ε i := by
    intro i
    have h2 : r i ≤ min (δ i / 2) (ε i / 2) := min_le_left _ _
    have h3 : min (δ i / 2) (ε i / 2) ≤ ε i / 2 := min_le_right _ _
    linarith [hε i]
  have hrp : ∀ i, r i < dist ((f i : ({p}ᶜ : Set M)) : M) p := by
    intro i
    have h2 : r i ≤ dist ((f i : ({p}ᶜ : Set M)) : M) p / 2 := min_le_right _ _
    linarith [hdistpos i]
  -- Step 3: the holes are the closed balls of radius `r i`.
  have hDU : ∀ i, Metric.closedBall (f i) (r i) ⊆ U i := fun i =>
    (Metric.closedBall_subset_ball (hrδ i)).trans (hδball i)
  have hDε : ∀ i, Metric.closedBall (f i) (r i) ⊆ Metric.ball (f i) (ε i) := fun i =>
    Metric.closedBall_subset_ball (hrε i)
  -- Compactness: because `r i` does not reach the puncture, the closed ball is the
  -- preimage of a closed ball of the compact ambient space `M`.
  have hDc : ∀ i, IsCompact (Metric.closedBall (f i) (r i)) := by
    intro i
    have hb : IsCompact (Metric.closedBall ((f i : ({p}ᶜ : Set M)) : M) (r i)) :=
      Metric.isClosed_closedBall.isCompact
    have himg : (Subtype.val '' Metric.closedBall (f i) (r i) : Set M)
        = Metric.closedBall ((f i : ({p}ᶜ : Set M)) : M) (r i) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa [Subtype.dist_eq] using hx
      · intro hy
        have hyne : y ∈ ({p}ᶜ : Set M) := by
          simp only [mem_compl_iff, mem_singleton_iff]
          intro h
          rw [h, Metric.mem_closedBall, dist_comm] at hy
          linarith [hrp i]
        refine ⟨⟨y, hyne⟩, ?_, rfl⟩
        simpa [Subtype.dist_eq] using hy
    rw [Subtype.isCompact_iff, himg]
    exact hb
  refine ⟨U, fun i => Metric.closedBall (f i) (r i), hUo, fun i => hSU i (mem_singleton (f i)),
    hUclW, hUclDisj, hUlf, hDc, ?_, hDU, hDε, ?_, ?_, ?_, ?_⟩
  · exact fun i => Metric.isClosed_closedBall
  · exact fun i => Metric.mem_closedBall_self (le_of_lt (hrpos i))
  · -- Each hole avoids all the other prescribed centres.
    intro i j hij
    have hfi : f i ∈ U i := hSU i (mem_singleton (f i))
    exact fun h => (Set.disjoint_left.mp (hUdisj i j hij)) hfi (hDU j h)
  · exact fun i j hij => (hUdisj i j hij).mono (hDU i) (hDU j)
  · exact hUlf.subset hDU

/-- The core DS-024 conclusion, in the exact shape of the contract: pairwise disjoint
locally finite open thickenings `U i ∋ f i`, and pairwise disjoint locally finite compact
holes `D i ⊆ U i` avoiding all the other prescribed centres.  The tautological placeholder
`f i ∉ D i ∨ f i ∈ D i` of the contract is replaced by the meaningful property
`f i ∉ D j` for `i ≠ j`, and the necessary pairwise-distinctness hypothesis is explicit. -/
theorem exists_suitable_holes_core {M : Type*} [MetricSpace M] [CompactSpace M] (p : M)
    {ι : Type*} [Countable ι] (f : ι → ({p}ᶜ : Set M))
    (hinj : Function.Injective f)
    (hLF : LocallyFinite (fun i => ({f i} : Set ({p}ᶜ : Set M))))
    (ε : ι → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ (U : ι → Set ({p}ᶜ : Set M)) (D : ι → Set ({p}ᶜ : Set M)),
      (∀ i, IsOpen (U i)) ∧ (∀ i, f i ∈ U i) ∧
      (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧ LocallyFinite U ∧
      (∀ i, IsCompact (D i)) ∧ (∀ i, D i ⊆ U i) ∧
      (∀ i j, i ≠ j → f i ∉ D j) ∧
      (∀ i j, i ≠ j → Disjoint (D i) (D j)) ∧ LocallyFinite D := by
  obtain ⟨U, D, hUo, hmem, -, hUclDisj, hUlf, hDc, -, hDU, -, -, hcentres, hDdisj, hDlf⟩ :=
    exists_suitable_holes p f hinj hLF ε hε
  exact ⟨U, D, hUo, hmem,
    fun i j hij => (hUclDisj i j hij).mono subset_closure subset_closure,
    hUlf, hDc, hDU, hcentres, hDdisj, hDlf⟩

/-- The DS-024 target statement with the pairwise-distinctness hypothesis removed is
false as soon as the punctured source is nonempty: the constant `Bool`-family of centres
is locally finite (any family over a finite index type is), yet its repeated centre has no
pairwise disjoint neighbourhoods. -/
theorem exists_suitable_holes_without_injective_false
    {M : Type*} [MetricSpace M] [CompactSpace M] (p : M) (q : ({p}ᶜ : Set M)) :
    LocallyFinite (fun _ : Bool => ({q} : Set ({p}ᶜ : Set M))) ∧
      ¬ ∃ U : Bool → Set ({p}ᶜ : Set M),
          (∀ i, q ∈ U i) ∧ (∀ i j, i ≠ j → Disjoint (U i) (U j)) :=
  repeated_centre_not_separable q

end DS024
