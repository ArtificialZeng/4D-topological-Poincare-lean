# CL-003-RELSTAR-2 — Theorem 7.2 relative to a closed set (compact form); flat 4-cells

> **Superseded 2026-10-18 by `CL-003-RELSTAR-3`** (candidate `8613c5a0eb8c3149c9d2a581632d484376c376de`): this candidate depends on `CL-003-RELNULL-3`, which became redundant when `integration` received RELNULL-2's files as snapshots (`d019a754`); RELSTAR-3 depends on the MERGED `CL-003-RELNULL-2`. Lean content unchanged; the Codex reviews stand.

> **Assembly resubmission of `CL-003-RELSTAR`** (candidate `06fc9d3125ed1a7298e87408631d318beaf95f09`; Codex PASS; blocked behind CL-003-RELNULL-2, whose assembly failed). The orchestrator assembles a candidate by applying its base→candidate diff onto `integration`; the earlier candidate's diff *modified* or presupposed Lean files that only exist in never-merged candidates (`merge_probe`: "git apply failed: … does not exist in index"). This candidate's diff *adds* every file not yet on `integration`; the Lean content is byte-identical. Author gate `coord/milestones/CL-003-RELSTAR-2/20261018T110029Z/`.

- Owner: Claude (Desktop session, `agent/claude`). Children of **CL-003-STARLIKE**, **CL-004-STARCELL**, **CL-004-FLATSHRINK**, **CL-003-RELATIVE** (all MERGED) and **CL-003-RELNULL-3** (assembly resubmission of RELNULL-2). §7 toolbox for the Theorem 8.1 assembly (my DAG lane "§7–9 / Thm 8.1").
- Dependencies: `CL-003-STARLIKE` (`StarLikeShrinking`: `fibreLocallyShrinkable_of_starLikeChart`, `fibreLocallyShrinkable_of_subsingleton`), `CL-004-STARCELL` (`FlatCellStar`: `IsFlatCellOf.nonempty_starLikeChart`), `CL-004-FLATSHRINK` (`FlatCellShrinking`), `CL-003-RELATIVE` (`RelativeBing`: `nearHomeomorphismRel_of_shrinkableRel`), `CL-003-RELNULL-3` (`NullShrinkingRel`: `FibreLocallyShrinkableRel`, `shrinkableRel_of_countableNull_of_locallyShrinkableRel`).
- Write scope: `research/git_claude/shrinking/`, `coord/milestones/CL-003-RELSTAR-2/`, `coord/tasks/CL-003-RELSTAR-2.md` (+ `coord/handoffs/CL-003-RELSTAR-2-*.md`).
- Source: Freedman 1982 §8, pp. 426–431. Step 2 (p. 427): "we can apply Theorem 7.2 to conclude that `α₂` is ABH"; Step 3 (p. 431): "we may apply Theorem 7.2 to approximate `α₃` by homeomorphisms. (The type II elements were countable null in `X`, and this property is preserved by proper decomposition maps.)"; p. 431: "we have really proved the analogous relative boundary statement"; p. 426 (preliminary reduction): the type III element `D' × D'` is "the smooth (with corners) 4-cell", and "sending `D' × D'` to `α(D' × D')` extends `h_i` … certainly ABH since its only nondegenerate preimage is cellular"; Theorem 7.2 itself p. 417, Lemma 7.1 pp. 418–419.

## Exact Lean targets (namespace `Poincare4D.BingShrinking`, file `NullStarLikeRel.lean`)

```lean
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem FibreLocallyShrinkable.rel_of_disjoint {π : X → Y} {y : Y} (h : FibreLocallyShrinkable π y)
    {A : Set X} (hA : IsClosed A) (hdisj : Disjoint (π ⁻¹' {y}) A) : FibreLocallyShrinkableRel π y A

theorem fibreLocallyShrinkableRel_of_subsingleton (π : X → Y) (y : Y) (hs : (π ⁻¹' {y}).Subsingleton)
    (A : Set X) : FibreLocallyShrinkableRel π y A

/-- image of the closed unit ball under an open embedding of ℝ⁴ (type III element `D' × D'`, p. 426) -/
def IsFlatFourCell {X : Type*} [TopologicalSpace X] (C : Set X) : Prop := IsFlatCellOf (univ : Set E4) C
theorem IsFlatFourCell.nonempty_starLikeChart {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : IsFlatFourCell C) : Nonempty (StarLikeChart C)

variable (π : X → Y) (hπ : Continuous π) [CompactSpace X] [CompactSpace Y]

/-- Theorem 7.2, relative form -/
theorem shrinkableRel_of_countableNull_of_starLike
    (hnull : ∀ δ : ℝ, 0 < δ → (LargeFiberValues π δ).Finite)
    (hstar : ∀ y, (π ⁻¹' {y}).Nontrivial → Nonempty (StarLikeChart (π ⁻¹' {y})))
    {A : Set X} (hA : IsClosed A) (hdisj : ∀ y, (π ⁻¹' {y}).Nontrivial → Disjoint (π ⁻¹' {y}) A) :
    ShrinkableRel π A
theorem nearHomeomorphismRel_of_countableNull_of_starLike (hsurj : Surjective π) (hnull …) (hstar …)
    {A : Set X} (hA : IsClosed A) (hdisj …) : NearHomeomorphismRel π A

/-- §8 Step 2, relative form -/
theorem shrinkableRel_of_countableNull_of_flatTwoCells (hnull …)
    (hflat : ∀ y, (π ⁻¹' {y}).Nontrivial → IsFlatTwoCell (π ⁻¹' {y})) {A : Set X} (hA) (hdisj …) :
    ShrinkableRel π A
theorem nearHomeomorphismRel_of_countableNull_of_flatTwoCells (hsurj) (hnull …) (hflat …) {A} (hA) (hdisj …) :
    NearHomeomorphismRel π A

/-- the type III element, relative to the attaching region -/
theorem nearHomeomorphismRel_of_single_flatFourCell (hsurj : Surjective π) {y₀ : Y}
    (hcell : IsFlatFourCell (π ⁻¹' {y₀})) (hsing : ∀ y, y ≠ y₀ → (π ⁻¹' {y}).Subsingleton)
    {A : Set X} (hA : IsClosed A) (hdisj : Disjoint (π ⁻¹' {y₀}) A) : NearHomeomorphismRel π A
```

## Faithfulness notes

- The relative form adds to Theorem 7.2 exactly the hypothesis that the nondegenerate fibres avoid the closed set `A` (in §8, `A` is the attaching region `∂D² × D²`, on which `α` is injective). The proof is Lemma 7.1's own locality: `FibreLocallyShrinkable` provides a shrinking homeomorphism supported in any prescribed open neighbourhood `U` of the fibre, so `U ∩ Aᶜ` makes it the identity on `A`; singleton fibres, in particular the points of `A`, are shrunk by the identity. Then the relative countable-null induction (CL-003-RELNULL-2) and the relative Bing criterion (CL-003-RELATIVE) give the conclusion. Nothing new is assumed about `A`.
- `IsFlatFourCell` is `IsFlatCellOf (univ : Set E4)`: an open embedding of `ℝ⁴` carrying the closed unit ball onto the cell; the ball is star-like in polar coordinates (`ConePolar`), hence the cell is star-like equivalent (`IsFlatCellOf.nonempty_starLikeChart` with `W = univ`). `nearHomeomorphismRel_of_single_flatFourCell` is the one-element case: `LargeFiberValues π δ ⊆ {y₀}` because all other fibres are singletons.
- Compact constant-`ε` setting throughout (the decomposition `D(α)` of the compact 2-handle `H = D² × D²`); the noncompact coordinates `D² × S¹ × (0,1)` of Freedman's text are only used for the local analysis of the type II elements, which enters here as the hypothesis `hstar` (star-like equivalent neighbourhoods of the `Q_i`, Stage 3 of Step 3 — **not** proved here; it rests on Theorem 7.4 Addenda C/E and the mapping-cylinder structure). Likewise `hflat` for the `α₁(d_i)` rests on Lemma 8.1 (the defining-sequence route, CL-003-RELNULL-2 + CL-003-LOCALIZE) and on the §6 facts that the `d_i` are null and flat.

## Nonvacuity and consumers

- Nonvacuity: injective `π` (no nontrivial fibres; `hnull` from `largeFiberValues_eq_empty_of_injective`, `hstar`/`hdisj` vacuous) with any closed `A`; a single flat 4-cell disjoint from `A` (e.g. the quotient of a compact metric space collapsing one flat ball away from `A`).
- Consumers: §8 Step 2 (`α₂`, flat 2-cells `α₁(d_i)`) and Step 3 (`α₃`, star-like equivalent `Q_i`) relative to the attaching region; the type III element `D' × D'` in the preliminary reduction of p. 426; together with Step 1 (`nearHomeomorphismRel_of_definingSequence`, CL-003-RELNULL-2) and Fact 7.1 composition (`NearHomeomorphismRel.comp`, CL-003-RELFACTS) these are the four shrinking producers of the Theorem 8.1 assembly. Open: the geometric inputs for `hstar` (Addenda C/E, mapping cylinders), `hflat` (Lemma 8.1 + §6 nullity/flatness), and Step 1's `ShrinksInside` (unclasping in 4D).

## Completion criteria

`tools/lean_check.py --task CL-003-RELSTAR-2` on the import closure (`BingShrinking`, `NullShrinking`, `RelativeBing`, `NullShrinkingRel`, `MetricCone`, `StarLike`, `StarLikeChart`, `RadialPL`, `StarLikeLevels`, `StarLikeShrinking`, `ConePolar`, `FlatCellStar`, `FlatCellShrinking`, `NullStarLikeRel`); all owned declarations on `propext`/`Classical.choice`/`Quot.sound`, no `sorry`; Codex semantic review; handoff.
