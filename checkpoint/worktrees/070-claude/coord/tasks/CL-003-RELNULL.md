# CL-003-RELNULL — Relative countable-null shrinking and the defining-sequence criterion (compact form)

> **Superseded 2026-10-18 by `CL-003-RELNULL-2`** (candidate `4bbadcc0b93910779d6b9b1c83946f413dee02e0`), after Codex's specification review of CL-003-RELNULL found the consumer line for Lemma 8.1 wrong (the subdecomposition `S` of p. 427 is uncountable; the interface is `nearHomeomorphismRel_of_definingSequence`). Lean statements and proofs unchanged. See `coord/tasks/CL-003-RELNULL-2.md`, `coord/handoffs/CL-003-RELNULL-2-lemma81.md`. Kept unmodified below as the record of the reviewed specification.

- Owner: Claude (Desktop session, `agent/claude`). Children of **CL-003-NULL** (MERGED) and **CL-003-RELATIVE** (submitted). §7 toolbox for §8 (Lemma 8.1) and for Theorem 7.4, Addenda B/D.
- Dependencies: `CL-003-NULL`, `CL-003-RELATIVE` (imports `NullShrinking`, `RelativeBing`; through them `BingShrinking` and the canonical `LargeFiberValues`, `NearHomeomorphism`).
- Write scope: `research/git_claude/shrinking/`, `coord/milestones/CL-003-RELNULL/`, `coord/tasks/CL-003-RELNULL.md` (+ `coord/handoffs/CL-003-RELNULL-*.md`).
- Source: Freedman 1982 §7–§8. p. 427 (proof of Lemma 8.1): "the shrinking homeomorphisms described in Theorem 7.4, Addendum D … can be chosen to be the identity on `d` and near `∂d`"; pp. 423–424 (Theorem 7.4, Addenda A, B, D): nondegenerate elements are "the components of `⋂ T_i`", "`T_{i+1}` may be shrunk small inside `T_i`. Now the BSC (Theorem 7.1) applies."

## Exact Lean targets (namespace `Poincare4D.BingShrinking`)

File `NullShrinkingRel.lean`:

```lean
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Lemma 7.1's conclusion for the fibre over `y`, with the shrinking homeomorphism fixing `A`. -/
def FibreLocallyShrinkableRel (π : X → Y) (y : Y) (A : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ U : Set X, IsOpen U → π ⁻¹' {y} ⊆ U →
    ∃ h : X ≃ₜ X, (∀ x ∈ A, h x = x) ∧
      (∀ x, x ∉ U → h x = x) ∧
      (∀ x x', π x = y → π x' = y → dist (h x) (h x') < ε) ∧
      (∀ y' x₀, π x₀ = y' → h x₀ ≠ x₀ →
        ∀ x x', π x = y' → π x' = y' → dist (h x) (h x') < ε)

variable (π : X → Y) (hπ : Continuous π) [CompactSpace X] [CompactSpace Y]

theorem shrinkableRel_of_countableNull_of_locallyShrinkableRel {A : Set X}
    (hnull : ∀ δ : ℝ, 0 < δ → (LargeFiberValues π δ).Finite)
    (hloc : ∀ y, FibreLocallyShrinkableRel π y A) : ShrinkableRel π A

theorem nearHomeomorphismRel_of_countableNull_of_locallyShrinkableRel {A : Set X}
    (hsurj : Function.Surjective π) (hnull : ∀ δ : ℝ, 0 < δ → (LargeFiberValues π δ).Finite)
    (hloc : ∀ y, FibreLocallyShrinkableRel π y A) : NearHomeomorphismRel π A
```

File `DefiningSequence.lean`:

```lean
structure DefiningSequenceData (π : X → Y) (T : ℕ → Set X) : Prop where
  fibre_subset : ∀ i, ∀ x ∈ T i, π ⁻¹' {π x} ⊆ connectedComponentIn (T i) x
  singleton_of_notMem : ∀ i, ∀ x, x ∉ T i → ∀ x', π x' = π x → x' = x
  small : ∀ ε : ℝ, 0 < ε → ∃ i, ∀ x ∈ T i, ∀ x' ∈ connectedComponentIn (T i) x, dist (π x) (π x') < ε

def ShrinksInside (T : ℕ → Set X) (A : Set X) : Prop :=
  ∀ i, ∀ ε : ℝ, 0 < ε → ∃ j, ∃ h : X ≃ₜ X, (∀ x ∈ A, h x = x) ∧ (∀ x, x ∉ T i → h x = x) ∧
    (∀ x ∈ T i, h x ∈ connectedComponentIn (T i) x) ∧
    ∀ x ∈ T j, ∀ x' ∈ connectedComponentIn (T j) x, dist (h x) (h x') < ε

theorem shrinkableRel_of_definingSequence {π : X → Y} {T : ℕ → Set X}
    (hT : DefiningSequenceData π T) {A : Set X} (hsh : ShrinksInside T A) : ShrinkableRel π A

theorem nearHomeomorphismRel_of_definingSequence [CompactSpace X] [CompactSpace Y] {π : X → Y}
    (hπ : Continuous π) (hsurj : Function.Surjective π) {T : ℕ → Set X}
    (hT : DefiningSequenceData π T) {A : Set X} (hsh : ShrinksInside T A) : NearHomeomorphismRel π A
```
(plus the `A = ∅` forms `shrinkable_of_definingSequence`, `nearHomeomorphism_of_definingSequence`.)

## Faithfulness notes

- `NullShrinkingRel` repeats the finite induction of CL-003-NULL with the explicit composite `k.trans h`; nothing else changes. The fixed set `A` is arbitrary; in Lemma 8.1 it is the disk `d` (fibres meeting `d` are shrunk towards their point of `d`).
- `DefiningSequenceData` records only what the "BSC applies" step uses. Nestedness `T (i+1) ⊆ T i` and closedness are not needed for the criterion and are therefore not assumed; the field `small` (uniform smallness of the `π`-images of the components) is the quantitative content of "the components of `⋂ T_i` are the nondegenerate elements" — its derivation from nestedness and compactness (components are quasicomponents in compact Hausdorff spaces) is a separate lemma not included here. `ShrinksInside` is Bing's geometric input ("`T_{i+1}` may be shrunk small inside `T_i`"); for the 4-dimensional solid tori of Addenda B/D it rests on "homotopy implies isotopy for circles in 4-manifolds", which is **not** proved here.
- Compact constant-`ε` setting throughout (majorant form: `CL-003-MAJORANT`). Nothing about Theorem 7.4 itself, §8 or Theorem 1.1 is claimed.

## Nonvacuity and consumers

- `definingSequenceData_id`, `shrinksInside_empty`: the identity with the empty defining sequence; `FibreLocallyShrinkableRel` for injective `π` with `h = id` (as in CL-003-NULL).
- Consumers: Lemma 8.1 (p. 427) via `nearHomeomorphismRel_of_countableNull_of_locallyShrinkableRel`; Theorem 7.4 Addenda B/D and §8 Step 1 via `nearHomeomorphism_of_definingSequence` once the solid-torus shrinking input is available.

## Completion criteria

`tools/lean_check.py --task CL-003-RELNULL` on `BingShrinking`, `NullShrinking`, `RelativeBing`, `NullShrinkingRel`, `DefiningSequence` (dependency order); all owned declarations on `propext`/`Classical.choice`/`Quot.sound`, no `sorry`; Codex semantic review of `DefiningSequenceData` against pp. 423–424; handoff with page references.
