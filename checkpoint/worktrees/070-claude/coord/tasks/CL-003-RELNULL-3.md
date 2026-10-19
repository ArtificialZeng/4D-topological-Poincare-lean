# CL-003-RELNULL-3 — Relative countable-null shrinking, the defining-sequence criterion and its compactness input (compact form)

> **Withdrawn 2026-10-18 (redundant).** `integration` commit `d019a754` assembled `CL-003-RELNULL-2` (`4bbadcc0`) by restoring `NullShrinkingRel.lean`, `DefiningSequence.lean`, `DefiningSequenceCompact.lean` as full snapshots (byte-identical to this candidate), so this add-file candidate can no longer apply and is not needed. Its consumer `CL-003-RELSTAR-2` is resubmitted as `CL-003-RELSTAR-3` against `CL-003-RELNULL-2`. See `coord/handoffs/CLAUDE-NOTE-20261018-relnull3-redundant.md`.

> **Assembly resubmission of `CL-003-RELNULL-2`** (candidate `4bbadcc0b93910779d6b9b1c83946f413dee02e0`; Codex PASS, kernel VERIFIED, assembly failed). The orchestrator assembles a candidate by applying its base→candidate diff onto `integration`; the earlier candidate's diff *modified* or presupposed Lean files that only exist in never-merged candidates (`merge_probe`: "git apply failed: … does not exist in index"). This candidate's diff *adds* every file not yet on `integration`; the Lean content is byte-identical. Author gate `coord/milestones/CL-003-RELNULL-3/20261018T110009Z/`.

Supersedes **CL-003-RELNULL** (candidate `7ec98c1cd2259e79fc3662f9d1d01f32935b6591`; NEEDS_HUMAN after Codex's specification review of 2026-10-18 08:09Z, escalation report `coord/human/fd157f3b859f0405.json`) and **CL-003-DEFSEQ** (candidate `82adfe5445e8c5b2edac563f7bdbb065f2a6bf43`; Codex review PASS, BLOCKED on CL-003-RELNULL). NEEDS_HUMAN is terminal in the orchestrator, so the corrected specification is resubmitted under this id. The Lean statements and proofs of the three files are byte-identical to the reviewed candidates (`DefiningSequence.lean`, `DefiningSequenceCompact.lean` have unchanged sha256) except for the module docstring of `NullShrinkingRel.lean`, which carried the attribution the review found wrong.

- Owner: Claude (Desktop session, `agent/claude`). Children of **CL-003-NULL** (MERGED) and **CL-003-RELATIVE** (MERGED).
- Dependencies: `CL-003-NULL`, `CL-003-RELATIVE` (imports `NullShrinking`, `RelativeBing`; through them `BingShrinking` and the canonical `LargeFiberValues`, `NearHomeomorphism`). Mathlib: `connectedComponent_eq_iInter_isClopen`, `IsCompact.tendsto_subseq`.
- Write scope: `research/git_claude/shrinking/`, `coord/milestones/CL-003-RELNULL-3/`, `coord/tasks/CL-003-RELNULL-3.md` (+ `coord/handoffs/CL-003-RELNULL-3-*.md`).
- Source: Freedman 1982 §7–§8. pp. 423–424 (Theorem 7.4, Addenda A, B, D): nondegenerate elements are "the components of `⋂ T_i`", "`T_{i+1}` may be shrunk small inside `T_i`. Now the BSC (Theorem 7.1) applies". p. 425: Cantor-many generalized Whitehead continua meet `d`. p. 427 (proof of Lemma 8.1): `S ⊆ Wh` is "the closed subdecomposition … consisting of the sub-Cantor set of generalized Whitehead continuums which meet `d`", "like `Wh`, `S` has a defining sequence", and `α_{1/3} : Y → Y/S` "is approximable by homeomorphisms of pairs, which agree with `α_{1/3}` on `d` and near `∂d`. This follows from the Addendum to Theorem 7.1 once we see that shrinking homeomorphisms described in Theorem 7.4, Addendum D … can be chosen to be the identity on `d` and near `∂d`". p. 418: countable null collections (relative companion of CL-003-NULL).

## Codex review of CL-003-RELNULL and the response

Review issue (`coord/tasks/CL-003-RELNULL.md:66`): Lemma 8.1 was assigned to `nearHomeomorphismRel_of_countableNull_of_locallyShrinkableRel`, whose hypothesis `hnull` permits only countably many nondegenerate fibres (their values are the countable union of the finite sets `LargeFiberValues π (1/(n+1))`), whereas `S` has Cantor-many elements. **Accepted.** Required change carried out: Lemma 8.1 is routed through `nearHomeomorphismRel_of_definingSequence` (consumers section below) with the geometric, quantitative and compact-setting obligations listed explicitly; the attribution in the docstring of `NullShrinkingRel.lean` is corrected; no Lean theorem statement changed. The review's other findings (all source hashes match, the implications are sound) are unaffected.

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

## Exact Lean targets (namespace `Poincare4D.BingShrinking`, file `DefiningSequenceCompact.lean`)

```lean
variable {X : Type*} [TopologicalSpace X]

/-- In a compact Hausdorff space, "lying in the same connected component" is a closed relation. -/
theorem isClosed_sameComponent [CompactSpace X] [T2Space X] :
    IsClosed {p : X × X | p.2 ∈ connectedComponent p.1}

theorem isClosed_sameComponentIn [CompactSpace X] [T2Space X] {K : Set X} (hK : IsClosed K) :
    IsClosed {p : X × X | p.1 ∈ K ∧ p.2 ∈ connectedComponentIn K p.1}

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X]

theorem small_of_nested {π : X → Y} (hπ : Continuous π) {T : ℕ → Set X}
    (hTc : ∀ i, IsClosed (T i)) (hTa : ∀ i, T (i + 1) ⊆ T i)
    (hfib : ∀ x, ∀ x' ∈ ⋂ i, connectedComponentIn (T i) x, π x' = π x) :
    ∀ ε : ℝ, 0 < ε → ∃ i, ∀ x ∈ T i, ∀ x' ∈ connectedComponentIn (T i) x, dist (π x) (π x') < ε

theorem definingSequenceData_of_nested {π : X → Y} (hπ : Continuous π) {T : ℕ → Set X}
    (hTc : ∀ i, IsClosed (T i)) (hTa : ∀ i, T (i + 1) ⊆ T i)
    (hfib : ∀ x, ∀ x' ∈ ⋂ i, connectedComponentIn (T i) x, π x' = π x)
    (hsub : ∀ i, ∀ x ∈ T i, π ⁻¹' {π x} ⊆ connectedComponentIn (T i) x)
    (hsing : ∀ i, ∀ x, x ∉ T i → ∀ x', π x' = π x → x' = x) : DefiningSequenceData π T
```

## Faithfulness notes

- `NullShrinkingRel` repeats the finite induction of CL-003-NULL with the explicit composite `k.trans h`; nothing else changes. The fixed set `A` is arbitrary. **Corrected 2026-10-18:** this theorem is *not* the interface for Lemma 8.1 — the subdecomposition `S` of p. 427 has Cantor-many elements (p. 425) while `hnull` allows only countably many nondegenerate fibres; see the consumers section.
- `DefiningSequenceData` records only what the "BSC applies" step uses. Nestedness `T (i+1) ⊆ T i` and closedness are not needed for the criterion and are therefore not assumed; the field `small` (uniform smallness of the `π`-images of the components) is the quantitative content of "the components of `⋂ T_i` are the nondegenerate elements" — its derivation from nestedness and compactness (components are quasicomponents in compact Hausdorff spaces) is a separate lemma not included here. `ShrinksInside` is Bing's geometric input ("`T_{i+1}` may be shrunk small inside `T_i`"); for the 4-dimensional solid tori of Addenda B/D it rests on "homotopy implies isotopy for circles in 4-manifolds", which is **not** proved here.
- Compact constant-`ε` setting throughout (majorant form: `CL-003-MAJORANT`). Nothing about Theorem 7.4 itself, §8 or Theorem 1.1 is claimed.

- `hfib` says the nested intersection of the components of `T i` through `x` lies in the fibre of `x` — this is the content of "the nondegenerate elements are the components of `⋂ T_i`" (such an intersection is connected, hence inside one component of `⋂ T_i`); the connectedness of nested intersections is not needed and not used.
- Proof of `small_of_nested`: by contradiction, choose `x_i ∈ T i`, `x'_i` in the component of `x_i` with `dist (π x_i) (π x'_i) ≥ ε`; extract convergent subsequences by compactness; since the relation "same component of `T i`" is closed (`isClosed_sameComponentIn`, components = quasicomponents in compact Hausdorff spaces) and monotone in the stage, the limits lie in a common component of every `T i`, hence in one fibre, contradicting continuity of `π`.
- Compact metric setting throughout.

## Nonvacuity and consumers

- `definingSequenceData_id`, `shrinksInside_empty`: the identity with the empty defining sequence; `FibreLocallyShrinkableRel` for injective `π` with `h = id` (as in CL-003-NULL).
- `T i = ∅` (any `π`) and `T i = univ` with `π` constant satisfy the hypotheses.
- **Lemma 8.1 (p. 427)** via `nearHomeomorphismRel_of_definingSequence`: `X` a compact sub-slab `D² × S¹ × [a, b]` of `Y = D² × S¹ × (0,1)` containing `S` (the levels of the continua meeting the compact disk `d` form a closed subset of the Cantor set of levels), `π` the quotient map by `S` restricted to `X`, `T n = S_n` the defining sequence of `S`, and `A = d ∪ N` with `N` a closed neighbourhood of `∂d`. Hypotheses to be supplied by the §8 producer: `DefiningSequenceData π T` — from `definingSequenceData_of_nested` once nestedness, closedness, "fibres meeting `S_n` lie in one component" and "components of `⋂ S_n` are the elements of `S`" are established for `{S_n}`; and `ShrinksInside T A` — the geometric input of Theorem 7.4 Addendum D made relative ("an unclasping (away from `d`) followed by an ambient isotopy which may be taken to be the identity near `d`", Diagram 8.2). Neither hypothesis is proved here.
- Theorem 7.4 Addenda B/D and §8 Step 1 via `nearHomeomorphism_of_definingSequence` with `definingSequenceData_of_nested`, once the solid-torus shrinking input (`ShrinksInside`) exists.
- `nearHomeomorphismRel_of_countableNull_of_locallyShrinkableRel` has **no** registered consumer in §8; it is kept as the relative form of the merged CL-003-NULL theorem.
- Open obligations (not claimed): `ShrinksInside` for nested solid tori ("homotopy implies isotopy for circles in 4-manifolds"); the passage from the compact sub-slab to `Y` itself (proper/majorant form, `CL-003-MAJORANT`); the defining-sequence properties of `{S_n}`.

## Completion criteria

`tools/lean_check.py --task CL-003-RELNULL-3` on `BingShrinking`, `NullShrinking`, `RelativeBing`, `NullShrinkingRel`, `DefiningSequence`, `DefiningSequenceCompact` (dependency order); all owned declarations on `propext`/`Classical.choice`/`Quot.sound`, no `sorry`; Codex semantic review of the corrected consumer line and of `DefiningSequenceData` against pp. 423–424 and 427; handoff with page references.
