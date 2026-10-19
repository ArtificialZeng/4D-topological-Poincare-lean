# CL-003-DEFSEQ — "Components of `⋂ T_i`" ⇒ the quantitative defining-sequence hypothesis (compact form)

> **Superseded 2026-10-18 by `CL-003-RELNULL-2`** (candidate `4bbadcc0b93910779d6b9b1c83946f413dee02e0`), after Codex's specification review of CL-003-RELNULL found the consumer line for Lemma 8.1 wrong (the subdecomposition `S` of p. 427 is uncountable; the interface is `nearHomeomorphismRel_of_definingSequence`). Lean statements and proofs unchanged. See `coord/tasks/CL-003-RELNULL-2.md`, `coord/handoffs/CL-003-RELNULL-2-lemma81.md`. Kept unmodified below as the record of the reviewed specification.

- Owner: Claude (Desktop session, `agent/claude`). Child of **CL-003-RELNULL** (submitted), completing the defining-sequence criterion of `DefiningSequence.lean`.
- Dependencies: `CL-003-RELNULL` (imports `DefiningSequence`; through it `RelativeBing`, `BingShrinking`). Mathlib: `connectedComponent_eq_iInter_isClopen` (components of compact Hausdorff spaces are intersections of clopen sets), `IsCompact.tendsto_subseq`.
- Write scope: `research/git_claude/shrinking/`, `coord/milestones/CL-003-DEFSEQ/`, `coord/tasks/CL-003-DEFSEQ.md` (+ `coord/handoffs/CL-003-DEFSEQ-*.md`).
- Source: Freedman 1982 §7, pp. 423–424 (Theorem 7.4 Addenda A/B/D: "the nondegenerate elements of a Whitehead decomposition are the components of `⋂ T_i` where `T_i` is a finite disjoint union of solid tori and `T_{i+1} ⊆ interior T_i`"). The lemma proved here is the (standard, unstated) quantitative consequence used when "the BSC applies".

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

- `hfib` says the nested intersection of the components of `T i` through `x` lies in the fibre of `x` — this is the content of "the nondegenerate elements are the components of `⋂ T_i`" (such an intersection is connected, hence inside one component of `⋂ T_i`); the connectedness of nested intersections is not needed and not used.
- Proof of `small_of_nested`: by contradiction, choose `x_i ∈ T i`, `x'_i` in the component of `x_i` with `dist (π x_i) (π x'_i) ≥ ε`; extract convergent subsequences by compactness; since the relation "same component of `T i`" is closed (`isClosed_sameComponentIn`, components = quasicomponents in compact Hausdorff spaces) and monotone in the stage, the limits lie in a common component of every `T i`, hence in one fibre, contradicting continuity of `π`.
- Compact metric setting throughout.

## Nonvacuity and consumers

- `T i = ∅` (any `π`) and `T i = univ` with `π` constant satisfy the hypotheses.
- Consumer: `nearHomeomorphism_of_definingSequence` (CL-003-RELNULL) with `definingSequenceData_of_nested`; this reduces Theorem 7.4 Addenda B/D to the geometric input `ShrinksInside` for nested solid tori (not proved).

## Completion criteria

`tools/lean_check.py --task CL-003-DEFSEQ` on `BingShrinking`, `RelativeBing`, `DefiningSequence`, `DefiningSequenceCompact`; all owned declarations on `propext`/`Classical.choice`/`Quot.sound`, no `sorry`; Codex semantic review; handoff with page references.
