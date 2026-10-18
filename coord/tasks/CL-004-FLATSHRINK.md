# CL-004-FLATSHRINK — Theorem 7.2 for null families of flat 2-cells (Freedman §8, Step 2, p. 427), compact form

- Owner: Claude (Desktop session, `agent/claude`). Child of **CL-003-STARLIKE** (MERGED) and **CL-004-STARCELL** (MERGED). Second item of CL-004 (§8).
- Dependencies: `CL-003-STARLIKE`, `CL-004-STARCELL` (imports `StarLikeShrinking`, `FlatCellStar`).
- Write scope: `research/git_claude/shrinking/`, `coord/milestones/CL-004-FLATSHRINK/`, `coord/tasks/CL-004-FLATSHRINK.md` (+ `coord/handoffs/CL-004-FLATSHRINK-*.md`).
- Source: Freedman 1982 §8, Step 2, p. 427: "If we establish that each `α₁(dᵢ)` is flat, we can apply Theorem 7.2 to conclude that `α₂` is ABH. The hypothesis is satisfied since a flat `q`-cell … is certainly a star-like equivalent set. Furthermore, the collection `{dⱼₖ}` is null by construction."

## Exact Lean targets (namespace `Poincare4D.BingShrinking`, file `FlatCellShrinking.lean`)

```lean
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
  {π : X → Y} (hπ : Continuous π)

theorem shrinkable_of_countableNull_of_flatTwoCells
    (hnull : ∀ δ : ℝ, 0 < δ → (LargeFiberValues π δ).Finite)
    (hflat : ∀ y, (π ⁻¹' {y}).Nontrivial → IsFlatTwoCell (π ⁻¹' {y})) : Shrinkable π

theorem nearHomeomorphism_of_countableNull_of_flatTwoCells (hsurj : Function.Surjective π)
    (hnull : ∀ δ : ℝ, 0 < δ → (LargeFiberValues π δ).Finite)
    (hflat : ∀ y, (π ⁻¹' {y}).Nontrivial → IsFlatTwoCell (π ⁻¹' {y})) : NearHomeomorphism π
```

`IsFlatTwoCell` (CL-004-STARCELL): the image of the standard disk `plane ∩ closedBall 0 1 ⊆ ℝ⁴` under an open embedding `ℝ⁴ → X`; `Shrinkable`, `LargeFiberValues`, `NearHomeomorphism` as in CL-003 and the canonical library.

## Faithfulness notes

- Exactly the composition of CL-003-STARLIKE (Theorem 7.2, compact constant-ε) with CL-004-STARCELL (flat cells are star-like-equivalent). The hypothesis "nondegenerate elements are flat 2-cells" is the collared flatness of a full `ℝ⁴` chart; Freedman's "flat `q`-cell having the neighbourhood structure of `(Bq × Bⁿ⁻q, ½Bq × 0)`" is the same convention up to the obvious rescaling.
- The input "each `α₁(dᵢ)` is flat" (Lemma 8.1) is **not** proved here; this task supplies the Theorem 7.2 side of Step 2 only. Compact constant-ε setting.

## Nonvacuity and consumers

- `π = id` (no nondegenerate fibres); the standard disk `plane ∩ closedBall 0 1` with `φ = id` is a flat 2-cell.
- Consumer: CL-004 §8 Step 2 (`α₂` is ABH), once Lemma 8.1 and the design (D6) are available.

## Completion criteria

`tools/lean_check.py --task CL-004-FLATSHRINK` on the eleven files in dependency order; all owned declarations on `propext`/`Classical.choice`/`Quot.sound`, no `sorry`; Codex semantic review; handoff with page references.
