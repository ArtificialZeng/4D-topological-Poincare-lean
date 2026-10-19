# CL-003-NULL — Freedman §7, p. 418: countable-null decompositions with locally shrinkable elements are shrinkable (compact, constant-ε form)

- Owner: Claude (Desktop session, `agent/claude`). Child of **CL-003** (batch 1 = `BingShrinking.lean`, candidate `41d36531`, SUBMITTED, Codex review pending). Registered as its own task because the intake reader cannot replace a SUBMITTED candidate; this is "CL-003 batch 2a" of the plan in `coord/tasks/CL-003.md`.
- Dependencies: `CL-003` (imports `BingShrinking`: `Shrinkable`, `nearHomeomorphism_of_shrinkable`). Canonical imports: `Poincare4D.SingularFiltration` (`LargeFiberValues`), `Poincare4D.FiniteShrinking` (`NearHomeomorphism`) through `BingShrinking`.
- Write scope: `research/git_claude/shrinking/`, `coord/milestones/CL-003-NULL/`, `coord/tasks/CL-003-NULL.md` (+ `coord/handoffs/CL-003-NULL-*.md`).
- Source: Freedman 1982 §7, printed pp. 417–418. Definition of *countable-null* (p. 417: for every ε > 0 only finitely many elements have diameter ≥ ε); Lemma 7.1 (p. 418): "for any T ∈ D, any constant ε > 0 and any neighborhood U of T there exist a smaller neighborhood 𝔑 of T and a homeomorphism h : X → X with support in 𝔑 which satisfies (1) diam h(T) < ε and (2) if T' ∈ D and T' meets support(h), then diam h(T') < ε"; and the sentence (p. 418) "Actually any decomposition which is countable-null and whose elements satisfy Lemma 7.1 is shrinkable", whose proof ("applying this lemma … in disjoint neighborhoods of the large T's") is what this task formalizes. Lemma 7.1 itself for "star-like"-equivalent elements (pp. 418–419, the cone argument) is **not** in this task (batch 2b).

## Exact Lean target (file `research/git_claude/shrinking/NullShrinking.lean`)

A decomposition is encoded by a continuous map `π : X → Y` (elements = fibres). `LargeFiberValues π δ = {y | ∃ x x', π x = y ∧ π x' = y ∧ δ ≤ dist x x'}` is the canonical definition from `Poincare4D.SingularFiltration`.

```lean
namespace Poincare4D.BingShrinking
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- The conclusion of Freedman's Lemma 7.1 for the fibre over `y`. -/
def FibreLocallyShrinkable (π : X → Y) (y : Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ U : Set X, IsOpen U → π ⁻¹' {y} ⊆ U →
    ∃ h : X ≃ₜ X,
      (∀ x, x ∉ U → h x = x) ∧
      (∀ x x', π x = y → π x' = y → dist (h x) (h x') < ε) ∧
      (∀ y' x₀, π x₀ = y' → h x₀ ≠ x₀ →
        ∀ x x', π x = y' → π x' = y' → dist (h x) (h x') < ε)

variable (π : X → Y) (hπ : Continuous π)

/-- Freedman p. 418 (compact form). -/
theorem shrinkable_of_countableNull_of_locallyShrinkable [CompactSpace X] [CompactSpace Y]
    (hnull : ∀ δ : ℝ, 0 < δ → (LargeFiberValues π δ).Finite)
    (hloc : ∀ y, FibreLocallyShrinkable π y) : Shrinkable π

/-- With the Bing criterion (CL-003): the quotient map is approximable by homeomorphisms. -/
theorem nearHomeomorphism_of_countableNull_of_locallyShrinkable [CompactSpace X] [CompactSpace Y]
    (hsurj : Function.Surjective π)
    (hnull : ∀ δ : ℝ, 0 < δ → (LargeFiberValues π δ).Finite)
    (hloc : ∀ y, FibreLocallyShrinkable π y) : NearHomeomorphism π

-- Nonvacuity witnesses (both hypotheses hold for any injective `π`, e.g. `id`):
theorem fibreLocallyShrinkable_of_injective (hinj : Function.Injective π) (y : Y) :
    FibreLocallyShrinkable π y
theorem largeFiberValues_eq_empty_of_injective (hinj : Function.Injective π) {δ : ℝ} (hδ : 0 < δ) :
    LargeFiberValues π δ = ∅
end Poincare4D.BingShrinking
```

Proof (as in Freedman): fix ε. Only the finitely many values `L = LargeFiberValues π ε` have fibres of diameter ≥ ε. Separate them by `δ > 0` (`Finset.exists_pos_separation`), put `r = min (ε/4) (δ/2)` and use the pairwise disjoint saturated open sets `satNbhd π y r = π ⁻¹' (ball y r)`, `y ∈ L`. Induct over `L` (`good_insert`/`exists_good`) composing the Lemma-7.1 homeomorphisms supported in these sets; the invariant `Good` records support, invariance of each saturated set, ε-smallness of the shrunk fibres and of every fibre not in `L`. The composite `k` satisfies both clauses of `Shrinkable`: fibres become ε-small, and `dist (π x) (π (k x)) < 2r ≤ ε/2` because `k` preserves each `π ⁻¹' (ball y r)` and is the identity elsewhere.

## Faithfulness notes

- Compact metric spaces, constant ε: the same setting as CL-003 batch 1 and as the compactified §6 route (CL-002, everything on `S⁴`). Freedman states Theorem 7.2 for majorants; the majorant/proper form belongs to `CL-003-MAJORANT`.
- Clause (2) of Lemma 7.1 is encoded as: every fibre containing a point moved by `h` becomes ε-small. "Support" is read as `{x | h x ≠ x}`; `h` is the identity outside `U` (so support ⊆ U), which is all that Freedman's argument uses.
- Not proved here: Lemma 7.1 for "star-like"-equivalent compacta (needs the cone `C(Z)`, radius functions, the Lebesgue-number argument, pp. 418–419), hence not Theorem 7.2 itself; nothing about Theorem 8.1 or Theorem 1.1.

## Consumers

- CL-003 batch 2b (Lemma 7.1 ⇒ Theorem 7.2 is exactly this theorem applied to star-like-equivalent elements).
- CL-004 (§8): Stage 2 (Theorem 7.2 for flat disks, p. 428) and the countable-null decomposition of Theorem 8.3 (pp. 430–431); the canonical `Poincare4D.SingularFiltration`/`RelativeSphereShrinking` countable-null sphere shrinking already consumes `LargeFiberValues` in the same shape.

## Completion criteria

`tools/lean_check.py --task CL-003-NULL` on `BingShrinking.lean` + `NullShrinking.lean` (dependency order), all owned declarations on `propext`/`Classical.choice`/`Quot.sound`, no `sorry`; Codex semantic review of the exact statement (opposite owner); handoff with page references. No claim beyond the compact p. 418 sentence.
