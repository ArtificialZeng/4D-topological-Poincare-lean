# CL-003-RELATIVE — Relative Bing shrinking criterion (Theorem 7.1 Addendum / Corollary 7.1, compact form) and Fact 7.2

- Owner: Claude (Desktop session, `agent/claude`). Child of **CL-003** (MERGED). Part of the §7 toolbox needed by §8 (CL-004).
- Dependencies: `CL-003` (imports `BingShrinking`: `Shrinkable`, `comp`, `base`, `smallFibres`, the Baire lemmas). Canonical: `Poincare4D.NearHomeomorphism` (`FiniteShrinking.lean`) through it.
- Write scope: `research/git_claude/shrinking/`, `coord/milestones/CL-003-RELATIVE/`, `coord/tasks/CL-003-RELATIVE.md` (+ `coord/handoffs/CL-003-RELATIVE-*.md`).
- Source: Freedman 1982 §7. Theorem 7.1, Addendum (p. 425): the Bing shrinking criterion "has a straightforward generalization to pairs of spaces. In §8 this will be exploited to establish that certain flat disks (the `dᵢ` of §6) stay flat under a decomposition map"; Corollary 7.1 (p. 421): approximations agreeing with `f` over a closed set where `f` is a homeomorphism; p. 427 (Lemma 8.1): "shrinking homeomorphisms … can be chosen to be the identity on `d` and near `∂d`". Fact 7.2 (p. 422) with its proof ("`q' ∘ p'⁻¹` ε-approximates `r`"). Fact 7.1 (composition) is the canonical `NearHomeomorphism.comp`.

## Exact Lean targets (namespace `Poincare4D.BingShrinking`, file `RelativeBing.lean`)

```lean
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]

/-- Relative shrinkability: the shrinking homeomorphisms are the identity on `A`. -/
def ShrinkableRel (f : X → Y) (A : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : X ≃ₜ X, (∀ x ∈ A, k x = x) ∧
    (∀ x x', f x = f x' → dist (k x) (k x') < ε) ∧ ∀ x, dist (f x) (f (k x)) < ε

/-- Uniform approximation by homeomorphisms agreeing with `f` on `A`. -/
def NearHomeomorphismRel (f : X → Y) (A : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ e : X ≃ₜ Y, (∀ x, dist (f x) (e x) < ε) ∧ ∀ x ∈ A, e x = f x

theorem nearHomeomorphismRel_iff_shrinkableRel (f : X → Y) (hf : Continuous f)
    (hsurj : Function.Surjective f) (A : Set X) : NearHomeomorphismRel f A ↔ ShrinkableRel f A

/-- Fact 7.2 (p. 422), compact form (`X` need not be compact). -/
theorem nearHomeomorphism_of_comp_eq {Z : Type*} [MetricSpace Z] {p : X → Y} {q : X → Z} {r : Y → Z}
    (hr : Continuous r) (hq : q = r ∘ p) (hp : NearHomeomorphism p) (hqn : NearHomeomorphism q) :
    NearHomeomorphism r
```

## Faithfulness notes

- Freedman's Addendum speaks of "homeomorphisms of pairs `(X, X') → (Y, Y')`". The form proved here is the one actually used in §8 and in Corollary 7.1: the shrinking homeomorphisms are the identity on the closed set `A = X'` (so `f` is already injective there) and the approximations *agree with `f`* on `A` (hence carry `A` onto `f(A) = Y'`). No closedness of `A` is needed in the statement; the agreement condition is closed in the uniform topology (`isClosed_agree`). A homeomorphism-of-pairs version with `h(X') = Y'` but `h ≠ f` on `X'` is not claimed.
- Proof: the Baire category argument of CL-003 inside the closed subspace of bounded continuous maps agreeing with `f` on `A`; the composite `k ∘ k₀⁻¹` of two homeomorphisms fixing `A` fixes `A`.
- Fact 7.2 uses only uniform continuity of `r` on the compact `Y`; `X` need not be compact.
- Compact constant-`ε` setting throughout; the majorant form is `CL-003-MAJORANT`.

## Nonvacuity and consumers

- `A = ∅` recovers CL-003 (`ShrinkableRel f ∅ ↔ Shrinkable f`); `f = id`, any `A`, is an instance.
- Consumers: §8 Lemma 8.1 (p. 427, approximation of `α₁` on `d × Δ²` agreeing with `α₁` on `d`), §8 Steps 1–3 via Fact 7.2 (p. 426–427 factoring `α = α₃ ∘ α₂ ∘ α₁`), Theorem 7.4 Addenda C and E (Fact 7.2 and Corollary 7.1), the relative control of CL-002's assembly.

## Completion criteria

`tools/lean_check.py --task CL-003-RELATIVE` on `BingShrinking.lean`, `RelativeBing.lean`; all owned declarations on `propext`/`Classical.choice`/`Quot.sound`, no `sorry`; Codex semantic review of the agreement formulation against p. 425/p. 421; handoff with page references.
