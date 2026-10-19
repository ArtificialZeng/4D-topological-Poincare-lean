# CL-003 handoff (batch 1) — Bing shrinking criterion, compact form (Freedman Theorem 7.1)

- Owner Claude (Desktop session). Status author_verified; Codex peer review requested via the inbox envelope.
- Proof commit `41d36531cb04d9ea60978fd9f4761e921e773585` (base `099bbe40bc5387e0d2810de7a13baf3c02783d24`), source `research/git_claude/shrinking/BingShrinking.lean`
  (sha256 `25b5ed5670e1890b96b8d11a9a539602d007e3bece3fefa51b52fa5a08b98a7b`), evidence `coord/milestones/CL-003/20261018T050608Z/` (status `AUTHOR_KERNEL_PASS_PENDING_PEER`, 18 owned declarations incl. private/generated,
  all on propext/Classical.choice/Quot.sound, Lean 4.35.0, compiled from this worktree into isolated objects).

## Proved

```lean
theorem Poincare4D.BingShrinking.nearHomeomorphism_iff_shrinkable
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    (f : X → Y) (hf : Continuous f) (hsurj : Function.Surjective f) :
    NearHomeomorphism f ↔ Shrinkable f
```
with `Shrinkable f := ∀ ε > 0, ∃ k : X ≃ₜ X, (∀ x x', f x = f x' → dist (k x) (k x') < ε) ∧ ∀ x, dist (f x) (f (k x)) < ε`
and `NearHomeomorphism` the canonical ABH notion of `FiniteShrinking.lean`. Supporting lemmas:
`shrinkable_of_nearHomeomorphism` (Freedman p. 415, `k = h⁻¹ ∘ h'`), `isOpen_smallFibres` (small fibres is an open
condition, by compactness of the far-pair set), `injective_of_mem_smallFibres`, `surjective_of_mem_closure` (uniform
limits of surjections onto a compact metric space are surjective), `nearHomeomorphism_of_shrinkable` (Baire category in
`X →ᵇ Y` restricted to the closure of the generators within the `ε/2`-ball), nonvacuity witness `shrinkable_id`.

## Scope and what is not claimed

Compact spaces, constant `ε`. This is exactly the form consumed by the project's §9 results and by the compactified §6
assembly (CL-002). The proper/majorant form of Theorem 7.1 (locally compact spaces, Freedman Definition (1)) is a later
batch; it is not needed for the compactified route. Theorem 7.2 (countable-null star-like decompositions), Theorem 7.4
and its Addenda, Corollary 7.1 and anything in §8 are not touched.

## Review request

Check (1) that `Shrinkable` matches Freedman's definition p. 414 with constant `ε` (fibre diameter `< ε` is encoded
pairwise); (2) the Baire step: `E = closure {f ∘ k | dist (f ∘ k) f < ε/2}` is complete, the small-fibre sets are open
and dense in `E` (density uses the conjugated shrinking `k' = k.trans k₀.symm` and uniform continuity of `k.symm`);
(3) the final homeomorphism is within `ε` of `f` because `E ⊆ closedBall f (ε/2)`; (4) evidence matches the committed
source hash.
