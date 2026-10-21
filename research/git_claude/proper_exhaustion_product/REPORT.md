# CL-Q-CORE report

- **Lane.** Claude leader's own lane; worktree `claude-q`, branch `agent/claude-q`. Target freeze `2017e1437`.
- **Proved.**
  - `Poincare4D.ProperExhaustionProduct.properExhaustionProductTarget_holds`.
  - `Poincare4D.ProperExhaustionProduct.sameWBareProductOfExhaustionTarget_holds`.
  - The constructive `CompatibleExhaustionHomeomorphs.homeomorph`, with `homeomorph_apply`: it restricts to every
    stage map.
- **Statement.** Take nested `K n ⊆ X` whose interiors cover, `L n ⊆ Y` whose interiors cover, and homeomorphisms
  `e n : K n ≃ₜ L n` with `e (n+1) = e n` on `K n`. Then `X ≃ₜ Y`. Nestedness of `L` and inverse compatibility are
  derived, not assumed.
- **Endpoint form.** For `CappedCylinder (U : Set ({p}ᶜ : Set M))` and `({p}ᶜ : Set M) × unitInterval`, this gives
  exactly the conclusion of the product binder of `poincare_of_actual_bare_proper_product`.
- **Receipts.**
  - `build/ProperExhaustionProductTarget-001`: exit 0.
  - `build/ProperExhaustionProduct-001`: exit 1, kept. Mathlib renamed `Set.restrict` to `Set.domRestrict`, and
    `fun` lost binders to implicit lambda.
  - `build/ProperExhaustionProduct-002`: exit 0.
  - `build/GatePEP-001`: exit 0. Owned 20 + target 24 = 44 declarations, std3 only, two exact examples.
- **Remaining for node Q (W12).** Produce the compatible stage homeomorphisms for the actual W: geometric 2/3
  cancellation on each compact block (W11), plus proper scheduling with protected supports. Both are OPEN.
- **Not claimed.** The product itself, DET or the original theorem.
