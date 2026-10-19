# DS-026 progress

## Proved and compiling

`ModelIsotopy.lean` (to be audited):

```lean
theorem exists_model_isotopy {e : E4 ≃ₜ E4} {b : ℝ} (hb : 0 ≤ b)
    (hfix : ∀ x : E4, b ≤ ‖x‖ → e.symm x = x) :
    ∃ H : ℝ → E4 ≃ₜ E4,
      Continuous (fun q : ℝ × E4 => H q.1 q.2) ∧
      Continuous (fun q : ℝ × E4 => (H q.1).symm q.2) ∧
      H 0 = Homeomorph.refl E4 ∧ H 1 = e.symm ∧
      (∀ t : ℝ, EqOn (H t) id (ball (0 : E4) b)ᶜ ∧ EqOn (H t).symm id (ball (0 : E4) b)ᶜ)
```

— the Alexander trick applied to the inverse compression (the model isotopy from the identity to
`e.symm`, with joint continuity and exterior fixing).

## Remaining (in progress)

`Main.lean` (scratch) assembles the full contract: the DS025 chart and compression, the radius `a`,
`b = (a+1)/2`, the model isotopy restricted to `unitInterval`, the parametric extension through the
chart (`exists_homeomorphism_extension_family_of_isOpenEmbedding`), and the seven conjuncts.  The
assembly currently has three elaboration residuals in the last blocks:

1. the composition identity `c ∘ Ht' t = fun y => F t (c y)` (orientation/`funext` friction);
2. the `by_cases h : ‖z‖ < b` block in the endpoint shell inclusion (branch restructuring);
3. a small argument-order mismatch in the `compression_mapsTo` call.

No mathematical content is missing: the route is exactly the packet's (Alexander trick + parametric
compact-support extension, no radial re-derivation).
