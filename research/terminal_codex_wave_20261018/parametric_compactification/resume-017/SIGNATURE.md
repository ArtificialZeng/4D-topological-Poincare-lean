Planned terminal: `LashofLocalRegularAmbient.exists_local_regular_ambient_factorization`.

For original h4/U/g/p₀/C and compact C⊆U, with P Hausdorff:

```lean
∃ V : TopologicalSpace.Opens P, ∃ hp₀ : p₀ ∈ V,
  ∃ S : Set U, IsCompact S ∧
    ∃ R : V → U ≃ₜ U,
      Continuous (fun z : V × U => R z.1 z.2) ∧
      Continuous (fun z : V × U => (R z.1).symm z.2) ∧
      R ⟨p₀, hp₀⟩ = Homeomorph.refl U ∧
      (∀ p x, x ∉ S → R p x = x ∧ (R p).symm x = x) ∧
      ∃ N : TopologicalSpace.Opens E, C ⊆ N ∧
        ∃ hNU : (N : Set E) ⊆ U,
          ∀ (p : V) (x : N),
            g.eval (p₀, R p ⟨x.val, hNU x.property⟩) =
              g.eval (p.val, ⟨x.val, hNU x.property⟩)
```

There is no global-injection, source inverse, lift, ambient extension or desired source-homeomorphism hypothesis. The original regularity is the genuine local-homeomorphism predicate of the total map; joint continuity alone is not substituted for it.
