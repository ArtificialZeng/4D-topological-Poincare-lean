# Fixed-chart extension over the whole incoming lower-facet union

Implementation target (not claimed verified by this design file), using exactly
`LashofCubicalIncoming.lowerFaces J = {u | u.2=0 ∨ ∃j∈J,u.1 j=0}` and the old flat
`LashofHandleContract.Cube/front/RegularFamily/AgreeNear` identities:

```lean
theorem exists_fixed_chart_incoming_extension
    {P : Type*} [TopologicalSpace P]
    (g : RegularFamily P collar Euclidean4)
    (V : Opens P) (τ : collar → Euclidean4) (hτ : IsLocalHomeomorph τ)
    (R : V → collar ≃ₜ collar)
    (hR : Continuous (fun z : V × collar => R z.1 z.2))
    (hRi : Continuous (fun z : V × collar => (R z.1).symm z.2))
    (L : Opens Euclidean4) (hXL : attaching ⊆ L) (hLC : L ≤ collar)
    (hfactor : ∀ (v : V) (x : L),
      τ (R v ⟨x.val,hLC x.property⟩) =
        g.eval (v.val,⟨x.val,hLC x.property⟩))
    (k : ℕ) (J : Finset (Fin k)) (a : C(Cube k × unitInterval,V))
    (D A : Opens Euclidean4) (hMD : handleCore ⊆ D) (hDE : D ≤ expanded)
    (hXA : attaching ⊆ A) (hAD : A ≤ D) (hAC : A ≤ collar)
    (f : RegularFamily (lowerFaces J) D Euclidean4)
    (hmatch : ∀ (u : lowerFaces J) (x : A),
      f.eval (u,⟨x.val,hAD x.property⟩) =
        g.eval ((a u.val).val,⟨x.val,hAC x.property⟩)) :
    ∃ (N : Opens Euclidean4) (_hMN : handleCore ⊆ N) (hND : N ≤ D)
      (F : RegularFamily (Cube k × unitInterval) N Euclidean4),
      (∀ (u : lowerFaces J) (x : N),
        F.eval (u.val,x) = f.eval (u,⟨x.val,hND x.property⟩)) ∧
      AgreeNear attaching F.eval
        (g.along ⟨fun u => (a u).val,continuous_subtype_val.comp a.continuous⟩)
```

The proof must obtain the actual `e` from `exists_front_to_lower_face_union`, pull `f`
back along `p↦e(front p)` into its **actual incoming-union subtype**, replace `a` by
`a∘e`, call the unchanged fixed-chart consumer, then pull its output along `e⁻¹`.
The exact image equation supplies every incoming point's original front preimage.
The entire incoming equality and the common original `g` germ must both be restored.
No assertion that `e` fixes the zero vertex is used; the consumed theorem normalizes
at its actual `a∘e(0,0)` internally.

This is a finite local consumer, not subdivision/finite-pasting/global CX-101. Old
sample-chain acceptance remains explicitly provisional. No desired extension,
output compatibility, replacement chart, or additional normalization is an input.
