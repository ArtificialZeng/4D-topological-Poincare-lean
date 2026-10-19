# Boundary RLP actually produces inverse homotopy data

The whole terminal is now complete. Namespace `LashofBoundaryRLPInverse`:

```lean
exists_inverse (f : X ⟶ Y) (hf : SSet.modelCategoryQuillen.I.rlp f) :
  ∃ r : Y ⟶ X, r ≫ f = 𝟙 Y ∧
    Nonempty (SSet.Homotopy (f ≫ r) (𝟙 X))

exists_homotopy_equivalence (f : X ⟶ Y)
    (hf : SSet.modelCategoryQuillen.I.rlp f) :
  ∃ r : Y ⟶ X,
    Nonempty (SSet.Homotopy (f ≫ r) (𝟙 X)) ∧
    Nonempty (SSet.Homotopy (r ≫ f) (𝟙 Y))
```

No `KanComplex`, full `ModelCategory`, given inverse, chosen filler, or homotopy premise is added. The actual boundary RLP premise remains explicit: this generic result does NOT prove it for any particular geometric restriction.

## Actual construction

DeepSeek's already proved `DS031.exists_section` is imported from the byte-identical fixed 051a1150 source copied as `inputs/DS031Section.lean`; its namespace and all bytes are unchanged. `DS031_INPUT.json` binds the full original Git commit/path/SHA. The later ada64f67 failed snapshot was inspected for continuation and is not imported or accepted. Mathematical attribution is joint: DeepSeek actual section/two-copy draft, root constructive design, Codex remaining endpoint/cylinder proof.

The concrete `TwoCopies X` uses degreewise sums. All `map` and `app` fields are genuine TypeCat morphisms built with `↾`. Its functor laws explicitly use `X.map_id` and `X.map_comp`, rather than assuming them definitionally true. Endpoint naturality uses the actual endpoint naturality equations. `endpointMap_mono` proves degreewise injectivity: same-copy equality follows from the physical first coordinate; opposite-copy equality contradicts the actual interval endpoint coordinates at vertex zero, including degree zero.

With the strict section r, `mergeMaps (f ≫ r) id` is the actual top map on the two disjoint copies. The actual bottom is `fst ≫ f`; the square commutes by `r ≫ f = id`. DeepSeek's actual mono-lifting lemma supplies the true diagonal against the endpoint mono. Composing it with left/right gives the literal endpoints `f ≫ r` and `id`. Its empty-relative-source equation is proved from False, yielding an actual `SSet.Homotopy`, not equality of arrow classes. The same r gives both homotopies in the wrapper; the strict composite's homotopy is constant.

## Actual compilation and limits

Official Lean 4.35.0 private `section-01` compiles the exact copied section. Its two inherited `haveI` style warnings are preserved rather than edited. `inverse-04` compiles the entire new producer with exit 0 and zero diagnostics. Four terminal transitive axiom queries (`DS031.exists_section`, endpoint mono, exact inverse terminal, two-sided wrapper) all report exactly `[propext, Classical.choice, Quot.sound]`.

The first three new attempts are retained. They concerned a degreewise-mono instance binder, an extent tactic leaving the second product goal, evaluating the standard simplex at a symbolic degree, and a small finite-type inequality API. Only inverse-04 accepts the final source; no failed query is treated as passing. No inherited-library rebuild or all-owned census was performed.

Private objects `build/objects`; exact environment `build/environment.json`; direct old source/main bindings in `INPUTS.json`; successful new source/main/receipt hashes in `SOURCE_FREEZE.json`. No original DS file, shared cache, Git, task state, or another scope was modified. This is author completion evidence, not nonauthor acceptance. No global S2, geometric RLP, DET, or unconditional Poincaré result is claimed. This bounded task stops at its whole terminal; no third mathematical direction is started.
