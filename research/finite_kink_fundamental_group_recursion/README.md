# Arbitrary finite-kink fundamental group and based positive generators

This research batch completes the finite fundamental-group computation over the actual spaces already constructed in the canonical project. It does not modify the four frozen intermediate files in `research/finite_kink_fundamental_group` or canonical sources.

## Endpoints

All new constants are in `Poincare4D.FiniteKinkFundamentalGroup`.

```lean
freeGroupEquivActual {n : ℕ} (sign : Fin n → Bool) :
  FreeGroup (Fin n) ≃*
    FundamentalGroup (FiniteKinkPlumbing.Space sign) (actualBasepoint sign)
```

The basepoint is explicit: `actualBasepoint_formula` identifies it with the value of the actual constructed core disk at real source coordinate zero. The zero-kink case uses the proved contractibility of the actual unpinched interval, rather than an input about its group.

```lean
freeGroupEquivActual_canonical_based_loop sign k :
  freeGroupEquivActual sign (FreeGroup.of k) =
    FundamentalGroup.fromPath ⟦canonicalActualBasedLoop sign k⟧
```

`canonicalActualBasedLoop` is exactly the connector to the previously constructed actual `FiniteKinkCoreCircles.circleMap sign k`, then that circle's positive unit-speed loop, then the reversed connector. `actualPositiveConnector` is an actual path derived from the finite-cover construction. Its choice fixes a particular based free basis; the circle, its complete parameter, and its direction are prescribed independently. It is not a zero-framing or preferred-framing assertion.

`actual_circle_factorization` is equality of entire continuous circle maps under the inverse actual homotopy equivalence. `actual_positive_middle_arc` identifies their middle arc with `FiniteKinkCoreCircles.loopPath sign k t` for every `t`. The actual source parameter is `4*k - 1 + 2*t`: true/left endpoint to false/right endpoint. The based equality is not inferred from free homotopy.

## Construction

- `FinitePinchedRecursion.lean` (24 public declarations) derives path-connectedness of both actual cover sides from the proved side homotopies and source paths. The genuine connector paths have their actual endpoints fixed. `splitEquiv` applies qinz's actual two-open van Kampen theorem; `freeGroupEquivPinched` recursively combines it with the explicit free-group successor equivalence. The final whole-space group equivalence is transported through the proved actual core/interval homotopy type. No rank, fundamental-group equivalence, generator, or homotopy conclusion is a premise of the final theorem.
- `FinitePinchedGenerators.lean` (19) proves the two factor formulas, including the unit circle's index-one identification. It constructs actual recursive based loops and proves the image of every free letter in their based path classes. All connector-circle-connector and basepoint-change operations are retained.
- `FinitePositiveGenerators.lean` (23) proves that the prefix map preserves the entire positive circle segment, not just its endpoints. Actual map naturality and path-class associativity produce connectors to the prescribed positive circles by finite induction. It then identifies the entire circles and all middle-arc parameters with the actual finite-kink core circles and proves the direct canonical based-loop formula above.

The only helper parameter `e` in `recursionStep`/its factor formulas is the previous induction step. The final recursive construction supplies it from `freeGroupEquivPinched n`; it is not an input to `freeGroupEquivActual`.

## Dependencies and verification

The raw four-file intermediate geometry/algebra chain is kept intact. Its independently checked count is **108** public declarations; the earlier author record of 106 omitted two leading-space public theorems. This batch uses the peer's fresh objects and verifies its PASS record and all four proof-source hashes. It does not modify that old frozen manifest.

The only additional raw source is `research/finite_kink_tube_generators/FiniteKinkCoreCircles.lean` (15 declarations), frozen SHA `5092dfd8a118dc92c1dacbf0f4eb59cdf5498eda64a9275150485a1a947305a3`. This author gate also freshly compiles that complete dependency into its own objects and queries all 15 declarations. Do not mix raw imports with future canonical promotions of the same declarations.

Final author gate in `evidence/verification.json`:

- Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
- All 3 complete new sources and the actual-circle dependency freshly compiled with empty diagnostics and zero warnings.
- All **66 new public declarations** plus all **15 dependency public declarations** queried separately. The scanner permits leading whitespace and includes named instances.
- Axiom union only `propext`, `Classical.choice`, `Quot.sound`; forbidden tokens 0.
- 4,317 recursively resolved source/configuration hashes unchanged; no unresolved imports. Exact source hashes are in `source-freeze.json`.

Run `python3 research/finite_kink_fundamental_group_recursion/verify.py` from the project root. It uses the bundled official toolchain, the stable Lake dependency environment, and the independent four-source peer objects. Full queries are `evidence/AxiomAudit.lean` and `evidence/DependencyAxiomAudit.lean`. Logs and source inventories are retained. Independent review of this new three-source batch is a separate gate.

This result concerns actual finite-kink blocks and their fundamental groups. It does not prove general branched-tower framed attachments, Casson-handle relative standardness, or the benchmark's final homeomorphism.
