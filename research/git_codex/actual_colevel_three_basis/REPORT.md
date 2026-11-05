# Actual ALL-strata degree-three colevel basis — complete

Task `CX-COLEVEL-THREE-BASIS-20261105` supplies the entire unchanged frozen `colevelThreeBasisTarget`. For the SAME original `JointFamily F`, `JointRoundings A`, actual `a : A.cut.adjunction ≃ₜ upperCarrier F A` and continuous `g`, the literal `colevelThreeBasisMap F A a` is bijective onto integral relative H3 of `transportedLowerCut F A a`. The basis index is ALL `j : Index F c` of actual Morse degree three, including interior, bottom and top, arbitrary mixed degrees and the empty index. No n3 isomorphism, successful excision/basis, primitive class, Nonempty, all-degree3 or no-boundary hypothesis is added.

```lean
import ColevelThreeBasisMain

Poincare4D.ActualColevelThreeBasis.actual_colevel_three_basis
  : Poincare4D.ActualColevelThreeBasis.colevelThreeBasisTarget
```

`actual_colevel_three_basis_literal` writes the entire frozen universal interface explicitly, ending in bijectivity of the actual named map; there is no hidden named output property left to expand. Root can use the exact final environment as an inherited parent. No supplement or provider path was appended in this scope.

## Exact class, maps and proof

The fixed source is literally the existing `Poincare4D.ActualOriginalHandleBoundary.coreFundamentalClass` from `SourceDiskClass`. No source generator is redefined, chosen by the wanted output, reconstructed or reproved. The existing `coreFundamentalClass_primitive` supplies its true primitivity. The existing `coreFundamentalClass_boundary` retains its actual connecting-map normalization to `coreBoundaryClass`, and is separately checked as an explicit audit root. The report does not mislabel that standalone boundary theorem as a direct dependency of the basis-bijection proof.

`allCellCore3` retains the actual original negative-dimension equality cast. Its point formula is `(e q,0)` for interior and `((e q,0),0)` for BOTH physical boundary strata: positive vectors and original physical inward coordinates are literally zero. `allUpperCore3` is SAME `a` after the actual original `cellCopy` after this core. `colevelThreeBasisMap` is exactly `Finsupp.linearCombination ℤ` of the true integral relative-H3 pair maps of those cores applied to the existing source class. It is not an abstract favorable isomorphism or a basis selected by output.

1. `ColevelThreeLocalPair` reuses the existing all-degree `handleCore_relative_bijective` and `halfHandleCore_relative_bijective`; the positive-disk and physical-time contractions and pair homotopy equivalences are reused unchanged. Equality elimination specializes the true core map to degree three. It proves bijectivity of the exact frozen `allCellCore3` relative map for all three actual branches.
2. Off degree three, the module reuses `diskValue_relative_bijective k 3`. Dimensions 0, 1 and 2 use the existing local-homology vanishing above finrank; larger off-three dimensions use actual Euclidean local vanishing. Thus every off-three local relative H3 is subsingleton, without dropping any cell or assuming an empty/nonempty exception.
3. `ColevelThreeCoordinates` composes the true local core pair map with the existing source primitive class. It reuses the already proved generic finite mixed-family coordinate algebra from the C2 scope, with predicate `cellDegree=3`; all off-degree components are actually zero. The finite coordinate map is bijective including empty families. Its exact single-self and single-other values are proved.
4. `ColevelThreeCellExcision` defines `allDegreeCellSum T n` as the literal finite sum of the original relative pair inclusion maps in degree `n`. It generalizes the immutable R1 n2 inclusion-sum/base-expansion/assembly proof to arbitrary `n`, using the existing actual generic R1 helpers. The published R1 raw remains n2 and unchanged; its n2 conclusion is NOT used as a fake n3 result. The new `allDegreeCellSum_bijective T hg n` is genuinely proved internally from the actual local/global collars, exact lower-neighborhood pullback, fixed-lower homotopy, actual open disjoint cell images, true relative comparisons and disjoint open excision. No successful n3 map/collar/iso appears as an input.
5. `ColevelThreeAssembly` uses the genuine pair-homeomorphism map of SAME `a` in degree three, with the real inverse pair map. It composes that map after the true n3 cell inclusion sum and the true mixed coordinates. On single generators, the original `integralRelativeHomologyMap_comp` proves exact equality with the frozen actual upper-core class. Finsupp homomorphism extensionality proves `colevelThreeAssembly_eq_basis`, equality with the ENTIRE literal frozen Finsupp map. Actual n3 excision is supplied internally to prove the full bijection.
6. Core and Main supply the complete frozen target and its full literal with every original parameter and geometric assumption retained.

This is the actual transported original lower pair under SAME `a`; no identification with a larger entire literal sublevel is asserted.

## Actual official checks

Seven mathematical modules and one gate module are accepted, all with zero warnings and matching actual successful source/object receipts, immutable source snapshots, compiler logs, exact environment snapshots and unchanged official driver hash.

| Module | Selected actual receipt | Source SHA-256 |
|---|---|---|
| `ColevelThreeBasisTarget` | `ColevelThreeBasisTarget-001` | `34ebdd3d86a69acbd82deed3da39bc4cbde926b412d35373fb6d769a758c7285` |
| `ColevelThreeLocalPair` | `ColevelThreeLocalPair-001` | `8393700e04445ca01ddddf60ad7a02a2ba77cecf6f6dcf01b7233b00e0c5efc5` |
| `ColevelThreeCellExcision` | `ColevelThreeCellExcision-001` | `3b7b199940d391c32d34748461d58a86dc6f268d0358af2e75703f00b4687c20` |
| `ColevelThreeCoordinates` | `ColevelThreeCoordinates-001` | `c0e4ae2a08225fd4d37f52443216797085b720c873710aa04cb0f73bc73e0a74` |
| `ColevelThreeAssembly` | `ColevelThreeAssembly-002` | `2d9e1c53d0a6f5eb5eb0f5dc3dc807357ba39566674d58afb34ecd89b62ec007` |
| `ColevelThreeBasisCore` | `ColevelThreeBasisCore-001` | `b72bab6b12b4dc7dffdc1d74d087da4ec648d15065eb48a06714a9f0e85767ec` |
| `ColevelThreeBasisMain` | `ColevelThreeBasisMain-001` | `0faa1fd9d23a7a922c76b92546861436f6cb2097981c9750c1acd7f4f35fa0ff` |
| `AuditColevelThreeBasis` | `AuditColevelThreeBasis-001` | `5515d3c1a06e892a18cbd09dde855e3725fae6009823df32f67aa1e4847f8fab` |

Main001 source is `0faa1fd9d23a7a922c76b92546861436f6cb2097981c9750c1acd7f4f35fa0ff`, object `bc819a8e6023b22f3b4503d94a8636446024c0cf1614dee35c757e77f7a141af`, receipt SHA `2ac07a029b7ab3acc4e84f79de25d66ab9059da0a9e4a6fe821b3f2b3c1bedd1`. Final Audit source is `5515d3c1a06e892a18cbd09dde855e3725fae6009823df32f67aa1e4847f8fab`, object `73df7f14d363bf33f51685df4a3639ac8c713863f4ab843f32e9114a2a4f80f2`, receipt SHA `7e810eee015769ac40f70b72ece1facf9f346e654f21555999e47cdeecbbc8bd`.

The actual gate checks ALL 63 owned declarations, including 0 private and 21 generated declarations; actual supplier closure 48989; 38 concrete supplier requirements; one exact raw and one full literal. Allowed axioms are exactly `propext`, `Classical.choice`, `Quot.sound`. Own axioms, unsafe, partial and implemented-by replacements are rejected. The whole actual closure rejects unsafe/partial/nonstandard axioms and every mathematical implemented-by replacement. Only the inherited core-runtime names `Lean.Name.anonymous`, `Lean.Name.str`, `Nat.repr`, `List.attachWith`, `Array.foldlM` are permitted, and every actually encountered mapping is printed:

- `Lean.Name.anonymous` → `Lean.Name.anonymous._override`
- `Lean.Name.str` → `Lean.Name.str._override`
- `Nat.repr` → `Nat.reprFast`
- `List.attachWith` → `_private.Init.Data.List.Attach.0.List.attachWithImpl`
- `Array.foldlM` → `Array.foldlMUnsafe`

There are 9 actual compiler calls, 1 failed attempts and 0 watchdog hits, with 0 heartbeat-limited attempts. All historical receipts/logs/source snapshots remain. Assembly001 was an ordinary elaboration failure: `rw` already closed one exact single-generator goal, so the following redundant `rfl` reported no goals. Assembly002 removes that one redundant command and actually proves the full equality/bijection. No counter reset, failed provisional acceptance, sorry/admit/new axiom/unsafe substitute or hidden success is used.

## Exact environment and source provenance

Raw Target001 actually compiled before suppliers; Root then froze exact source `34ebdd3d86a69acbd82deed3da39bc4cbde926b412d35373fb6d769a758c7285` at `3721a984633fe2bd38b4716884152f481f7fe8ea`. Raw source and object remain unchanged throughout. The historical first checkpoint record is preserved and the subsequent Root freeze ACK is separately recorded. Task integration was Root-reported `acba2c956`; parent C2 publication was proof `49f75fb0b1ac8963646c83f5e90405ba5c5769b8` / source `3fde61571e9918d04f914259280bac0a1bc450df`. R1 and local R2 publication pins are retained in `environment/BASELINE.json`.

The environment is exact own2 + the COMPLETE verified C2 parent, including every inherited existing provider and supplement once, with no appended new provider. Parent SHA is `af268d7674b072c55707693c297a0b8d213cac9f0d41398d78e99c99df4f8d01`. Final environment SHA is `46b5289f531d6166973064c83760ade862ad21b93e23b26e5e36e22a46760cb9`. All actual own receipts use this same environment and official driver `cc8227c4866850cc34fb638246c831ed4f67434ffff170114c96ed60c1aca557`. Lean4.35, 240-second / 8-GiB live-RSS fail-closed / 8M-heartbeat protections, explicit aliases and old histories are unchanged. No parent/library/cache/global-alias mutation, Git operation, network or new model was used.

`environment/verify_source_bindings.py` passed. `VERIFICATION.json` SHA is `b0fa3bda302a8dc52547f7dececc33d2436e37beae79fdd3402d574fdc7361d5`; binder SHA is `031cf931da5ed4820d560d97b296d2282e1901c686f8338094b0383004efd8c2`. It checks all eight accepted sources/objects and every historical actual attempt, complete raw/literal source equality (whitespace only), exact all-three core/zero-coordinate/SAME-a/Finsupp hooks, reuse of the existing source generator, true internal n3 excision, actual selected source/object/receipt providers and inherited first aliases. SourceDiskClass actual source/object/002 receipt is pinned without rebuilding that old producer. Selected library primary sources and inherited first objects are independently pinned; no fresh whole-library compilation or unrecorded historical source/object identity is claimed. This gate/binder is computational source validation, not independent mathematical review of inherited R1/axis/choice/shell or other authors' proofs.

This closes exactly the genuine ALL-strata SAME-a integral H3 core basis. The actual original integer boundary matrix, incidence vanishing/unit results, prescribed framing zero, Whitney/DET/Casson/cancellation and the full original theorem are not supplied by this result. Mathematical bytes and objects are fixed; this exclusive writer is released to Root for publication and downstream use.
