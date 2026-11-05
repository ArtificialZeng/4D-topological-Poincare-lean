# Actual ALL-strata colevel cell-pair excision — complete

Task `CX-COLEVEL-CELL-PAIR-EXCISION-20261105` is supplied on the original frozen raw. The actual finite inclusion sum is bijective for every original `CutFamily F c ε` and continuous `g`, over the entire `Index F c` (interior, bottom and top), with arbitrary mixed degrees and the empty index included. No collar, lower-openness, excision success, basis, homology isomorphism or nonempty-index premise was added.

The public entry point is:

```lean
import ColevelCellPairMain

Poincare4D.ActualColevelCellPairExcision.actual_colevel_cell_sum
  : Poincare4D.ActualColevelCellPairExcision.colevelCellSumTarget
```

The alias `actual_colevel_cell_pair_excision`, complete raw literal `actual_colevel_cell_sum_literal`, and exact value theorem `actual_colevel_cell_sum_value` are also supplied. The target's entire original universal interface is written explicitly in the literal; there is no remaining named output property to expand. The value theorem identifies the output map with the sum of the genuine original pair maps, not merely an abstract isomorphism.

## Exact map and proof

`cellIntoAdjunction T j q` is literally `T.cellCopy ⟨j,q⟩`, with its actual continuous quotient inclusion. Its negative face maps to `range T.lowerCopy` by `adjunction_coherence T.inclusion T.attaching`. `colevelCellSum T` is the genuine sum of these integral relative-H₂ maps; it was defined before any isomorphism was constructed. Raw source remains byte-for-byte `73724ef49711b5be635ee9bc9f876c176b82928208a2c312695c996403d3dd7b`; Raw004 object remains `e364a2185cdfc7fdf8febed3c876e2c70357d6d32b9c920d58607e9b3ed5c1b6`, frozen by Root commit `722b8464b9de4ceb427970310e535179655058f0`.

Let `X=T.adjunction`, `L=range T.lowerCopy`, `S=lowerNeighborhood T`, and `Uⱼ` be the actual image of the cell interior (the complement of its entire negative face). The proof constructs the commuting square

```text
Πⱼ H₂(cellⱼ, faceⱼ)  --actual local transfers-->  Πⱼ H₂(Uⱼ, Uⱼ∩S)
         | literal colevelCellSum                         | actual inclusion sum
         v                                                v
       H₂(X,L)                 --identity pair map-->    H₂(X,S).
```

All maps on the top, right and bottom are proved bijective, and the square is proved with the original `integralRelativeHomologyMap_comp`. This proves the original left map bijective.

- `ColevelFiniteSigmaPair` supplies a genuine all-degree finite sigma-pair decomposition, the exact inclusion-sum formula, actual inverse component maps, and both inverse identities. It uses the existing relative sigma coproduct isomorphism and its inclusion law. The integral scalar bridge is the actual additive-to-ℤ-linear construction via `map_intCast_smul`.
- `ColevelFiniteDisjointExcision` supplies the exact finite sum for disjoint open components covering the ambient space together with an open base. It consumes the real existing `disjointRelativeHomologyIso` and its original inclusion-cofan law. Its cover hypotheses are generic helper hypotheses; the final Core produces them on the same original adjunction.
- `ColevelBaseHomotopy` and `ColevelCellPairComparison` construct the actual inclusion homotopy equivalence from a fixed-base deformation, then use original absolute/subspace comparison to prove the identity ambient pair map bijective. The local face-to-collar map uses Root's real all-strata collar supplier; local interior excision uses `integralRelativeOpenExcisionIso` for the actual collar and actual face complement.
- `ColevelCellInteriors` proves quotient-preimage formulas, actual openness and pairwise disjointness of the images, and that the original lower copy together with those images covers the entire adjunction. The component homeomorphism uses the actual `T.unionHomeomorph hg` and the literal cell inclusion embedding. No openness of the lower copy is assumed.
- `ColevelInclusionDiagram` and `ColevelComponentPairMaps` prove the literal finite-sum base-expansion diagram and local naturality squares. A local transfer is exactly face-to-collar, inverse of the proved actual local open-excision map, then the real component homeomorphism. It is not an arbitrary selected map with a desired output.
- `ColevelCellPairCore` obtains Root's actual global `lowerNeighborhood` deformation internally. It supplies the open base, original lower containment, exact same-cell collar pullback and fixed-lower homotopy. It then applies genuine disjoint excision and the exact sum square. The empty index requires no separate nonempty witness.

The standalone finite-sigma bijection and component inverse identities are additional actual gate roots. The R1 proof uses the real disjoint-excision theorem; the report does not mislabel the standalone sigma wrapper as a direct R1 proof dependency.

## Actual compilation and gate

There are ten fixed mathematical modules and one final gate module. Each accepted current source/object has a matching actual successful official receipt, unchanged source snapshot, compiler log, exact environment snapshot and unchanged official driver hash. Every accepted current log has zero warnings.

| Module | Selected actual receipt | Source SHA-256 |
|---|---|---|
| `ColevelCellPairTarget` | `ColevelCellPairTarget-004` | `73724ef49711b5be635ee9bc9f876c176b82928208a2c312695c996403d3dd7b` |
| `ColevelFiniteSigmaPair` | `ColevelFiniteSigmaPair-003` | `0023da892bcaacd98dd1cad380ee9e2e635ced2089ddf552beb3636c2cd345b9` |
| `ColevelFiniteDisjointExcision` | `ColevelFiniteDisjointExcision-002` | `bb8196cf24ecb07002344c90db29e514c8acb32779f80633b17aacfb1ffde1aa` |
| `ColevelBaseHomotopy` | `ColevelBaseHomotopy-002` | `95000627d69b6f6ed27cdc7ed9f125ef446819bbe331773c4ed801646ccba225` |
| `ColevelCellPairComparison` | `ColevelCellPairComparison-004` | `9280fe6e801269b4d671b3f1ae9b996fc10144c654736803b44c3d45f2f37f1c` |
| `ColevelCellInteriors` | `ColevelCellInteriors-001` | `9bdd34faa72dc3e1fa27aa2d4915b31b38ab71f149950782808a2e6a1ab80a55` |
| `ColevelInclusionDiagram` | `ColevelInclusionDiagram-002` | `9067ced46718562b53757b3b51a36f88be0e692230edd22113580068931e40f8` |
| `ColevelComponentPairMaps` | `ColevelComponentPairMaps-007` | `7eb09e7a1d73f8f46f9ed479b4a1c085e8797fb30e28897775ca87eb205c5c1f` |
| `ColevelCellPairCore` | `ColevelCellPairCore-002` | `f9bc8d0d078b5d4c30323001a558950feb4a4cd8885a8398388f758cce35c132` |
| `ColevelCellPairMain` | `ColevelCellPairMain-001` | `8b397d80715fed8452bc172ae45ecdda9d40a3323d43435e078735f696dfc8ec` |
| `AuditColevelCellPair` | `AuditColevelCellPair-003` | `fd9f18f2637fd8fe0ad2e84974f435e6486f2b3f22887a1b3c8e8fad3a5299a0` |

Main001 source is `8b397d80715fed8452bc172ae45ecdda9d40a3323d43435e078735f696dfc8ec`, object `fc4ca4dc23ff24af75c17041c9333f09990a26257ae6f9a38d42fee2ee9be406`, receipt SHA `dbd5abcbbe9ec54544dc6dd1441bbe14213d9a18bb3f90bbef6ed83ae0dadd88`. Core002 source is `f9bc8d0d078b5d4c30323001a558950feb4a4cd8885a8398388f758cce35c132`, object `108fc4e9931077a0640c25075e2a1e308f647078fba19bfd817ba4cf733520e5`.

Final Audit003 is actual exit 0, source `fd9f18f2637fd8fe0ad2e84974f435e6486f2b3f22887a1b3c8e8fad3a5299a0`, object `dec4a0fa11d51f763a9ae25be9bd42e24c96e0abee0c434cfc25100543437a26`, receipt SHA `b33043888d688c74f93bcb24022d70bffa4c7e449b652a6c6695df135338d408`. It checks ALL 124 owned declarations, including 11 private and 58 generated declarations; actual supplier closure 40151; 30 concrete supplier requirements; one exact frozen raw and one full literal. Allowed axioms are exactly `propext`, `Classical.choice`, `Quot.sound`.

All owned declarations reject new axioms, unsafe, partial and implemented-by substitutions. The entire actual closure rejects unsafe, partial and nonstandard axioms, and rejects all implemented-by substitutions except the exact inherited runtime whitelist `Lean.Name.anonymous`, `Lean.Name.str`, `Nat.repr`, `List.attachWith`, `Array.foldlM`. Audit003 prints each actual exception mapping. Actual exceptions are:

- `Lean.Name.anonymous` → `Lean.Name.anonymous._override`
- `Lean.Name.str` → `Lean.Name.str._override`
- `Nat.repr` → `Nat.reprFast`
- `List.attachWith` → `_private.Init.Data.List.Attach.0.List.attachWithImpl`

`Array.foldlM` is permitted by the inherited whitelist but is not encountered in this actual closure. The gate does not whitelist mathematical providers.

## Environment and source binding

`environment/verify_receipts.py` passed. `VERIFICATION.json` SHA is `2b5c06ca9270695ed70fd094f4df95aca4abefe8dab70eefc7e80a104a708fbd`; binder SHA is `b0b3149817d6eb32244158566bc40085223a28ee6e1b43a733ef04c6c938d01a`. It binds all eleven accepted modules and every historical attempt, exact full raw/literal source (whitespace only), literal cell-copy/coherence/sum hooks, actual Root collar sources/objects/receipts, selected existing library providers and compatibility aliases. It is computational/source validation, not an independent mathematical source-semantics review.

The full original parent environment is unchanged: parent SHA `0d617e9c21e8d5f898d4f4f774cd180fc0db681944c1eab7de68d21ced2207cf`, 1431 paths. The raw environment is strict own2 + complete parent (1433 paths). Root explicitly authorized two append-only provider pairs after the complete prior prefix: `actual_all_strata_cell_face_collar/{objects,source}`, then `actual_colevel_lower_collar/{objects,source}`, giving 1435 then 1437 paths. No inherited supplement was appended twice and no previous first provider was shadowed. Exact manifest records prove prior absence and pin all four local-collar and all seven global-collar mathematical sources, objects and successful receipts.

Final environment SHA is `34bae208d3afe86d78560e55c88b19dcc67fe14b3741a1087933591f2951ac3b`. Raw004 and earlier successful suppliers retain their original immutable environment snapshots; no final-environment rebuild of those objects is claimed. The three exact environment versions and their complete path lineage are verified in `VERIFICATION.json`. The official driver remains `cc8227c4866850cc34fb638246c831ed4f67434ffff170114c96ed60c1aca557` and retains 240 s, 8 GiB live-RSS fail-closed monitoring and the outer 8M heartbeat limit. Local diagnostic lower heartbeat caps in the final component helper do not raise or disable those protections.

Current primary library sources and actual inherited first objects are independently pinned. Existing `Relative.Coproduct`, `Relative.DisjointExcision` and `Relative.Map` were already present in the earliest actual DG namespace forest. No library/cache rebuild or new historical source/object-equivalence claim is made. No Git, network, model, shared-source, parent-environment, alias or cache mutation was performed. Root manages final Git publication; Root-reported parent/raw provenance is recorded without inventing a local Git verification.

## Preserved history and boundary

All 31 official compiler receipts remain, including 18 failed attempts. Four watchdog terminations are retained (Comparison002/003 and Component003/004, each TIME_LIMIT 240 s). Two failed component diagnostic builds also hit lower local heartbeat limits, producing three diagnostic messages; those are recorded separately from the four watchdog hits. Six old warning messages remain in historical logs; every accepted current module has zero warnings.

Concrete repairs retained in history include ℤ-module scalar-instance bridges, omitted proof-only section variables, missing homotopy notation scope, dependent pair-map rewriting, and a final beta-redex in the injectivity rewrite. The formerly stalled generic equality of bundled linear maps was replaced by an explicitly typed pointwise pair-map equality; Component007, Core002 and Main001 are actual successful proofs. Audit001 rejected inherited Lean runtime metadata; Audit002 was a successful provisional gate with an insufficiently strict implementation check and is not accepted. Audit003 restores the exact five-name inherited runtime whitelist with mathematical implementation replacement rejected. No failed or provisional attempt is hidden, reset or accepted as final.

This closes exactly R1, the actual ALL-strata colevel cell-pair inclusion-sum relative-H₂ bijection. Full basis assembly, a normalized matrix, orientation/unit assertions, Whitney/DET/Casson/cancellation and the original theorem are not proved by this scope. No independent acceptance of inherited own axis/choice/shell producers is claimed. All current mathematical bytes are fixed; the scope is released to Root for publication and downstream use.
