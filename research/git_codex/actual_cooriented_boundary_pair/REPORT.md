# Actual cooriented boundary pair: exact-type repair and sealed proof

**The explicit original Hausdorff native-manifold V2 contract is proved and its exact-type gate passes.** Import `CoorientedBoundaryFinal` and use `Poincare4D.ActualCoorientedBoundaryPair.actualBoundaryCoorientedPairTargetV2_holds` or its fully expanded `exact_raw_cooriented_boundary_consumer_v2`.

This packet connects actual local cooriented endpoint-index cancellation to compatibility of the same whole Whitney boundary, and then to the already proved genuine integer extension criterion. It does **not** prove the integer vanishes, global/group-ring intersection cancellation, an embedded/framed Whitney disk, or DET.

## Exact cause of the failed old gate

The suspicion of a dropped `IsManifold` parameter was incorrect. The actual successful type probe `CoorientedBoundaryTypeProbe-002` prints:

- frozen V1 `actualBoundaryCoorientedPairTarget`: **17 binders**, with `TopologicalSpace`, `ChartedSpace`, and `IsManifold`, but **without `T2Space X`**;
- Core001 theorem and Consumer002: **18 binders**, with the additional `T2Space X` instance.

Lean omitted the unused section `T2Space` variable from the Prop definition, while the proof retained it through its suppliers. `AuditCoorientedBoundary-001` correctly rejected exact equality with the stronger no-T2 universal closure, after its earlier all12 axiom/safety scan. Its failure was not a successful gate, and is not relabeled as one.

The original target source, `TARGET_FREEZE.json`, Core001, Consumer002, and failed Audit001 are preserved unchanged. V1 source SHA-256 remains `0ac1173cbe709034d75d17d437d6625edab79e93d9521bb5091c82336adaac28`. **The universal V1 theorem without T2Space remains OPEN.** This repair neither claims V1 false nor claims to have removed that assumption. A proof without the unused global separation hypothesis would require a separate supplier-level argument; it is not silently inferred here.

## Faithful V2 freeze and proof

The original root-authored target/core/consumer source declared `[T2Space X]` alongside the native smooth-manifold assumptions. V2 explicitly universally quantifies over that same originally intended setting, so Lean cannot erase this binder from the raw proposition's telescope. Its body repeats the same geometric conclusion, on the same arbitrary A/E/W and original curves:

```text
(EndpointCompatibility E ↔ endpointDelta E 0 * endpointDelta E 1 < 0)
∧
(EndpointCompatibility E ↔
  actualCoorientedArcIndex ... gammaL 0 + actualCoorientedArcIndex ... gammaL 1 = 0).
```

No sign agreement, cancellation-success, desired section, successful frame, or zero-winding input is added to this equivalence. This is an explicitly documented signature-capture correction to the already authorized Hausdorff native contract, not a proof of the accidentally stronger old telescope.

`CoorientedBoundaryTargetV2-001` exited 0, and `TARGET_V2_FREEZE.json` was written before either the new final proof or final audit source existed. V2 source SHA-256 is `c309a9cd49c1b646301a682b01671129abe809d3186adb70a4f4adf5b5733983`. `CoorientedBoundaryFinal-001` then proved V2 and its full literal expanded consumer by the existing actual Core001 theorem. The original mathematical proof and downstream consumers were not rewritten.

## Actual geometric chain retained

The original Core001 first proves the scalar sign lemmas for genuine nonzero real determinants. It proves the actual whole-boundary near-corner sample times lie in the endpoint-continuity rooms, identifies `forwardNormalDeterminant` with the same `endpointDelta`, and transports signs to the actual intersections at times 0 and 1 through the accepted positive-product theorem. Hence the whole-boundary compatibility is equivalent to the literal endpoint determinant product being negative, not to an unconnected sign label.

The sphere coorientation supplier identifies the actual arc-reading determinant with this same endpoint determinant and establishes endpoint nonvanishing from the original transverse geometry. Thus the two true integer signs cancel exactly when the endpoint product is negative. The coorientation uses the actual first sphere's outward cross-normal orientation and the original second tube's ordered normal coordinates; no equality of arbitrary native chart orientation factors is assumed.

The unchanged consumers retain:

- `whole_frontier_integer_of_cooriented_pair`: from actual local indices cancelling at 0 and 1, produce a whole section theta and `WholeBoundaryIntegerData B e he theta` for the same B.beta and given e. There is no additional near-corner sign premise.
- `whole_frontier_integer_of_independent_arc_pair`: permit other regular smooth curves at those same intersection points, using the actual proved cooriented-index independence, rather than a declaration that native chart frames share orientation.
- `original_AD_cooriented_whole_boundary_integer`: start from original A and continuous D with the exact prescribed boundary, obtain the original rich collar and generic filling once, retain the same e/B and ten same-beta identities, and leave the genuine endpoint local-index cancellation as a visible conditional input. The output contains the genuine whole-frontier extension iff integer-zero criterion; it does not assert either side holds.

## Actual final gate and evidence

`AuditCoorientedBoundaryFinal-002` **actually exited 0**, with:

```text
EXACT_V2_TYPE ...actualBoundaryCoorientedPairTargetV2_holds
EXACT_V2_TYPE ...exact_raw_cooriented_boundary_consumer_v2
V1_NO_T2_UNIVERSAL_CLOSURE_NOT_DISCHARGED
COUNT 16
COORIENTED_BOUNDARY_V2_EXACT_RAW_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS
```

The gate scans all 16 declarations in five owned mathematical modules, including **2 internal/generated and 0 private** declarations. The diagnostic and final audit are checked declaration-free. All transitive axioms are limited to `propext`, `Classical.choice`, and `Quot.sound`; owned axioms, unsafe, partial, and implementedBy declarations are rejected. Both final proof types are checked for definitional equality with the full frozen explicit V2. The gate also checks that the historical V1 exact-type mismatch remains, preventing accidental acceptance of that stronger closure.

The seven currently selected successful module receipts have **zero warnings**, including the final audit. The bounded verifier checked all **12 preserved attempts: eight successes and four failures**, exact source-before/source-after/snapshot hashes, archived environments and compiler wrappers, logs, all selected current objects and first resolution, both freezes, chronology, and the literal expanded V2 type. Nine selected actual supplier source/object/success-receipt bindings are recorded in `SUPPLIER_PINS.json`; no dependency bank was rebuilt or scanned.

Official Lean 4.35.0 Release was queried and the executable hash is in `TOOLCHAIN.json`. Builds use the existing 240-second / 5-GiB sampled watchdog and 8,000,000-heartbeat guard. The maximum sampled RSS over the preserved attempts is 4,436,836,352 bytes. All evidence is source-bound; no failed gate is accepted on the strength of an earlier partial scan.

The four preserved failures are:

1. `CoorientedBoundaryConsumer-001`: original consumer repair history.
2. `AuditCoorientedBoundary-001`: genuine V1 telescope mismatch.
3. `CoorientedBoundaryTypeProbe-001`: diagnostic formatting attempted `ToMessageData BinderInfo`; repaired without changing mathematics.
4. `AuditCoorientedBoundaryFinal-001`: a logging command used `CommandElabM` inside `TermElabM`; replaced with `logInfo`, then the full final gate actually passed.

All original sources and failures remain in the packet. The build wrapper was extended only to allow the new scoped diagnostic/V2/final/audit module names; environment paths and guard limits were unchanged. Wrapper snapshots preserve both versions.

## Scope and remaining obligations

This is an authored proof/interface repair, not an independent peer review of the root's mathematics. Human full original-Freedman semantics are **NOT_REVIEWED**. The no-T2 V1 universal theorem remains unproved. Global oriented/group-ring cancellation, proving the actual integer obstruction zero, prescribed smooth framing extension, embedded/framed Whitney disk, DET, geometric cancellation, and the full original theorem remain separate obligations.

## Selected successful source and receipt pins

| Module | Accepted receipt | Source SHA-256 |
|---|---|---|
| AuditCoorientedBoundaryFinal | AuditCoorientedBoundaryFinal-002.json | `5e946a36b86d68990959f6edc5688d8c680c6152c83a1d036166fb2d6bf8e8d1` |
| CoorientedBoundaryConsumer | CoorientedBoundaryConsumer-002.json | `a1b0aff764338d5c09e4051a81b5c0cce32430fee72771e4872bf8876230cdd9` |
| CoorientedBoundaryCore | CoorientedBoundaryCore-001.json | `a4e3ab5b9348507a7b2d972a058054c5438f0a402e269a171cda2b583190c7ac` |
| CoorientedBoundaryFinal | CoorientedBoundaryFinal-001.json | `d489ae023845eb082e47f720391996381de2adc3b85b2dad8dcf8736beac5bdc` |
| CoorientedBoundaryTarget | CoorientedBoundaryTarget-002.json | `0ac1173cbe709034d75d17d437d6625edab79e93d9521bb5091c82336adaac28` |
| CoorientedBoundaryTargetV2 | CoorientedBoundaryTargetV2-001.json | `c309a9cd49c1b646301a682b01671129abe809d3186adb70a4f4adf5b5733983` |
| CoorientedBoundaryTypeProbe | CoorientedBoundaryTypeProbe-002.json | `50c54fd4bf0de1e3e8c23e381deecd4a4782b7a309cbe556e0b47b73f5efb7ff` |

Final audit receipt SHA-256: `0a675d8291a992340dca06b8ee3e73190b70bb9105e3527c451431d136a30ba8`; log SHA-256: `1977d0c633fb77e34173ad1813c269eccb1c1484a286639f9b676f3f9d6e2a7a`. Full object and snapshot pins are in `VERIFICATION.json`.
