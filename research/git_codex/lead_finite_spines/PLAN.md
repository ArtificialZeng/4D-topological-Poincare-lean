# LEAD-CX-FINITE-SPINES plan

2026-11-13. Claude leads. All external scopes are read-only. The task is the topological part of review revision 2, section 4, row 2.

## Frozen fields supplied

`PlacementGeometryR2.lean` defines `Poincare4D.PlacementContractR2.FiniteSpines`. This assembly supplies all three fields, `FiniteSpines.block`, `FiniteSpines.edge`, and `FiniteSpines.edge_eq`. Every block is the accepted `Poincare4D.BlockSpineInstances.blockSpine` with the same sign family. The finite record supplies the `GeometricTower.spines` field. `GeometricTower.framing`, `GeometricTower.smoothStage`, and `GeometricTower.visible_nonterminal` are separate obligations.

`Theorem51DecompositionR2.compatibleStageTarget` asks for `SmoothStage`, so it does not state this topological part.

## Statements to freeze

The new module `FiniteSpinesTarget` will define four Props in namespace `Poincare4D.FiniteSpinesAssembly`.

- `generatorPositiveTarget` asserts that every revision-1 `generatorCircle T d a z` belongs to the literal positive face of its actual parent block. It follows from revision-2 `FiniteSpines.edge` and `edge_eq`, by taking a finite stage of depth d+1.
- `finiteSpinesTarget` is `∀ (T : LevelTree) (m : ℕ), Nonempty (PlacementContractR2.FiniteSpines T m)`. Pointwise, its output is exactly the `GeometricTower.spines` field.
- `allNodeSpinesTarget` is `∀ T : LevelTree, Nonempty (PlacementContract.SpineData T)`. It follows from the family of finite records by taking each depth-d block and edge from the record of depth d+1. Conversely, restricting an all-node record supplies every finite record.
- `coherentSpinesTarget` asserts that every T has an all-node record D and finite records F at every depth, whose block and edge witnesses equal D's witnesses and whose revision-2 `connecting` and `lowerSpine` equal the corresponding revision-1 definitions. It follows from an all-node record by restriction, hence from the family of revision-2 fields.

The precise Lean text in `source/FiniteSpinesTarget.lean` will be officially compiled and hashed in `TARGET_FREEZE.sha256` before implementation starts. These Props retain the frozen revision-2 records and revision-1 maps. The implementation will additionally expose canonical producers, equalities to the accepted block witnesses, and endpoint equations for the existing connecting cylinders.

## Construction

1. Confirm the requested APIs with `#check`. Probe 002 has passed. Check the protected tube separation API as well.
2. Show that the entire finite generator tube lies in `boundarySet` and avoids the full corrected negative face. Use the actual common plumbing representatives, the translated corridor's strict outer-radius bound, closed-embedding injectivity and `range_correctedMark`. The protected tube in the existing supplier is retained. The direct finite-coordinate separation proves the needed literal negative-face assertion without identifying the old one-kink collar with a different finite collar.
3. Lift the entire tube to the positive-boundary subtype using `subset_closure` on `boundarySet \\ negativeFace`. Compose with the existing `torusCoordinates` and normal-zero section for arbitrary finite child sign count. The resulting generator map has exactly the frozen `generatorCircle` as its underlying map.
4. Build a single all-node `SpineData T`, using accepted blockSpine at each node and that lift at every edge. Restrict the same data to `FiniteSpines T m`. This covers zero-kink blocks, m=0 and arbitrary finite stages through the existing dependent types.
5. Prove the equations for `connecting` and `lowerSpine` by restriction, then prove the cylinder's free and core endpoint equations from the same accepted BlockSpine fields.
6. Audit the exact terminal theorem types against the frozen Props, all owned constants including private/generated declarations, three-standard-axiom dependencies and transitive consumption of the accepted blockSpine constant.

Each implementation module is officially compiled before its successor begins. HANDOFF.md is updated after every finished item.

## Expected revision-3 carryover

The result is stated entirely on revision-2 types. Revision-3 source definitions were still pending at this reading. The expected carryover consists of `FiniteSpines.block`, `edge`, `edge_eq` and the literal `connecting`/`lowerSpine` definitions, or their direct adapters if those names move. Any revision-3 smooth, rounded, carrier-comparison, retained-atlas or collar obligations require their own proofs.

The original Poincaré theorem and Theorem 5.1 remain open.
