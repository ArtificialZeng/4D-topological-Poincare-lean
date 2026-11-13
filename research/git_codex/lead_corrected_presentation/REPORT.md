# LEAD-CX-ROW7-ADAPTERS report

2026-11-13. Bounded corrected topological adapters, authored under Claude's lead.

| Item | Status | Evidence |
|---|---|---|
| Plan and frozen revision-3 alignment | DONE | PLAN.md |
| Target freeze before proof | DONE | CorrectedPresentationTarget-001, exit 0, TARGET_FREEZE.sha256 |
| Actual region sequence and indexing | DONE | CorrectedRegions-001, exit 0 |
| Quotient/end comparison | DONE | CorrectedQuotient-001, exit 0 |
| Corrected union and root adapters | DONE | CorrectedCarrier-001, exit 0 |
| Throwing audit | DONE | AuditCorrectedPresentation-001, exit 0, 107 owned declarations |

The public proof entry point is `CorrectedCarrier`. The four terminal theorems in namespace `Poincare4D.CorrectedPresentation` have exactly these frozen types.

```lean
topologicalDataTarget_holds : topologicalDataTarget
quotientEndsTarget_holds : quotientEndsTarget
correctedUnionTarget_holds : correctedUnionTarget
rootMarkTarget_holds : rootMarkTarget
```

These four statements are unconditional for every original LevelTree T. Their witnesses are the actual corrected regions, original corrected block-union homeomorphism, and the original branch/end data transported through an identity-on-handle quotient comparison.

## Relation to the corrected source contract

Revision 3 was frozen when this task began. Its `CorrectedStageR3.Handle` is `ArbitraryTree.RootHandle`; `PlacementGeometryR3.FullHandle` is definitionally the same compact root handle. Its stages are unions of actual corrected nodeBlock images. Every carrier in this delivery uses these types or the existing InfiniteCorrected.BlockUnion and Complement.

Revision-3 `SBDefiningData.region n v` is indexed by Vertex T (n+1). `definingRegion T n v` is exactly `ArbitraryTree.region T (n+1) v`. `topologicalData T` retains the existing compactness, nonemptiness, disjointness and subset-nesting witnesses and the original nodeBlock/child-cap layer cover. `root_region`, `limitSet_eq` and `relation_iff` prove that deleting the all-handle root level preserves the literal limit and decomposition relation.

| Contract field or interface | Supplied topological result |
|---|---|
| SBDefiningData.region | Exact shifted actual region sequence |
| SBDefiningData.compact, nonempty, disjoint | Existing actualRegions witnesses at the same shifted indices |
| SBDefiningData.nested | Explicit topological projection with set inclusion |
| Region layer cover | Exact original nodeBlock and successor-cap cover |
| SBDefiningData.limitSet, relation, K, q | Same defining formulas and point-preserving quotient comparison |
| Quotient end set | Homeomorphism from the original branch space, whole branch fibres and connected-component equation |
| Finite defining-region control | Each open neighbourhood of an end contains the image of a region along that branch |
| Corrected infinite union | Same existing InfiniteCorrected.homeomorph, all block points and full closed root parameters retained |
| Root mark | Limit exclusion, quotient injectivity and pointwise equality with every revision-3 finite rootMark |

The accepted all-node spines supply the exact same BlockSpine witnesses on the original blocks, recorded by `accepted_block_witness`. Revision-3 edge maps use explicit corrected attachments. Their corrected-spine edge realization is a separate field-level obligation from the revision-2 raw edge equations.

## Quotient and end witnesses

`quotientComparison T` is a homeomorphism from `(actualRegions T).Space` to the frozen `Compactification T = Quot (relation T)`. `quotientComparison_apply` states that it sends every original quotient point to `quotientMap T x`. It is constructed by quotienting the identity in both directions under `relation_iff`.

`endHomeomorph T` is the original `(actualRegions T).endHomeomorph` followed by restriction of that same quotient comparison to the end set. `quotient_branch_fibre` identifies the entire preimage of each quotient end with the original branch intersection. `branch_fibre_component` identifies it with the connected component of the literal shifted limit. `quotient_region_basis` transports the existing open-neighbourhood containment result, shrinking from level n to level n+1 to match the source indexing.

`correctedUnionTarget_holds` explicitly chooses `ArbitraryTree.InfiniteCorrected.homeomorph T`, including an equality field fixing that witness. The pointwise block and root equations consume `homeomorph_block` and `homeomorph_root_outer`.

`retainedQuotientMap T` is the existing corrected homeomorphism followed by quotientMap. It is continuous and injective. `retainedQuotientMap_range` proves that its image is exactly the complement of the quotient end set. `retainedQuotientMap_block` and `retainedQuotientMap_root` preserve every original block point and full root normal parameter.

For a future full `D : PlacementContractR3.SBDefiningData T`, `definingDataQuotientComparison D hregion` compares D.K to this compactification. It explicitly requires `hregion : D.region = definingRegion T`. Its q and closedAttaching equations are proved with that premise retained. `definingData_limitSet_eq` and `definingData_relation_eq` retain the same premise. These are conditional adapters, while the four frozen topological targets above are proved unconditionally.

## Open geometric fields

The frozen `SBDefiningData.nested` asks for containment in the parent's relative interior. The delivered TopologicalDefiningData.nested supplies set inclusion. Strict interior nesting, the geometric slice field, finiteModel with finite_coherent and its finite_root equation, smoothStage, exteriorCharts, exteriorManifold, finite_forward and finite_inverse require their geometric producers. The retained atlas and its finite-chart agreement also require that later realization.

The root equation here identifies the actual finite rootMark in RootHandle. The full finiteModel exterior comparison retains its separate obligations. The finite-region containment theorem here preserves the existing open-neighbourhood statement. Genuine ambient quotient-neighbourhood claims requiring strict nesting retain that hypothesis in the library.

The full smooth source presentation, source placement, controlled reembedding/Theorem 5.1 and the original `poincare_4d_topological` remain open. Independent acceptance of this new delivery remains with the lead.

## Dependency reuse

The prepared environment resolves the promoted module names `ActualTreeRegions`, `NestedDecomposition`, `ComponentFibers`, `QuotientEnds` and `InfiniteCorrectedBlockQuotient` under `Poincare4D.Freedman.Casson.TreeRealization`. Probe 002 confirmed all requested APIs, including accepted blockSpine and finite/all-node spine producers.

The prepared LEAN_PATH omitted the newly frozen revision-3 modules. Two verified official objects were reused in this scope's objects directory. `CorrectedStageR3` is bound to its external receipt 001 and source hash `82fb28ad8c600690669ced0cbb2470f0d87300e2de49f998b423356d518819cf`. `PlacementGeometryR3` is bound to receipt 002 and source hash `850179ad1ad5e453447f48c7deb6e1dbe425a23952f2697801313daffb856f09`. DEPENDENCIES.json records source, object and receipt hashes and both external and scoped paths. Final verification matched every recorded digest. These two imported modules remain externally authored dependencies.

Execution used the prepared local build and probe runners. All writes stayed inside lead_corrected_presentation. The environment and runner hashes in every official receipt match the current prepared files.

## Official builds

Each delivered module was probed, then officially compiled before the next module began. All commands were `python3 environment/build.py <Module>` from this scope. The frozen target source SHA-256 is `e6bf9874e781cb221ec4d594d2400d4906f8cd4329c5995e6eb34098f68beaf9`. TARGET_FREEZE.sha256 was written after its official build and before the first proof implementation.

All five official builds exited 0. All current sources match their snapshots and receipts, and the log, object and environment hashes verify. The five Lean source modules contain 469 lines.

| Module | Receipt | Exit | Lines |
|---|---|---|---|
| `AuditCorrectedPresentation` | `build/AuditCorrectedPresentation-001.json` | 0 | 96 |
| `CorrectedCarrier` | `build/CorrectedCarrier-001.json` | 0 | 119 |
| `CorrectedPresentationTarget` | `build/CorrectedPresentationTarget-001.json` | 0 | 76 |
| `CorrectedQuotient` | `build/CorrectedQuotient-001.json` | 0 | 102 |
| `CorrectedRegions` | `build/CorrectedRegions-001.json` | 0 | 76 |

All runs completed within the supplied Lean 4.35.0 watchdog limits of 240 seconds and 8 GiB per module. The maximum official peak RSS was 4374560 KiB.

## Audit and attempts

The official audit printed `CORRECTED_PRESENTATION_ALL_OWNED_COUNT 107` and `CORRECTED_PRESENTATION_EXACT_TYPE_STD3_PASS`, followed by the four terminal theorem names. It throws on missing or changed module provenance, a wrong frozen target type, a disallowed owned declaration, nonstandard axioms, or a missing actual supplier in the owned dependency chain. Private and generated declarations in the four mathematical modules are included.

The audit checks the actual regions, nesting, layer cover, quotient fibre/component/end/basis results, original corrected homeomorphism and its block/root equations, root limit exclusion, root quotient injectivity, and accepted all-node BlockSpine witness comparison. Each terminal theorem has exactly `[propext, Classical.choice, Quot.sound]` as its transitive axioms. Probe 013 verifies that the audit module itself contributes zero persistent constants and prints `AUDIT_MODULE_SAFE_STD3_PASS`, exit 0.

Failed official builds total 0. Failed probes total 4, one each for the target, region, quotient and carrier modules. They were corrected through explicit subtype projections, root-region membership normalization, removal of a redundant solved-goal tactic, and unfolding the retained map in its equality. All failed source snapshots and logs are preserved. The final source of each module has its official passing receipt.

The probe archive contains thirteen runs, nine passed and four failed, including the lead's prepared Imp run 001. This execution accounts for twelve probes, eight passed and four failed.

| Probe module | Passed | Failed |
|---|---|---|
| `Imp` | 1 | 0 |
| `Checks` | 2 | 0 |
| `CorrectedPresentationTarget` | 1 | 1 |
| `CorrectedRegions` | 1 | 1 |
| `CorrectedQuotient` | 1 | 1 |
| `CorrectedCarrier` | 1 | 1 |
| `AuditCorrectedPresentation` | 1 | 0 |
| `InspectAudit` | 1 | 0 |

## Integrity and handoff

HANDOFF.md records status, official receipts with exit codes, failures and scoped SHA-256 hashes after each completed item. FILES.sha256 additionally hashes HANDOFF.md and excludes itself to avoid self-reference. It covers all other scoped regular files, including the dependency objects and every archived probe. Verify from this scope with `shasum -a 256 -c FILES.sha256`.
