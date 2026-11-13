# LEAD-CX-FINITE-SPINES report

2026-11-13. Author-compiled topological revision-2 assembly under Claude's leadership.

## Status

| Item | Status | Evidence |
|---|---|---|
| Plan and field identification | DONE | PLAN.md |
| Target freeze before proof | DONE | FiniteSpinesTarget-001, exit 0, TARGET_FREEZE.sha256 |
| Restriction and field implication lemmas | DONE | SpineRestrictions-001, exit 0 |
| Arbitrary finite-family generator lifting | DONE | GeneratorPositive-001, exit 0 |
| Canonical finite and all-node assembly | DONE | FiniteSpinesInstances-001, exit 0 |
| Throwing exact-type and safety audit | DONE | AuditFiniteSpines-001, exit 0 |
| Receipt and integrity verification | DONE | All official source, snapshot, log, object and environment hashes match |

## Exact delivered statements

All names below are in namespace `Poincare4D.FiniteSpinesAssembly`. The four terminal theorems have exactly their named frozen Props as their types.

```lean
generatorPositiveTarget_holds : generatorPositiveTarget
finiteSpinesTarget_holds : finiteSpinesTarget
allNodeSpinesTarget_holds : allNodeSpinesTarget
coherentSpinesTarget_holds : coherentSpinesTarget
```

The unconditional canonical producers are

```lean
allNodeSpines (T : FiniteBranchingPlumbingTower.LevelTree) :
  PlacementContract.SpineData T

finiteSpines (T : FiniteBranchingPlumbingTower.LevelTree) (m : ℕ) :
  PlacementContractR2.FiniteSpines T m
```

`positiveTube s k` lifts the entire actual generator solid torus into `PlacementContract.PositiveBoundary s` for every finite sign family. `generatorEdgeFor s k q` keeps the original outer-circle parametrization for every finite child kink count q. `generatorEdge T d a` has exactly `PlacementContract.generatorCircle T d a` as its underlying map.

`allNodeSpines_block` and `finiteSpines_block` prove pointwise equality to the accepted `BlockSpineInstances.blockSpine` witnesses. `finite_connecting_eq` and `finite_lowerSpine_eq` identify the revision-2 finite definitions with the original definitions evaluated on the same all-node data. `connecting_one`, `connecting_zero` and `connecting_zero_mem_core` identify the free endpoint with the actual generator circle and the zero endpoint with the actual core value of that same collapse.

The proofs quantify over arbitrary LevelTree and every finite stage m. Zero kink counts and m=0 are included by the original dependent types.

## Relation to revision 2

All three fields `PlacementContractR2.FiniteSpines.block`, `edge`, and `edge_eq` are supplied. This fills the topological `GeometricTower.spines` field for any supplied geometric input. `finiteSpines_of_geometricTower` is the explicit pointwise field projection. `generatorPositive_of_finiteSpines`, `allNodeSpines_of_finiteSpines` and `coherentSpines_of_finiteSpines` formally verify that the newly frozen statements are consequences of the family of these existing fields. These implication lemmas have their displayed finite-record input. The terminal theorems construct that data unconditionally.

`restrictSpines D m` keeps D's exact block and edge witnesses. Its `connecting` and `lowerSpine` equations are definitional equalities, so the connecting cylinders and their stage inclusions remain the frozen maps, including `PlacementContract.blockIn`.

## Geometry used

The prepared API checks confirm the accepted blockSpine, revision-2 FiniteSpines/connecting/lowerSpine, revision-1 generatorCircle/blockIn, tube_mem_boundary, the protected tube separation theorem, and the accepted positive-face/corner facts.

The geometric proof uses the actual common adjunction representatives. Local representatives avoid the negative face by the accepted literal local/outer separation. Translated outside corridor representatives have base norm strictly below the finite block's outerRadius, and therefore avoid the whole negative face by `BlockSpineConstruction.negative_outside`. That predicate already retains the entire corrected marking through its proved range equality. `tube_mem_boundary` then puts each full tube in `boundarySet \ negativeFace`, and `subset_closure` puts it in the literal positive face.

This directly proves the required finite negative-face separation in original coordinates. The existing protected tube and its chosen radii are used unchanged through `FiniteKinkGeneratorTubes.tube`.

## Freeze and official builds

The exact target file SHA-256 is `8ee0ddeff545c0f82c01a675a9a1a379700db5ce993fd2162517ca06e82fd258`. TARGET_FREEZE.sha256 was written after its successful official build and before the first proof module. Its entry still verifies.

All commands were `python3 environment/build.py <Module>`, from this scope, after a passing probe of the same module. Every official build exited 0. Each completed module was officially compiled before implementation of the next module. Every receipt remains source-bound to the current file, archived source, object, build log and prepared environment. The five delivered Lean modules contain 350 lines in total.

| Module | Receipt | Exit | Lines |
|---|---|---|---|
| `AuditFiniteSpines` | `build/AuditFiniteSpines-001.json` | 0 | 93 |
| `FiniteSpinesInstances` | `build/FiniteSpinesInstances-001.json` | 0 | 80 |
| `FiniteSpinesTarget` | `build/FiniteSpinesTarget-001.json` | 0 | 32 |
| `GeneratorPositive` | `build/GeneratorPositive-001.json` | 0 | 74 |
| `SpineRestrictions` | `build/SpineRestrictions-001.json` | 0 | 71 |

The prepared Lean 4.35.0 environment and runners were preserved. Every run stayed within 240 seconds and 8 GiB per module. The largest official peak RSS was 4390672 KiB.

## Audit

The official gate printed `FINITE_SPINES_ALL_OWNED_COUNT 48` and `FINITE_SPINES_EXACT_TYPE_STD3_BLOCKSPINE_PASS`, followed by the four terminal theorem names. It throws for missing or changed module provenance, incorrect terminal or producer types, a disallowed owned declaration, nonstandard axioms, or a missing required supplier in the owned dependency chain. All private/generated constants recorded by the four mathematical modules are included.

The three assembly existence proofs are checked for transitive consumption of the accepted `Poincare4D.BlockSpineInstances.blockSpine`. The generator membership proof is checked for consumption of `FiniteKinkGeneratorTubes.tube_mem_boundary`. Further checks retain the actual positiveTube, generatorEdge, allNodeSpines and restrictSpines producers. Frozen records and original maps are checked against PlacementGeometryR2 and PlacementGeometry module provenance.

Each terminal theorem has exactly `[propext, Classical.choice, Quot.sound]` as its transitive axioms. Probe 009 additionally verifies that AuditFiniteSpines itself contributes zero persistent constants and prints `AUDIT_MODULE_SAFE_STD3_PASS`, exit 0.

## Attempts

Failed official builds total 0. Failed probes total 0. The probe archive has nine passing runs, including the lead's prepared Imp run 001. This execution has eight passing probes. All snapshots and logs are retained.

| Probe module | Passed | Failed |
|---|---|---|
| `Imp` | 1 | 0 |
| `Checks` | 2 | 0 |
| `FiniteSpinesTarget` | 1 | 0 |
| `SpineRestrictions` | 1 | 0 |
| `GeneratorPositive` | 1 | 0 |
| `FiniteSpinesInstances` | 1 | 0 |
| `AuditFiniteSpines` | 1 | 0 |
| `InspectAudit` | 1 | 0 |

## Scope remaining with the lead

The delivered objects and theorems use revision-2 types. Revision-3 transport or adapters depend on that parallel contract's final definitions. Expected carryover is documented in PLAN.md.

Smooth/rounded realization, compatibleStageTarget, finite framing and carrier comparison, complete GeometricTower and SBDefiningData realization, controlled reembedding/Theorem 5.1, and the original `poincare_4d_topological` remain open beyond this delivery. Independent acceptance of this new assembly remains pending with the lead.

All writes stayed inside lead_finite_spines. Execution used the prepared local runners exclusively within the authorized scope.

## Input source fingerprints

These external sources were read only. The imported dependencies were supplied by the prepared environment and accepted prior work.

| Source | SHA-256 |
|---|---|
| `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r2/source/PlacementGeometryR2.lean` | `830d27e2d558062cea79e4b815a25ce75e594ba16d6b1611389acb4309048ec4` |
| `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r2/source/Theorem51DecompositionR2.lean` | `b045c8e532b03e82cf1684e08fdf4b91eb2e971ae12cf3cd3d8c8988e46fce24` |
| `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract/source/PlacementGeometry.lean` | `6c3536e314857e2057ffc3e93ab50b3aa007e75145e1d388d180c09ddfd1adbc` |
| `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_block_spine/source/BlockSpineInstances.lean` | `a8de7c114878ab74101d6b2394d7922cc8ccaa60c057924ee33b1d3e7f5db17d` |

## Integrity

HANDOFF.md records current statuses, official exits, failed-build counts and file hashes. FILES.sha256 additionally hashes HANDOFF.md and excludes itself to avoid self-reference. The manifest covers all other scoped regular files, including the prepared environment and every probe snapshot/log. Verify it from this scope with `shasum -a 256 -c FILES.sha256`.
