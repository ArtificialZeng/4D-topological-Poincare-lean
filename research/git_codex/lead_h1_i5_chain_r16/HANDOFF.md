# HANDOFF — LEAD-R16-AGY-H1-I5 (`I5C`)

- **Scope**: `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_h1_i5_chain_r16`
- **Prefix**: `I5C`
- **Frozen target**: `Poincare4D.H1.Handle.i5GeometryW (R : OriginalRealization U) : Prop` (`H1HandleTargetR2.lean`, `i5Allowed := fun _ p k => p = .interior ∧ k = 2`)
- **Downstream consumer**: `Poincare4D.H1.Handle.H1I2.improveTargets_of_geometry` (`H1I2Status.lean`)
- **Honest status**: Both `poincare_4d_topological` and `i5GeometryW R` remain **OPEN** (conditional on the 8 exact open leaf/sub-leaf statements in `I5CStatus.i5GeometryW_of_open_leaves`).

## Target Summary

| Target | Status | Theorem / Artifact | Official Receipt |
|---|---|---|---|
| T1 | **DONE** | `LANE_STATUS.md`, `CHAIN.md` (full DAG, clauses fed, size classes, library audit) | — |
| T2 | **DONE** | `i5GeometryW_of_leaves`, `i5GeometryR2_of_leaves` (`I5CReduction`), frozen leaves (`I5CStatements`) | `I5CStatements-001.json`, `I5COuterSite-001.json`, `I5CNeatTransverse-001.json`, `I5CPeelStep-001.json`, `I5CReduction-001.json` (all exit 0) |
| T3 (L2) | **PROVED (0 hypotheses)** | `finiteFrontierNullHomotopyLeaf_holds : FiniteFrontierNullHomotopyLeaf R` (`I5CNullHomotopy`) | `I5CNullHomotopy-001.json` (exit 0) |
| T3 (L3, Risk #1 XL) | **REDUCED (compiled)** | `transverseDiskApproximationLeaf_of_subleaves` (`I5CDiskApproxReduce`) → 3 smaller frozen sub-leaves (`FrontierEmbeddedGeneratorsLeaf`, `SmoothEmbeddedDisksLeaf`, `DisjointInteriorTransversalityLeaf`) | `I5CDiskApproxReduce-001.json` (exit 0) |
| T3 (L4, Risk #2 L) | **PARTIALLY PROVED & REDUCED (compiled)** | Unconditional finiteness `interiorMeet_isCompact`, `interiorMeet_locallyConnectedSpace`, `interiorMeetComps_finite` + reduction `innermostDiskPeelingLeaf_of_subdisk` (`I5CPeelFinite`) → `InnermostSubdiskLeaf` | `I5CPeelFinite-001.json` (exit 0) |
| T3 (L5 foundation) | **PARTIAL (compiled)** | `DiskAttachment.puncturedRetract`, `path_homotopic_into`, `pi1_surjective`, `simplyConnectedSpace_cd2Sphere`, `vanKampen_left_injective` (`I5CPi1Disk`, `I5CPi1DiskSubdiv`, `I5CPi1Sphere`) | `I5CPi1Disk-002.json`, `I5CPi1DiskSubdiv-001.json`, `I5CPi1Sphere-001.json` (all exit 0) |
| Consolidated wiring | **DONE** | `i5GeometryW_of_open_leaves`, `i5GeometryR2_of_open_leaves`, `improveTargets_of_i5_open_leaves` (`I5CStatus`) | `I5CStatus-001.json` (exit 0) |
| Audit | **DONE** | `I5CAudit` — exact `Meta.isDefEq` types, 12 owned modules, 357 roots, zero axioms/unsafe/partial/`implemented_by`, open-leaf boundary check, closure axioms `#[Quot.sound, Classical.choice, propext]` | `I5CAudit-001.json` (exit 0) |

## Official Build Receipts (All `source/I5C*.lean`, all ≤ 300 lines, all `exit_code = 0`)

| Module | Lines | Receipt | Strikes Used |
|---|---:|---|---:|
| `I5CStatements` (FROZEN) | 293 | `build/I5CStatements-001.json` | 1/3 |
| `I5COuterSite` | 215 | `build/I5COuterSite-001.json` | 1/3 |
| `I5CNeatTransverse` | 231 | `build/I5CNeatTransverse-001.json` | 1/3 |
| `I5CPeelStep` | 219 | `build/I5CPeelStep-001.json` | 1/3 |
| `I5CReduction` | 285 | `build/I5CReduction-001.json` | 1/3 |
| `I5CNullHomotopy` | 54 | `build/I5CNullHomotopy-001.json` | 1/3 |
| `I5CDiskApproxReduce` | 163 | `build/I5CDiskApproxReduce-001.json` | 1/3 |
| `I5CPeelFinite` | 298 | `build/I5CPeelFinite-001.json` | 1/3 |
| `I5CPi1Disk` | 284 | `build/I5CPi1Disk-002.json` | 2/3 |
| `I5CPi1DiskSubdiv` | 286 | `build/I5CPi1DiskSubdiv-001.json` | 1/3 |
| `I5CPi1Sphere` | 160 | `build/I5CPi1Sphere-001.json` | 1/3 |
| `I5CStatus` | 75 | `build/I5CStatus-001.json` | 1/3 |
| `I5CAudit` | 134 | `build/I5CAudit-001.json` | 1/3 |

## Open Hypotheses Remaining in `i5GeometryW_of_open_leaves`

1. **`FrontierPi1FGLeaf U`** (M) — finite generation of `π₁(frontier X)` across all components.
2. **`FrontierEmbeddedGeneratorsLeaf U`** (M–L, L3a) — ambient-homotopic embedded smooth circles in `frontier X` (5D/4D general position).
3. **`SmoothEmbeddedDisksLeaf U`** (L, L3b) — smooth embedded interior 2-disks bounding disjoint circles in `band R m b` (5D Whitney/immersion embedding).
4. **`DisjointInteriorTransversalityLeaf U`** (M–L, L3c) — smooth interior transversality perturbation to `frontier X` preserving disjointness and boundary.
5. **`InnermostSubdiskLeaf U`** (M–L, L4 remaining half) — 2D Schoenflies / innermost closed sub-disk extraction from the finite compact locally connected 1-submanifold `interiorMeet X D`.
6. **`InteriorTwoHandlePi1Leaf U`** (M–L, L5) — normal-generation transfer & generator killing across `HandleResultR2`.
7. **`InteriorTwoHandleInv123Leaf U`** (M, L6) — `Inv1`, `Inv2`, `Inv3` preservation for interior 2-handle `.attach`/`.subtract` with compact-closure support.
8. **`InteriorTwoHandleInv4Leaf U`** (M–L, L7) — `Inv4` (`H₂(X, ∂⁻ X) = 0`) preservation via triple exact sequence + `OpenExcision` + `SphereHomologyVanishing` + `ConnectedZeroHomology` (all compiled in `union_r2`).

## Near-Complete WIP Saved in `dev/wip/` (Zero Official Strikes Used)

To keep `source/` 100% compiled and audited before the time box ended, 8 written proof drafts (0/3 official build strikes each, all ≤ 296 lines) were moved to `dev/wip/` for immediate pickup by the next worker:

1. **L5 (`InteriorTwoHandlePi1Leaf U`)**:
   - `dev/wip/I5CPi1Cocore.lean` (235 lines): only 3 tiny Lean 4 type-annotation / `change` fixes remaining (`057-I5CPi1Cocore/log.txt`) to prove `DiskAttachment.pi1_bijective`.
   - `dev/wip/I5CPi1Transport.lean` (224 lines): `generatesPi1Normal_pushforward`, `_drop_null`, `_pullback`, `stratRetract_homotopyEquiv`.
   - `dev/wip/I5CPi1Transfer.lean` (265 lines): `coreDiskAttachment`, `cocoreDiskAttachment`, `interiorTwoHandlePi1Leaf_holds`.
2. **L6 (`InteriorTwoHandleInv123Leaf U`)**:
   - `dev/wip/I5CInv123Retract.lean` (296 lines): `global_core_retract` (fixing all of `A ∪ K`), elementary convex-square `homotopy_square`, `inv3_of_retract_up`, `inv3_of_retract_down`.
   - `dev/wip/I5CInv123.lean` (296 lines): complete proof of `interiorTwoHandleInv123Leaf_holds` for both `.attach` and `.subtract` (`Inv1`, `Inv2`, `Inv3`, reusing `H1I2CoreTransfer` + `I5CPi1Transfer`).
3. **L1 (`FrontierPi1FGLeaf U`)**:
   - `dev/wip/I5CFrontierCover.lean` (251 lines): `ambient_stronglyLocallyContractible`, `frontier_hasLocalRetraction` (via `hcCompactLevelCollarsTarget_holds`), `frontier_semilocally_sc`, `frontier_metrizable` (Urysohn on compact locally-second-countable Hausdorff space — NO `SecondCountableTopology P` needed).
   - `dev/wip/I5CFrontierFGCore.lean` (199 lines): `groupFG_of_semilocally_sc_metric` using compiled `VanKampen.CoveredPath` + `Subdivision`.
   - `dev/wip/I5CFrontierFG.lean` (131 lines): complete proof of `frontierPi1FGLeaf_holds`.

## Recommended Next Steps

1. Move `dev/wip/I5CPi1*`, `dev/wip/I5CInv123*`, `dev/wip/I5CFrontier*` back into `source/`, fix remaining probe errors, and officially build L5, L6, and L1 (discharging 3 more leaves unconditionally).
2. Prove L7 (`InteriorTwoHandleInv4Leaf U`) using the compiled homology infrastructure in `union_r2` (`OpenExcision`, `Relative`, `SphereHomologyVanishing`, `ConnectedZeroHomology`, `RelativeMaps`).
3. Attack the two genuine geometric-topology bottlenecks: `InnermostSubdiskLeaf U` (2D Schoenflies on `D²`) and the 3 general-position/immersion sub-leaves of L3 (`FrontierEmbeddedGeneratorsLeaf`, `SmoothEmbeddedDisksLeaf`, `DisjointInteriorTransversalityLeaf`).
