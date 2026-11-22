# LANE STATUS — LEAD-R16-AGY-H1-I5 (`I5C`)

- **Scope**: `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_h1_i5_chain_r16`
- **Module prefix**: `I5C`
- **Base environment**: `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/lead_h1_i2_geometry/environment/environment.json` (21 `LEAN_PATH` entries including `H1I2*`, `HNFCFinal`, `H1HandleReduceR21`, `H1NeatPiece`, `union_r2`).
- **Frozen target**: `Poincare4D.H1.Handle.i5GeometryW (R : OriginalRealization U) : Prop := improvementGeometry R 4 (seqProg (stepW i5Allowed))` (`H1HandleTargetR2.lean`, `i5Allowed := fun _ p k => p = .interior ∧ k = 2`).
- **Consumer**: `Poincare4D.H1.Handle.H1I2.improveTargets_of_geometry` (`H1I2Status.lean`), together with closed `handleNeatTargetR2_holds` (`HNFCFinal`).
- **Original theorem**: `poincare_4d_topological` remains INCOMPLETE.

## Target Checklist

| Target | Status | Artifacts / Modules |
|---|---|---|
| T1 (first 20 min) | DONE | `LANE_STATUS.md`, `CHAIN.md` |
| T2 (freeze + reduction) | DONE | `I5CStatements-001.json`, `I5COuterSite-001.json`, `I5CNeatTransverse-001.json`, `I5CPeelStep-001.json`, `I5CReduction-001.json` (`i5GeometryW_of_leaves`, `i5GeometryR2_of_leaves`, exit 0) |
| T3 (prove leaves, riskiest first) | PARTIAL (1 leaf proved unconditionally; Risk #1 & Risk #2 reduced by compiled theorems; L5 disk/sphere/van-Kampen foundation built) | L2 PROVED: `I5CNullHomotopy-001.json` (`finiteFrontierNullHomotopyLeaf_holds`); Risk #1 XL REDUCED: `I5CDiskApproxReduce-001.json` (`transverseDiskApproximationLeaf_of_subleaves`); Risk #2 L finiteness PROVED & REDUCED: `I5CPeelFinite-001.json` (`interiorMeetComps_finite`, `innermostDiskPeelingLeaf_of_subdisk`); L5 foundation: `I5CPi1Disk-002.json`, `I5CPi1DiskSubdiv-001.json`, `I5CPi1Sphere-001.json`; consolidated wiring: `I5CStatus-001.json` |
| Audit | DONE | `I5CAudit-001.json` (134 lines, exit 0; 12 owned modules, 357 roots, exact types PASS, std3 axioms only: `propext`, `Classical.choice`, `Quot.sound`) |

## Proved Inputs Available in Scope

1. **Handle realization (closed)**: `handleNeatTargetR2_holds` (via `HNFCFinal` / `H1I2Status`) supplies both `.attach` and `.subtract` via `handleNeatTargetR2_of_attach`.
2. **Frontier geometry (closed)**:
   - `H1NeatLevel`: `neatLevelTarget_holds` (`frontier X = {x | N.ρ x = N.c}`).
   - `H1NeatPiece`: `neatPieceTarget_of_level` gives `SmoothFourPiece U (frontier X)` (a smooth 4-manifold with boundary `ChartedSpace (EuclideanHalfSpace 4)`).
   - `H1I2CompactFrontier`: `frontier_compact_of_upper_tail` (`{level h ≤ f} ⊆ X → IsCompact (frontier X)`).
   - `H1I2LocalNeat` / `H1I2FiniteComponents`: `ambient_locallyPathConnected`, `neat_locallyPathConnected`, `finite_components_meeting_compact`.
3. **Trace/core transfer (closed for `.attach`, `Inv1–2`)**:
   - `H1I2CoreMap`: `global_core_map` (glues `StratRetract U (Y \ interior X) (frontier X ∪ D)` to `id_X` on `X`, preserving `V` and `V'`).
   - `H1I2Noncompact`: `inv1_of_closed_reachable_subset`.
   - `H1I2CoreTransfer`: `endComponents_core_to_tail`, `inv1_core_to_tail`, `inv2_core_to_tail`, `invUpTo_two_core_to_tail`.
4. **End control & continuous disk descent (closed)**:
   - `OriginalRealization.control m` (`StepControl` field 3: loops in `(R.exhaustion (m+1))ᶜ` contract in `(R.exhaustion m)ᶜ` — gives `d = 1` directly without needing extra margin).
   - `H1I3DiskSource.diskDescend` (source in `lead_h1_i3_disk_source`; trivial quotient from `I × I` to `D²`).
   - `lead_row4_general_position` (`GPL*`): 4D chart-level surface general position (not directly 2-disks in 5D `W U`, but informs transverse perturbation structure).
5. **Algebraic topology in `union_r2` (compiled)**:
   - `DifferentialGeometry.Topology.VanKampen.{Based,AmalgamatedProduct,FreeProduct,SimplyConnectedUnion}`
   - `DifferentialGeometry.Topology.FundamentalGroup.{BasepointChange,HomotopyEquiv,Nullhomotopy,Sphere}` (including `sphereTwoSimplyConnectedSpace`)
   - `DifferentialGeometry.External.CanonicalTopology.Topology.Homology.{Relative,RelativeMaps,RelativeFunctoriality,RelativeHomeomorphism,OpenExcision,RelativeMayerVietoris,Homotopy,SphereHomologyVanishing,ConnectedZeroHomology}`

## Critical Structural Findings

1. **Single-handle steps (`j = 1`) in `seqProg`**: `HandleResultR2` does **not** record pairwise disjointness of cocores for `j ≥ 2`. Using `j = 1` per step in `seqProg (stepW i5Allowed)` avoids any cocore-overlap gap, keeps `Pairwise Disjoint` trivial, and yields a deterministic step count `L = ∑ (innerCompCount + 1)` chosen upfront before step 1.
2. **Normal-closure free-loop invariant (`GeneratesPi1Normal`)**: Tracking normal generation of `π₁(frontier X, x)` at all basepoints `x` by a finite list of free loops eliminates basepoint-avoidance and connecting-arc preservation across trades; when the list is empty (`r = 0`), it is definitionally equivalent to `Inv5`.
3. **Clean peeling via `Res.nested` + `Res.core_done` + `NeatFrontier` gradient proportionality**:
   - Choosing open support `O₀` with `closure O₀` meeting disk `D` inside `e(D²) ∪ V` where `D(V \ e(D²)) ⊆ oppositeSide X mode` forces `D ∩ closure O₀` to lie entirely inside `interior Res.tail` (for `.attach`) or `Res.tailᶜ` (for `.subtract`), so `D ∩ frontier Res.tail = (D ∩ frontier X) \ ∂(e(D²))` with **zero** spurious new intersections.
   - Although `HandleResultR2` does not state `Res.neat.ρ = N.ρ` off `O₀`, any two `NeatFrontier` defining functions agreeing on an open set have strictly positive proportional differentials on the frontier, so transversality of `D` to `frontier Res.tail` persists automatically for arbitrary `Res.neat`!
4. **Compact support closure for `.subtract` `Inv1`**: Requiring `IsCompact (closure O)` (satisfied for every `O ⊆ band R m b ⊆ R.exhaustion b`) ensures the trace `T = X \ interior Y` is compact, closing `Inv1` preservation under `.subtract`.

## Risk Ranking (Riskiest First)

1. **`TransverseDiskApproximationLeaf U`** (XL, **HIGHEST RISK**) — 5D smooth general position + boundary isotopy in 4D `frontier X` + transversality to `frontier X` for a finite family of null-homotopies in `band R m b`.
2. **`InnermostDiskPeelingLeaf U`** (L, **HIGH RISK**) — 2D smooth Schoenflies / innermost closed sub-disk extraction from a compact transverse 1-submanifold in `ball 0 1`.
3. **`InteriorTwoHandleInv4Leaf U`** (M–L) — `Inv4` preservation (`H₂(X, ∂⁻ X) = 0`) under interior 2-handle `.attach` and `.subtract` via triple exact sequence + excision + `H₂(D³, S²) = 0` / `H₁(D², S¹) = 0`.
4. **`InteriorTwoHandlePi1Leaf U`** (M–L) — `GeneratesPi1Normal` transfer & generator killing across `HandleResultR2` via van Kampen on `frontier X ∪ D²` and `frontier Y ∪ D³`.
5. **`InteriorTwoHandleInv123Leaf U`** (M) — `Inv1`, `Inv2`, `Inv3` preservation under interior 2-handle `.attach` and `.subtract` using `retract_core` / `retract_cocore`.
6. **`FrontierPi1FGLeaf U`** (M) — finite generation of `π₁(frontier X)` on all components using `SmoothFourPiece` (with boundary) + compact metric cover.
7. **`FiniteFrontierNullHomotopyLeaf R`** (S) — band-bounded null-homotopies for finitely many frontier loops with `d = 1` from `R.control m`.
8. **Auxiliary structural lemmas** (`NeatFrontier` gradient proportionality, `innerCompCount` finiteness, base case `interiorMeet = ∅ → HandleSiteR2`) — S–M, provable directly.
