# REPORT — LEAD-CL-UNIFY-ENV-R3 (unified environment revision 3: the `PlacementGeometry` collision)

Scope: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_unified_environment_r3`. Lean 4.35.0 (pinned binary of R2).
**Rebuilds: 0** (no module was compiled; `objects/` is empty). No Git changes, installs, or network access. Nothing outside this scope was written.

## Item 1 — the two `PlacementGeometry` variants

| | A: R2 choice | B: R3 choice |
|---|---|---|
| object | `codex-4/…/lead_section10_skeleton/objects/PlacementGeometry.olean` | `codex-3/…/lead_placement_contract/objects/PlacementGeometry.olean` |
| SHA-256 | `1c3d3b69…39a2` | `2bf5912f…a9d` |
| provenance | same bytes as placement build attempt `PlacementGeometry-001` (source `0ec8d812…`, an uncommitted draft). The codex-4 scope has no source for it. | build `PlacementGeometry-003`, source `6c3536e3…` = committed `source/PlacementGeometry.lean` (commit `07ffa4285`, the only commit of the file) |
| imports | same 4 imports | same 4 imports |
| constants | 189 | 197 |

Comparison by type hash, value hash, level parameters, and constructor/field counts (runs `001-PGHashesA`, `001-PGHashesB`):
- Names: B ⊇ A. B adds `EdgeFilled`, `EdgeFillSource`, `edgeFillRel`, `BlockSpine.projection_edge`, `BlockSpine.negative_eq`,
  `ZeroFramingCalibration.edgeFill`, `ZeroFramingCalibration.edge_outer_eq`, and one auxiliary.
- Shared names do NOT all have identical declarations. 18 differ in type: the constructor, recursor, `casesOn`, `recOn`, `inj`, `injEq`,
  `noConfusion`, `sizeOf_spec` and `_flat_ctor` declarations of `BlockSpine` and `ZeroFramingCalibration`. In B each constructor has two more
  fields. Another 6 differ only in value: `_sizeOf_1`, `noConfusion`, `noConfusionType`. The projections are identical because the new
  fields come last.

**Decision: case (b).** Neither variant is a superset with identical shared declarations. I determined which variant each downstream
module needs and found that the minimal rebuild set is empty:
- I grepped the bytes of every non-toolchain module in the union for `PlacementContract` or `PlacementGeometry`. That gives 89 modules: `PlacementGeometry` plus 88 consumers.
- Usage probe `002-PGUsers` (direct references of every declaration in those modules):
  - Only five modules reference a declaration that differs between the variants or exists only in B: `BlockSpineInstances`, `SpineRelative` and `ZeroRelative` (`BlockSpine.mk`), `PlacementGeometryR2` (`EdgeFilled`, `EdgeFillSource`, `edgeFillRel`), and `EdgeCalibrationSpecialization` (`ZeroFramingCalibration.edgeFill`, `.edge_outer_eq`).
  - All five were compiled in scopes (`lead_block_spine`, `lead_placement_contract_r2`, `lead_edge_calibration`) whose LEAN_PATH resolves `PlacementGeometry` to B first.
  - **No module needs A.** The A-compiled consumers (β, H6, Section 10, triad) use only shared declarations whose types and values are identical in A and B.
- Kernel re-check: each declaration's type and value was re-added under a fresh name with `Kernel.Environment.addDecl`.
  - Declarations of the 88 consumers that reference a `PlacementGeometry` constant or an unknown one: B (`002-RecheckB`) 1273 checks, 0 failures. A (`001-RecheckA`) 27 failures in exactly the five modules above. One of them is a genuine **kernel type error** at `BlockSpine.mk` in `BlockSpineInstances.blockSpine`, so the R2 environment was ill-typed and not merely missing names.
  - Under unified_r3: `001-RecheckR3` (90 modules, including the new `H2R5PortAudit`/`H2R5PortBridgeTarget`) gave 1273 checks, 0 failures. `001-RecheckR3Full` checked EVERY declaration of the 120 modules that transitively import `PlacementGeometry` (from the item-3 imports and the 91 mentioning modules): 7156 checks, 0 failures.

## Item 2 — `environment/unified_r3.json`
- `setup_r3.py` regenerated the per-module symlink union `union_r3/` inside this scope. It starts from the frozen R2 selection table (`module_selections.json`) and applies:
  1. `PlacementGeometry` → B.
  2. 52 new modules of the `AcceptH2ExportR5` family. These are needed for `H2R5Target`. They have 0 byte conflicts with the R2 selections apart from `PlacementGeometry`, which that family had resolved to A; this is why the H2 author saw dangling names.
- `check_union_r3.py` compared the two unions: union_r2 has 58542 files and union_r3 has 58594. 0 files were removed, 1 changed and 52 added.
- Files written: `environment/unified_r3.json` (SHA `9fac881c…`), `module_selections_r3.json` (20353 modules), `CONFLICTS_R3.md`. `environment/environment.json` is now a copy of `unified_r3.json`; the pre-scaffolded file is kept as `environment.prescaffold.json`.

## Item 3 — probes (archived in `dev/probe/runs/`)
These use the unchanged throwing walk `walk.lean` (copied from R2, SHA `b55e81cc…`).
- `003-Item3A` (**exit 0**): imports `RequestBridgeTarget`, `OneChunkTarget`, `H2R5Target` and `H2R5Reindex` (the module that defines the H2 root).
  - `Poincare4D.Section10H6.chunkTrajectoryBridgeTarget`: PASS, 9285 constants, 0 unknown.
  - `Poincare4D.H2R5.h2TargetR3_of_h2TargetR5`: PASS, 64519 constants, 0 unknown.
  - Both roots use only the axioms propext, Classical.choice and Quot.sound.
  - The probe also runs an environment-wide dangling-reference scan (the H2 author's probe 042 pattern), which throws on any dangling reference: 652816 constants, **0 dangling**.
- Control `003-Item3A_R2Control`: the same probe on union_r3 with A shadowing `PlacementGeometry`. **Exit 1**: 42 dangling references to 3 missing names (`EdgeFilled`, `EdgeFillSource`, `edgeFillRel`) in `PlacementGeometryR2`. This reproduces the H2 finding. Note that the two root walks PASS even here, because those closures never reach `FiniteFraming`. The detection comes from the dangling scan and the kernel re-check, not from the root walk.
- `001-Item3B` (**exit 0**): `Poincare4D.BetaCappedLayers.cappedLayers_holds` PASS (45673 constants) and `Poincare4D.BetaInterior.interiorConditions_of_geometry` PASS (42661), both with 0 unknown.

## Item 4 — sweep (`SWEEP_R3.md`)
- The lead_accept logs contain 143 (log, root) entries, or 125 distinct roots, spread over 62 logs that have marked lines.
- **Swept: 106 entries (91 distinct roots), PASS 106, FAIL 0, no unknown names.**
- Not resolvable in unified_r3: 37 entries (34 distinct roots).
  - 13 gate logs import modules that unified_r3 does not contain (H1 handle/neat/improvement, H6 cancellation, parent collar, row-3 R2, single seam, smooth-stage leaves, stage base, weak open-away).
  - `AcceptTriadR51-001` needs `RevT5Checks` (`lead_review_triad_r5`), which no R3 family supplies. That gate's family also resolves 57 modules to bytes different from the union. I did not add it.

## Findings for the lead
1. **R2 was ill-typed, not just incomplete.** Choosing the draft `PlacementGeometry` made `BlockSpineInstances`, `SpineRelative` and `ZeroRelative` kernel-invalid, alongside the dangling names. The R2 root sweep could not see this: the throwing walk checks only that names exist and does not re-typecheck. For every same-named module conflict with differing bytes (R2 lists many), I recommend a kernel re-check of the importing declarations, as in `RecheckR3Full`. I did this only for `PlacementGeometry`.
2. `H2R5PortAudit` pins the supplier defect ("Pinned supplier defect no longer reached"). The defect is now gone in unified_r3, so rebuilding that audit against R3 would throw as designed. Its exception must be deleted by its owner; I did not touch that scope.
3. The codex-4 `lead_section10_skeleton/objects/PlacementGeometry.olean` is an orphan draft artifact with no source in its own scope. Future unions should not prefer it.
