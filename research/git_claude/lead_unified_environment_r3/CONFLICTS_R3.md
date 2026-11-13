# CONFLICTS_R3 — same-named module selections, revision 3

Base: every selection of R2 (`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_unified_environment_r2/CONFLICTS.md`,
`environment/module_selections.json` there) is kept byte for byte, EXCEPT the one entry below. `check_union_r3.py` verifies:
union_r2 58542 files, union_r3 58594 files, 0 removed, 1 changed (`PlacementGeometry.olean`), 52 added (all from the AcceptH2ExportR5 family,
0 byte conflicts with R2 selections). Full table: `environment/module_selections_r3.json`; overrides in `environment/unified_r3.json`.

## PlacementGeometry  (CHANGED)

Choice: `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract/objects/PlacementGeometry.olean`;
SHA256 `2bf5912fb48af8cc7c03ef5faafba2fe8cd5ec4fce501505708fec11611a3a9d`.

| Candidate | SHA256 | Provenance | Constants |
|---|---|---|---|
| A (R2 choice) `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_section10_skeleton/objects/PlacementGeometry.olean` | `1c3d3b69…39a2` | identical bytes to placement build attempt `PlacementGeometry-001` (source SHA `0ec8d812…`, an uncommitted draft); no source in the codex-4 scope | 189 |
| **B (R3 choice)** `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract/objects/PlacementGeometry.olean` | `2bf5912f…a9d` | build `PlacementGeometry-003`, source SHA `6c3536e3…` = committed `source/PlacementGeometry.lean` (commit `07ffa4285`) | 197 |

Comparison (probe runs `001-PGHashesA`, `001-PGHashesB`; type hash, value hash, level params, ctor/field counts):
- B ⊇ A by name (8 extra: `EdgeFilled`, `EdgeFillSource`, `edgeFillRel`, `BlockSpine.projection_edge`, `BlockSpine.negative_eq`,
  `ZeroFramingCalibration.edgeFill`, `ZeroFramingCalibration.edge_outer_eq`, + one auxiliary).
- Shared declarations are NOT all identical: 18 differ in type (`BlockSpine` / `ZeroFramingCalibration`: `mk`, `mk._flat_ctor`, `rec`,
  `casesOn`, `recOn`, `mk.inj`, `mk.injEq`, `mk.noConfusion`, `mk.sizeOf_spec`; B's constructors have 2 more fields each) and 6 more differ in
  value only (`_sizeOf_1`, `noConfusion`, `noConfusionType`). All projection functions are identical (new fields appended last).
- So case (a) does not apply; case (b): the downstream need was determined per module (below).

Downstream needs (all 88 other union modules whose bytes mention `PlacementContract`/`PlacementGeometry`; the other packages: none):
- Need B (compiled in scopes whose LEAN_PATH resolves `PlacementGeometry` to B first): `BlockSpineInstances`, `SpineRelative`, `ZeroRelative`
  (use B's `BlockSpine.mk`), `PlacementGeometryR2` (uses `EdgeFilled`, `EdgeFillSource`, `edgeFillRel`), `EdgeCalibrationSpecialization`
  (uses `ZeroFramingCalibration.edgeFill`, `.edge_outer_eq`).
- Need A: none. No other module references a differing declaration (run `002-PGUsers`); A-compiled modules use only shared declarations
  whose type and value hashes are identical in A and B.
- Kernel re-check (fresh-name `Kernel.Environment.addDecl` of type and value of every declaration in those modules that references a
  `PlacementGeometry` constant or an unknown one): under B 1273 checks / 0 failures (run `002-RecheckB`); under A 27 failures in the five
  modules above, including a kernel type error at `BlockSpine.mk` in `BlockSpineInstances` (run `001-RecheckA`).
- Rebuilds needed: 0.

## Added family: AcceptH2ExportR5

52 modules not present in R2 (H2R5*, H1*, S10R4*, TriadR5*/TriadR51*, TriadContractR5(1)Target, AcceptH2ExportR5), taken from the gate
environment `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept/AcceptH2ExportR5/environment/environment.json`. Every other
module of that family resolves to the same bytes as the R2 selection, except `PlacementGeometry` (that family resolved A, which is why the
H2 author saw unknown constants). Two of the 52 mention placement names (`H2R5PortAudit`, `H2R5PortBridgeTarget`); both are in the R3 re-check.
