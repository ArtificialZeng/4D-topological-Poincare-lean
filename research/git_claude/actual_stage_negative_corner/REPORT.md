# REPORT — CL-ACTUAL-STAGE-NEGATIVE-CORNER

Contract: integration `8a57af7d9`, `coord/lead/tasks/CL-ACTUAL-STAGE-NEGATIVE-CORNER/TASK.md`. Author: Claude-Q,
branch `agent/claude-q`, exclusive scope `research/git_claude/actual_stage_negative_corner/`.
Commits: ACK `83b87cf0e`, freeze `1598b93a6`, proof `1c05fca8c`, then this report/handoff.

## Result

The frozen target `Poincare4D.ActualStageNegativeCornerNext.stageNegativeCornerTarget` (sha `96dee076`) is PROVED,
with NO input: `Poincare4D.ActualStageNegativeCornerProof.stageNegativeCornerTarget_holds`. Its axioms are
`[propext, Classical.choice, Quot.sound]`, and it is compiled through the frozen `@exactRaw` (raw sha `033a5cd7`).

For EVERY original `T : LevelTree` and `N : ℕ`:
- `corner_eq`:
  `positiveBoundary T N ∩ negativeFace T N = stageRootMark T N '' torusBoundary (T.kinkCount 0 (rootVertex T))`;
- `rootMark_mem_positiveBoundary_iff`, for every original attaching parameter `a`:
  `stageRootMark T N a ∈ positiveBoundary T N ↔ ‖(a.2 : Plane)‖ = normalRadius`.

`positiveBoundary` and `negativeFace` are root's literal frozen definitions (`StageMappingCylinderTarget`, freeze
`81ac6b6de`): `closure (retainedStageBoundary T N \ range (stageRootMark T N))` and `range (stageRootMark T N)`.
- `N = 0` and zero-kink roots are not special cases.
- No mapping-cylinder presentation is used: the gate shows the MC `corner_eq` field and the MC target are absent from
  the closure, and root's live MC geometry module is not imported.
- This is exactly the content root's `StageMappingCylinderPresentation.corner_eq` field asks for.

## Route

1. **The whole root face is off every seam** (`rootMark_mem_offSeamSet`). Every parameter, rim included, lies in my
   OPEN off-seam patch `offSeamSet T N 0 root` (`StageOffSeam`, `4f238add9`). A block sharing a point with the root
   face is ruled out at each level:
   - another level-0 block: `same_level`;
   - a level-1 child: canonical `adjacent_block_equal_iff` would make a corrected point equal to an explicit outgoing
     port, contradicting root's `explicit_ne_corrected`;
   - level ≥ 2: `far_levels`.

   This is the contract's "root negative face is disjoint from outgoing attaching ports".
2. **Exact local identification** (`offSeam_difference_iff`). Inside the patch:
   - `retainedStageBoundary \ negativeFace` pulls back EXACTLY to the block's
     `boundarySet \ ActualReembeddingContract.negativeFace` (my `offSeam_boundary_iff`);
   - `range stageRootMark` pulls back to `range correctedMark`, by injectivity of the closed-embedded block.
3. **Genuine local transport of closure** (`mem_closure_iff_of_open_patch`). Closure is transported through the
   embedding restricted over an OPEN subset of its range. The closed embedding alone is never treated as open.
4. **Block corner** (`block_rim_iff`): root's PROVED `ActualKinkyBlockCorner.actualKinkyCornerTarget_holds` (block
   positive boundary ∩ block negative face = `correctedMark '' torusBoundary`), plus injectivity of `correctedMark`.

The completed global atlas (`finiteStageAtlasTarget_holds`) is NOT re-derived or reused; only its off-seam patch and
block classification are used.

## Evidence

| module | receipt | source sha | olean sha |
|---|---|---|---|
| StageNegativeCornerTarget | -001 exit 0, 0 warnings | 96dee076 | 5180f015 |
| StageNegativeCornerRaw | -001 exit 0, 0 warnings | 033a5cd7 | 592195b9 |
| StageNegativeCorner | -001 exit 0, 0 warnings | ae222bd5 | 2f2e48d5 |
| GateStageNegativeCorner | -001 exit 0, 0 warnings | 7d3298e7 | d68249d0 |

- Environment sha `6eeb2428…`: own objects, then my finite-stage-atlas objects, then root's EXACT 37-entry MC
  `LEAN_PATH`. Before using it I checked that all 9,254 olean modules of the star path resolve to the identical file.
- Root's frozen `StageMappingCylinderTarget` source (`c26c15d4…`, matching root's `FREEZE.json`) and its olean are
  unchanged between my freeze and my proof.
- Pins are in `SUPPLIER_PINS.json` (18 supplier objects).

Gate results:
- **ALL12**: all owned declarations have TRANSITIVE std3 axioms. No owned axiom; no unsafe, partial or implementedBy
  declaration.
- Producer closure: 81,279 constants.
- **USES**: root's `positiveBoundary`, `negativeFace`, `stageRootMark`; root's block corner
  `actualKinkyCornerTarget_holds`; my `offSeam_boundary_iff`, `isOpen_offSeamSet`, `offSeam_subset_range`,
  `same_level`, `adjacent_level`, `far_levels`; root's `explicit_ne_corrected` and `stageBlock_mem_iff`; canonical
  `adjacent_block_equal_iff`; `isClosedEmbedding_stageBlock`.
- Collaring-type names: 168, all via canonical `nodeBlock`; none in the frozen target and none referenced directly by
  owned declarations. This is the exact check from my previous scope.

Development: 5 probe runs in `build/probes/`, 2 of them failing. Run 001 was **killed by the 240 s watchdog**: an
`interval_cases`/implicit-argument draft. It is kept, and the cause was bisected (see `PROBE_PROVENANCE.md`).

The predecessor scope `actual_finite_stage_atlas` is untouched, including its kept Gate-001 failure receipt.

## Not claimed (open)

Full Stage mapping-cylinder presentation (root's task), piecewise-smooth structure, prescribed Kirby framing, Lemma
4.3, DET and the product all remain open. The original theorem is incomplete. There is no overall completion
percentage.
