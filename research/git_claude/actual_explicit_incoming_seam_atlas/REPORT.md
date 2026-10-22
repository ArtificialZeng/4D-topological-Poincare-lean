# CL-ACTUAL-EXPLICIT-INCOMING-SEAM-ATLAS (author report)

ACK (2026-10-23, commit `4ca97c376`): Claude proof engineer (LEAD-011), branch `agent/claude`, exclusive new scope
`research/git_claude/actual_explicit_incoming_seam_atlas/`. Contract: integration `0631fe53a`
(`coord/lead/tasks/CL-ACTUAL-EXPLICIT-INCOMING-SEAM-ATLAS/TASK.md`), sealed spec CD `9e18d9548`. Nothing has been
pushed or independently reviewed. The final original theorem remains INCOMPLETE.

## Status

| Frozen target | Proof | Content |
|---|---|---|
| `explicitIncomingAtlasTarget` | `explicitIncomingAtlas_holds` | For original `T` with no terminal vertices and depth-one `v`: ONE open `W` of the ORIGINAL complement `T₃ − C₁₋₂`. It contains (literal footprint) the old seam footprint `saSet T v`, every non-boundary point of the ROOT block, and every ORIGINAL incoming corrected seam point `blockIn T 1 v (correctedMark a)` with `‖n‖ < normalRadius`. `W` carries a `C^∞` half-space atlas with every point interior. The old `saFamily` atlas includes SMOOTHLY, and the SAME marked annulus charts satisfy the full pointwise `innerOpenPoint` law |
| `sameSeamWMeridianNullityTarget`, `sameSeamMeridianDetectorTarget` (import only), `originalMarkedCutNullityGoal`, `nativeCutNullityGoal`, range-controlled contraction | — | **OPEN.** Not claimed |

The targets are byte-for-byte copies of the spec (`ExplicitIncomingAtlasTarget.lean` sha256 `0a3fe184…`, its import
`SameSeamMeridianTarget.lean` `4264b369…`). They were frozen before any proof. Rebuilt here, both `.olean` and log
hashes equal the spec packet's receipts `-002`.

The gate `AuditIncomingAtlas-001` passes:
- 305 owned declarations over 10 modules, including generated ones;
- every one is std3, with no axioms and nothing unsafe, partial or implementedBy;
- the frozen type is exact, and origin and consumption checks pass;
- no global-transition family is used;
- the TRANSITIVE closure of `explicitIncomingAtlas_holds` (83098 constants) contains none of `depthTwoLoop_null`,
  `child_lineLoop_null`, `longitudeAt`, `longitudeNull_holds`, `lemma41_meridian_filling`, `wLoop_null_base`,
  `torusPi1Zero_holds`, `depthTwoContractionInSeam_holds`, `interiorChildLineNullity_holds` or
  `originalCutStartsInSeam_holds`. No opaque nullity or filling is used as range data, and signed line nullity is not
  redone;
- the literal raw consumer `exact_raw_incoming_atlas` passes (footprint expanded).

## Construction

**Depth-0↔1 seam geometry, by depth substitution.** All in namespace `ThreeStageSmoothAtlas.Incoming`, where the new
declarations shadow the depth-1↔2 names and every generic lemma resolves to the sealed originals:
- `IncomingQuotient`: the openness criterion across the ORIGINAL edge root → `v` (`isOpen_seam_design`,
  `isOpen_seam_blockUnion`), via `region_root_univ`, `region_layer_cover`, `disjoint_regions`, `node_overlap` and
  `adjacent_block_equal_iff`, with one layer fewer. It also gives root-interior image openness and the separations.
- `IncomingSeamChart`, `IncomingCrossing`, `IncomingCrossingAtlas`, `IncomingJunctionChart`, `IncomingJunctionOpen`,
  `IncomingCompat`: the sealed outside-arc seam chart, local-arc crossing chart, junction charts (`τ = 1/2`,
  `0 ≡ 1`) and their transitions, with depth indices lowered:
  - parent = root, generator `(T.children 0 v).2`, radius `seamDelta T v`;
  - child = block `v`, with the SAME correction `correction (T.sign 1 v)` and the SAME `Edge.seam 0 v`;
  - the half-collar is the generic `halfCollar_exists` for the root generator;
  - `jParent` is the depth-0↔1 parent half with the SAME cone-smoothed `jPolar`.

  Only the two junction charts of the single child `v` occur, so no sibling case is needed.

**Low spine.** At depth 0↔1 the spine meets these charts: the attaching core circle `n = 0` and the attaching
cylinders. Their ranges are therefore only claimed in the prefix (`jChart_mem_prefix`, `nMap0_prefix`). In the atlas
every new source is cut to `{q | Ψ q ∉ lowSpine}` (`nRsrc`), open by the ORIGINAL `isClosed_lowSpine`; the restricted
maps remain open embeddings.

**One atlas** (`IncomingAtlas`). `W = ieSet T v = saSet T v ∪` (ranges of the root CP3 charts and the depth-0↔1 seam,
crossing and junction charts of `v`). `ieFamily` is a `LocalFamily`:
- old–old: `saFamily` unchanged;
- new–new: `IncomingCompat` plus the root formulas `compat_root_seam` (`parentCoord` and its IFT inverse),
  `compat_root_cross` (`crossParentInv ∘ patchCoord`) and `compat_root_root` (`blockFamily`);
- old–new: CP3 charts of `v` meet new charts through `childCoord` and the windowed `childInvJ` (`compat_v_seam`,
  `compat_v_cross`, `compat_child`). Every other pair is disjoint (`old_new_ne`):
  - old non-CP3 values are depth-two points of children of `v`, port patch points of `v`, or outside points of `v`
    with base `< R − 1` (`oldKind_*`; the seam parent base is `≤ 4(n−1) + 2`, the junction parent base is within
    `1/2` of a port centre);
  - new values are non-boundary root points, ORIGINAL incoming corrected marks, or outside points of `v` with base
    `> R − 1` (`newKind_*`; the child half sits at `R − Im x`, `Im x < 1/16`).

Footprint coverage (`footprint_sub`):
- root interiors: the root CP3 cover;
- incoming seam points at EVERY circle parameter (`AddCircle.equivIco`):
  - `0 ≡ 1` and `1/2`: the junction charts;
  - `(0, 1/2)`: crossing charts;
  - `(1/2, 1)`: the outside-arc seam chart.

Smooth inclusion (`incl_smooth`): on each old chart target, the inclusion is `ψ ∘ φ⁻¹`, where `ψ` is the SAME chart
in the new family. Marks (`ieMarkedChart`): the SAME CP4 marked chart, with `gMap_markFwd`.

## Exact remaining obligations (nothing below is claimed)

1. **Range-controlled contraction** (separate next leaf). The `W`-meridian null homotopy (`wLoop_null_base`) runs
   through the depth-zero parent cylinder (`lemma41_meridian_filling`, `LongitudeNull.longitudeAt`). A version with
   explicit range in `ieSet T v` must still be constructed and proved. The old CP2 path-homotopy existence gives no
   range bound. `ieSet T v` now contains the root interior and the incoming seam OFF the spine; the old filling's
   range in it is not established. Any part of it on the spine, the physical boundary, corners, or the depth-0
   attaching regions of OTHER depth-one vertices is outside `W`.
2. **Native interior pushing** of the marked cut relative to that contraction, then `originalMarkedCutNullityGoal` and
   `nativeCutNullityGoal` through the existing adapter.
3. Not in `W` (stated explicitly): physical boundary and corner points of the root and of `v`; the incoming seams of
   other depth-one vertices; the low spine itself.

No same-saSet simple connectivity, detector existence, full Casson, DET or Poincaré claim.

## Commits and receipts

| Commit | Content |
|---|---|
| `4ca97c376` | ACK; targets frozen byte-for-byte; environment |
| `b63503e8d` | `IncomingQuotient` (receipts `-001`, `-002` kept failures; `-003` passes) |
| `ed5838a6e` | `IncomingSeamChart` (`-001`, `-002`: identical passing builds; an accidental duplicate run) |
| `54e88c8ba` | `IncomingCrossing`, `IncomingCrossingAtlas`, `IncomingJunctionChart`, `IncomingJunctionOpen` |
| `46c23644c` | `IncomingCompat` |
| `9aefa02ef` | `IncomingAtlas`: `explicitIncomingAtlas_holds` |
| `4915eaee7` | `AuditIncomingAtlas`: gate over 305 declarations; transitive exclusion; raw consumer |
| this commit | This report and `MANIFEST.json` |

| Receipt | Exit | Notes |
|---|---|---|
| `SameSeamMeridianTarget-001`, `ExplicitIncomingAtlasTarget-001` | 0 | Frozen targets; olean and log equal the packet `-002` receipts. |
| `IncomingQuotient-001`, `-002` | 1 | Kept failures: elaboration of `explicitAttachMap_mem_boundary` arguments. |
| `IncomingQuotient-003` | 0 | |
| `IncomingSeamChart-001`, `-002` | 0 | Identical source, duplicate run. |
| `IncomingCrossing-001`, `IncomingCrossingAtlas-001`, `IncomingJunctionChart-001`, `IncomingJunctionOpen-001`, `IncomingCompat-001`, `IncomingAtlas-001` | 0 | |
| `AuditIncomingAtlas-001` | 0 | Prints the following: `EXPLICIT_INCOMING_ATLAS_PROVED_EXACT_FROZEN_TYPE`, `NO_NULLITY_FILLING_DEPTH_ZERO_MERIDIAN_OR_SIGNED_LINE_RESULT_IN_TRANSITIVE_CLOSURE`, `SAME_SEAM_MERIDIAN_NULLITY_DETECTOR_RANGE_CONTROLLED_CONTRACTION_NATIVE_CUT_OPEN_NOT_CLAIMED`, `INCOMING_ATLAS_ALL_OWNED_STD3_SAFETY_PASS` and `INCOMING_ATLAS_EXACT_RAW_CONSUMER_PASS`. |

All builds use official Lean 4.35.0 through `environment/build.py`, under the self-watchdog. The `LEAN_PATH` is this
scope's objects followed by the `actual_interior_child_line_nullity` path verbatim, read-only, with no dependency
rebuild. Development used scratch probes, which produced no receipts. Probe failures were fixed before the official
builds; none changed any mathematics:
- argument elaboration;
- an implicit sign;
- `set` versus a dependent source.
