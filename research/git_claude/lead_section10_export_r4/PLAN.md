# PLAN — what §10 H2 needs after the export moves to triad R4

LEAD-CL-S10-EXPORT-R4, 2026-11-13. **The original theorem is INCOMPLETE.** Statements only.
Lean names are in `Poincare4D.S10R4` unless qualified.

## 1. Decision on the old export

The OLD export (`Section10SkeletonR3.CanonicalPresentationR3`) should no longer be the H2 port.

- Compiled, supplier: `Section10Adapter.old_export_requires_corner_tangent`. The old record demands an injective
  derivative of every three-cell at every corner point.
- Compiled, this scope: `old_export_corner_germ_false`. An old export together with the chart-level corner
  configuration of a cancelling pair (`CornerGerm`) is contradictory.
- Not compiled: that every old export of a cancelling pair yields a `CornerGerm`. See REPORT §1 for the exact gap.

So the transfer is compiled conditionally and argued unconditionally. That is enough to move the port: the old
record can at best be inhabited by presentations with no three-handle corner inside a two-handle's free face, which
excludes every geometrically cancelling pair.

## 2. The revised port (frozen in `S10R4ExportTarget.lean`)

| New | Replaces | Change |
|---|---|---|
| `CanonicalPresentationR4 U` | `CanonicalPresentationR3 U` | An R4 `OneTriad4` on bundled intrinsic spaces plus ONE closed embedding `final : X → W U`. Stages are realized by `final ∘ characteristic inclusion` (`middleMap`, `initialMap`). |
| `PresentationExportR4 Q` | `PresentationExportR3 Q` | Same equations, read through the realization. `side_eq` becomes `side_empty : Z.side = ∅`. |
| `reindexedIncidenceR4`, `PresentationExportR4.boundary` | `reindexedIncidenceR3`, `.boundary` | Canonical incidence of the same R4 triad. |
| `ChunkProvenanceR4 E raw i C` | (new) | Names a stage of `R.exhaustion`, the chunk `z i`, the tail `raw.tailIndex i`, and slab incidence. |
| `BlueprintR4 E` | `BlueprintR3 E` | `Bexport4`, `Xexport4`, `Bprovenance`, `Xprovenance`; `raw`, `selectedIndex`, `selected_strict`, `index_eq` unchanged. |
| `BlueprintR4.BhandleTrace4` | `BlueprintR3.BhandleTrace` | Range of `final ∘ threeLayer.cells`. |
| `ExchangedBoundaryIdentificationTargetR4` | `…TargetR3` | Same statement on the new export. |

Universe note: `CanonicalPresentationR4`, `PresentationExportR4` and `BlueprintR4` live in `Type 1`, because the
export bundles its five spaces. Every target built on them is still a `Prop`.

## 3. What H2 must now produce (frozen OPEN statements)

1. `chunkExportTarget Q` — for each B_i and X_i: an R4 triad, its closed embedding into the SAME `W U`, the index
   equivalences, and the carrier/face/middle/sphere/tube/incidence equations. This is the typed adapter of the triad
   R3 review §3 item 1 together with the embedding half of item 2.
2. `chunkProvenanceTarget E raw i C` — the provenance half of item 2.
3. `emptySideTarget raw` — item 3. If Freedman's B/X chunks have a side, R4 needs a side-boundary extension first.
4. `classToTailTarget B` — item 4, first half: each legacy basis vector of the tail's relative third homology is the
   image of the canonical class lift of the same three-handle under the map induced by the same realization.
5. `ExchangedBoundaryIdentificationTargetR4` — item 4, second half (the six-dimensional comparison).
6. `H2ExportTargetR4 E` — a blueprint with 3 and 4. NECESSARY ONLY: the remaining blueprint meaning
   (`RemainingGeometryR3.blueprint`) is indexed by the old `BlueprintR3` and must be restated by the skeleton owner.

Upstream of all of these: a nonempty-handle `OneTriad4` (the cancelling-pair instance is being built elsewhere),
and the relative Morse provenance of the actual B/X chunks. Neither exists yet.

## 4. Consumers that must switch

Grep of the §10 sources (`lead_section10_skeleton`, `lead_section10_request_bridge`, `lead_h6_one_chunk`):

- **Reads inside the old export: only `Section10CanonicalR3.lean`.** `PresentationExportR3` (lines 42–57),
  `BlueprintR3.Bexport`/`Xexport` (73–74), `BlueprintR3.BhandleTrace` (85), `ExchangedBoundaryIdentificationTargetR3`.
  These have direct replacements above.
- **Indexed by `B : BlueprintR3 E` but reading only `B.raw`, `B.selectedIndex`, `B.index_eq` or `B.BhandleTrace`:**
  - `Section10PhasesR3`: `RawMiddleR3`, `PassNormalizationR3`, `RequestFamilyR3`, `ReturnedFamilyR3`, `PrescribedMotionR3`.
  - `Section10ActionR3`: `WhitneyActionR3`; `movedTrace`, `removed`, `added` use `B.BhandleTrace`; `CancelledChunksR3`.
  - `Section10SkeletonTargetR3`: `RemainingGeometryR3` (fields `blueprint` … `exchange_geometry`), `H2TargetR3` … `H6TargetR3`.
  - `Section10SkeletonR3`: `export_boundary_eqR3`, `characteristic_trace_nonemptyR3`, `blueprint_selected_tailR3`
    (R4 versions are proved in `S10R4Export.lean`).
  - Request bridge: `RawMiddle`, `PassNormalization`, `PostPassConfiguration`, `PostPassTowers`, `RequestFamily`, `withPostPass`.
  - H6: `ExchangedChunk`, `CertifiedChunks` and the one-chunk targets, through `I.removed`, `I.added`, `B.raw`.
  These need re-indexing by `BlueprintR4` and `BhandleTrace4`; their bodies do not otherwise change.
- **Unaffected:** `ChunkSystem`, `Itinerary`, `chunkTrajectoryBridgeTarget` (H6→H7), BG, PE, the terminal.

## 5. Suggested order

1. Skeleton owner: an R4 revision of Canonical/Phases/Action/Target that re-indexes by `BlueprintR4`. Mechanical.
2. Triad supplier: finish the cancelling-pair `OneTriad4`, then one `CanonicalPresentationR4` with a handle.
3. Decide `emptySideTarget` and the two design assumptions in `ChunkProvenanceR4` against Diagram 10.6.
4. Optional: compile the bare-record transfer (REPORT §1). It only strengthens the motivation; nothing depends on it.
