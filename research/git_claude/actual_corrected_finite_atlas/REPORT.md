# REPORT — CL-ACTUAL-CORRECTED-FINITE-ATLAS

Contract: integration `0db6e4bc9`, `coord/lead/tasks/CL-ACTUAL-CORRECTED-FINITE-ATLAS/TASK.md`. Author: Claude-Q,
branch `agent/claude-q`, exclusive scope `research/git_claude/actual_corrected_finite_atlas/`.
Commits: ACK `de103627c`, freeze `230343ac2`, proof `23a1f4c23`, then this report/handoff.

## Result

The frozen target `Poincare4D.ActualCorrectedFiniteAtlasNext.correctedFiniteAtlasTarget` (sha `1bab24ed`) is PROVED:
`Poincare4D.ActualCorrectedFiniteAtlasProof.correctedFiniteAtlasTarget_holds`. Its axioms are
`[propext, Classical.choice, Quot.sound]`. The producer is compiled through the frozen raw consumer `@exactRaw`
(raw sha `a0a48433`).

```
∀ n sign count childSign (x : CoreFramedTubeBridge.CorrectedNext sign count childSign),
  ∃ e : OpenPartialHomeomorph (CorrectedNext sign count childSign) (EuclideanHalfSpace 4),
    x ∈ e.source ∧ HalfSpaceBoundaryRestriction.Compatible e
      (ActualCorrectedAttachmentBoundary.retainedBoundary sign count childSign)
```
This covers EVERY quotient point: all `n` (including 0), all child counts (including zero-kink children), the strict
seam AND the normal-radius rim. There is no supplied atlas, model homeomorphism, collar certificate or
boundary-correctness hypothesis. `retainedBoundary` is root's literal definition (`ec859a7d3`), imported and not
redefined.

Consequences, derived in the same scope from the producer:
- `chartedSpace`: the standard chosen `ChartedSpace (EuclideanHalfSpace 4)`;
- `isManifold_zero`: `IsManifold (𝓡∂ 4) 0`;
- `manifoldBoundary_eq`: `(𝓡∂ 4).boundary = retainedBoundary`, the SAME set;
- `manifoldInterior_eq`;
- `secondCountableSpace`.

The gate restates them together as `gate_consequences`.

## Evidence

| module | role | receipt | source sha | olean sha |
|---|---|---|---|---|
| CorrectedFiniteAtlasTarget | frozen target | -001 exit 0, 0 warnings | 1bab24ed | 136dcdd5 |
| CorrectedFiniteAtlasRaw | frozen raw consumer | -001 exit 0, 0 warnings | a0a48433 | 6cdc0f95 |
| CorrectedAtlasParent | explicit-tube collar, common parent box | -001 exit 0, 0 warnings | d417fe40 | fa49d6cd |
| CorrectedAtlasChild | child twist on the window | -001 exit 0, 0 warnings | dd7473d8 | 447fd918 |
| CorrectedAtlasCommon | checkpoint (b) | -001 exit 0, 0 warnings | 8ad94600 | 4cc1dc98 |
| CorrectedFiniteAtlas | checkpoint (c): cover, target, consequences | -001 exit 0, 0 warnings | e05b2c7c | f9ae8862 |
| GateCorrectedFiniteAtlas | strict gate | -001 exit 0, 0 warnings | 569e9cd5 | 86ab531a |

- Environment sha `06a0ae9c…`: own objects, then the EXACT 35-entry `LEAN_PATH` of root's
  `actual_corrected_attachment_boundary`, read-only.
- Watchdog: 600 s / 8 GiB. Peak probe RSS was 3.96 GB.
- Pins are in `SUPPLIER_PINS.json`: 22 supplier objects, including root's `CorrectedBoundaryMain`/`Core`/`Target`
  and every canonical object behind a gate `USES` line.

Gate results:
- **ALL156**: 156 owned declarations in 7 modules (Target 2, Raw 1, Parent 71, Child 28, Common 20, Proof 32,
  Gate 2), all with TRANSITIVE std3 axioms. No owned axiom; no unsafe, partial or implementedBy declaration.
- The producer's constant closure has 44,356 constants. It contains no unsafe constant and no
  regular-neighbourhood, collaring or transversality theorem name.
- **USES**: `explicitAttachMap`, `correctedChildMark`, `retainedBoundary` and root's `injective_parentMark` and
  `childMark_mem_kept_iff`/`parentMark_mem_kept_iff`; both tube interiors
  (`ExplicitPeriodicTube.isOpenEmbedding_interiorTube`, `BoundaryPeriodicTube.isOpenEmbedding_interiorTube`); the
  inward collar `isOpenEmbedding_collarToSpace` and `inwardCollar_mem_boundary_iff`; `markingTwist_normal`;
  `OpenAdjunctionCoordinates.isOpenEmbedding_map`; `FiniteKinkAttachmentAtlas.exists_model_chart` and
  `oldModelHomeomorph_boundary_iff`; `ActualAttachmentBoundary.exists_compatible_chart`;
  **`AttachmentEdgeAtlas.edgeModel`**; `FiniteKinkBoundary.exists_chart`; `AdjunctionOffTrace.point_cases`.
- **AVOIDS**: the old finite atlas `FiniteKinkAttachmentAtlas.exists_compatible_chart`, its `commonNewMap` and
  `physicalBoundary`, the old chosen finite tubes `FiniteKinkActualChildren.attachMap`, and `reparamHomeomorph`.
- All 11 development probe runs, 4 of them failing, are in `build/probes/` (see `PROBE_PROVENANCE.md`).

## Mathematical route

1. **Two tubes, one collar, never identified.** The explicit periodic tube and the OLD chosen tube
   (`BoundaryPeriodicTube.tube`, a `choose`) are different maps; only their core circles agree. Both have
   open-embedded interiors in the same inward-collar side of the single-generator plumbing. So each gets genuine 4D
   collar coordinates through the SAME `GlobalPlumbingInwardCollar.collarToSpace`, with boundary exactly `time = 0`:
   `explParentCoordinates` for the explicit tube, and canonical `ActualAttachmentEdge.parentCoordinates` for the old
   one.
2. **Common parent box.** A single radius `ρ = min(R_old/ratio_old, R_expl/ratio_new) > normalRadius` is fixed. The
   box `loopCircle × ball(ρ) × Time` maps by two radial scalings into the old collar and into the explicit collar.
   It is cut to the open set where both side conditions hold and where the explicit point lies in the existing
   common quotient coordinates of `FiniteKinkPlumbing.Space sign`. The whole closed torus, **rim included**, is in
   the box because `ρ > normalRadius`. The mark equations are:
   - `parentOldSigma_mark`: the canonical `oldParentMark`;
   - `parentNewMap_mark`: the literal `parentMark (explicitAttachMap sign count)`. Its core, `newPoint_mark`,
     holds by `rfl` against `ExplicitFiniteGeneratorTubes.oldTube`.
3. **Child twist, absorbed by reparametrization.** The corrected marking is `outerMark ∘ markingTwist`, and the
   twist rotates the normal disk by `phase(θ)^correction`. `windowTwist` extends the SAME circle factor radially over
   the canonical outer window: it fixes the base and rotates the normal disk.
   - `windowTwist_mark` is the exact pointwise equation on the torus.
   - The twisted child map keeps the window boundary `‖x‖ = outerRadius ∨ ‖w‖ = N` exactly.
   - The twist enters the NEW side only; the old side keeps the canonical raw child mark.
4. **Checkpoint (b).** `CommonAdjunction` (canonical child window ∪ my parent box, along the whole trace) has two
   actual open embeddings, both from `OpenAdjunctionCoordinates.isOpenEmbedding_map`:
   - `commonOldMap` into the canonical old model;
   - `commonNewMap` into `CorrectedNext`.

   `common_boundary_iff` is the whole-source boundary formula against root's `retainedBoundary`. It is assembled from
   root's own mark lemmas and the canonical old ones. `rim_open_neighborhood` states the rim case explicitly: at
   `‖a.2.2‖ = normalRadius`, the trace point lies in the OPEN range of `commonNewMap` and on `retainedBoundary`.
   **No missing producer was exposed.**
5. **Checkpoint (c).** Trace charts are the canonical single-generator charts, edges included (`edgeModel` is in the
   closure), transported along `oldModelHomeomorph ∘ commonOldMap` and `commonNewMap`. Off-trace charts are the
   original finite blocks' own boundary atlases, transported along the generic off-trace open embeddings. The
   corrected child trace has the same range as `outerMark`, because the twist is bijective.
   `AdjunctionOffTrace.point_cases` gives the full cover.

The packet pitfalls are respected:
- The old and explicit tubes are never identified, and no trace-only reparametrization is used to identify parent
  images (`reparamHomeomorph` is absent from the closure).
- Strict-normal openness is not used for the rim; the rim is inside the open common box.
- The twist is absorbed by an actual window reparametrization with pointwise equations.
- There is no supplied ambient extension or diffeomorphism.

## Read set (packet only)

- Root `actual_corrected_attachment_boundary`: REPORT, Target, Core, Main, NEXT_LEAF and HANDOFF.
- Canonical `FiniteAttachmentAtlas` and its chain: Boundary/OffTrace/CommonAdjunction/ParentCommon/
  OpenAdjunctionCoordinates/ChildOuterModel/ParentTubeRescaling, ActualCollarCoordinates, the tube files
  (Explicit*/Boundary*Tube), and the twist (`FiniteCorrectedOuterMark`, `FiniteOuterTorusTwist`).
- `actual_corrected_child_collar` (Target): read. Its collar is not imported; the canonical window plus the
  explicit twist was the shorter route.
- `actual_parent_port_collar`: I read the `wideBoundaryChart` producer it imports
  (`actual_stage_spine_relative_collapse/source/ActualAttachingTubeRadius.lean` and `ActualAttachingTubeChart.lean`),
  not the parent-port Target itself. `wideBoundaryChart` is a 3D BOUNDARY chart, not a 4D neighbourhood, so it was not
  needed here; root uses it for openness inside the boundary.
- `actual_two_block_seam_neighborhood`: only its source listing was inspected; it was not read further or imported. Per
  the packet it is strict-normal only.

No whole-repository scan.

## Not claimed (remaining inputs, named honestly)

- Piecewise-smooth mapping-cylinder structure, annular shadows, and a prescribed Kirby zero-framing (no framing
  identification is made; the corrected twist is only absorbed topologically).
- The full actual Stage, Freedman 1982 Lemma 4.3/4.4, DET, the SAME-W product and the original theorem.
- This is a TOPOLOGICAL `IsManifold (𝓡∂ 4) 0` structure (C⁰ charts) on the finite corrected attachment. No smooth
  structure is claimed.
- No overall completion percentage.
