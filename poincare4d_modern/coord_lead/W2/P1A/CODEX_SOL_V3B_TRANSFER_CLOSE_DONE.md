# CODEX_SOL_V3B_TRANSFER_CLOSE — verification ledger

**Status: INCOMPLETE; unconditional frozen `hP1A_v3` is not established by this lane.**

The compiled root interface `cdxAstraV3B_hP1A_v3_of_pass2_supply` requires
`CdxAstraV3BPass2Supply`; the alternative
`cdxAstraV3B_hP1A_v3_of_v3b_supply_and_pass2` requires both the V3B
witness producer and the path-to-pass-2 theorem. Neither a conditional
adapter nor a local model is a proof of `hP1A_v3`.

## Work within the exclusive source prefix

1. `CdxSolV3B_01_TwoHitModelAndFiberInv4D.lean`: exact two-sided regular
   sine-strip framing with the full-width wall membership test, including
   opposite signs of the literal rotation at the two boundary edges.
   This addresses the possible normal-orientation degeneracy of using
   one common-sign rotation on both flanks.
2. `CdxSolV3B_02_ExteriorDonorSpliceAndTopCaps4D.lean`: relative
   receiving collars with the entire framed outer rim fixed, and a
   two-bank family retaining wall clearance, disjointness, local
   finiteness, and radius control.
3. `CdxSolV3B_03_MultiCrossingCloseHP1A_4D.lean`: complement of
   centered short wall segments and finite local chart assembly into
   `CdxAstraV3BStagePaths`.

These are sublemmas, not a complete Stage-2 assembly. The missing
geometric construction is the actual two-hit finger in the prepared
manifold with simultaneous source-to-receiver annular seam gluing,
full-fiber wall identification, clearance of all other bodies, and
the associated good child caps. It must yield the round-one V2 witness
for the exact Stage-2 branches; generic local charts do not themselves
supply those branches.

## Verification

Builds are invoked using `zsh ../tmp/lean_slot_exec.sh env PATH=... lake build ...`
as required. Target status and exact audit output will be recorded
after completion of the queued builds; the global slot pool is under
heavy concurrent load.

### Intermediate build observations

- The initial module 01 elaboration reported the permitted axioms for the smoothness theorem and the edge-rotation theorem, but the target failed at the radial excess proof and some inferred parameters. The source was corrected; the original partial audit is not a final module audit.
- The initial module 02 elaboration reported the permitted axioms for `cdxSolV3B_outerRim_buffer`. Its target failed at the receiving-rim equality orientation and the changed sibling donor allocation fields. Those were corrected to the actual `CdxAstraV3BAllocation` interface.
- The final target builds of modules 01–03 remain queued behind the shared slot limiter as of 08:31 GMT+8. No full target success has yet been verified.

### Current source hashes and theorem inventory (pending final build audit)

- `BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_01_TwoHitModelAndFiberInv4D.lean`
  - SHA-256: `178cac797853f7a86d56d68fe033a0c3320f569511b61b0eacaf821371fafa2b`
  - `Poincare4DModern.Core.cdxSolV3B_signedWallFrame_smooth`
  - `Poincare4DModern.Core.cdxSolV3B_signedWallFrame_excess`
  - `Poincare4DModern.Core.cdxSolV3B_signedWallFrame_mem_iff`
  - `Poincare4DModern.Core.cdxSolV3B_signedWallFrame_fiber_iff`
  - `Poincare4DModern.Core.cdxSolV3B_signedWallFrame_edge_rotations`
  - `Poincare4DModern.Core.cdxSolV3B_signedWallFrame_exterior`
  - `Poincare4DModern.Core.cdxSolV3B_signedWallFrame_injOn`
  - `Poincare4DModern.Core.cdxSolV3B_signedWallFrame_bij_fderiv`
  - `Poincare4DModern.Core.cdxSolV3B_smallPatchFrame_exact`
  - `Poincare4DModern.Core.cdxSolV3B_smallPatchFrame_clear_outer`

- `BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_02_ExteriorDonorSpliceAndTopCaps4D.lean`
  - SHA-256: `0365247911ce4c720af8c501aca504b4748f165879296da6182d350682cdcd11`
  - `Poincare4DModern.Core.cdxSolV3B_outerRim_buffer`
  - `Poincare4DModern.Core.cdxSolV3B_restrict_receiving_annulus`
  - `Poincare4DModern.Core.cdxSolV3B_actual_donor_relative_collar`
  - `Poincare4DModern.Core.cdxSolV3B_two_banks_with_relative_receivers`
  - `Poincare4DModern.Core.cdxSolV3B_join_incoming_to_receiver`

- `BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_03_MultiCrossingCloseHP1A_4D.lean`
  - SHA-256: `c89555964ff4982bc3885a3486212c056f3bdaa1e826b2179789430673e03199`
  - `Poincare4DModern.Core.cdxSolV3B_centerSegment_sub_closedBall`
  - `Poincare4DModern.Core.cdxSolV3B_segment_radial_exit`
  - `Poincare4DModern.Core.cdxSolV3B_ball_minus_segment_joinedIn`
  - `Poincare4DModern.Core.cdxSolV3B_stagePaths_of_segment_charts`
  - `Poincare4DModern.Core.cdxSolV3B_stagePaths_of_openBody_clear`
  - `Poincare4DModern.Core.CdxSolV3BSegmentCertificate.toStagePaths`
  - `Poincare4DModern.Core.cdxSolV3B_stagePaths_of_local_segment_tests`

## Deadline checkpoint (08:36 GMT+8)

All three requested source paths have been written under the exclusive prefix. Static source scan found no forbidden proof escape tokens. Final builds have been submitted with the required slot-controlled command, but the shared pool has remained occupied; no final successful target `.olean` or full clean axiom audit has been observed for these modules at this checkpoint. The earlier partial theorem-level output from failed builds is not a release certificate. The unconditional root theorem `cdxSolV3B_hP1A_v3_uncond` has deliberately not been declared.

Remaining critical obligation: instantiate the signed-wall model in actual selected crossing charts, construct jointly disjoint incoming framed annuli with exact seams into the actual donor receiving collars, and assemble all branches and their child caps into an unconditional round-one invariant supply. Only the prepared-manifold transfer and the completed mixed-pass consumer can imply the frozen root theorem.

## Final deadline audit (08:37 GMT+8)

The three SHA-256 checks above were independently re-read from the current
sources and match exactly. As of 08:37:37 GMT+8, no target `.olean` existed
for the three CdxSolV3B modules. All 22 explicit axiom-print directives
remain in the sources; the final compiler-generated audit is unverified.
The static forbidden-token scan remained clean. The sibling conditional
consumers `CdxAstraV3B_01B5_StagePathSupplyToHP1A_4D` and
`CdxAstraV3B_01H2_FiniteWallChartsToHP1A_4D` now have compiled
artifacts, but do not discharge the geometric Stage-2 supply.
No unconditional closure is claimed.

## Post-deadline read-only verification (08:38 GMT+8)

The stipulated 08:37 deadline has passed. The three source SHA-256 values
still match those listed above, and their 10/5/7 axiom-print directives
remain present. No forbidden proof-escape token was found in these sources.
The build tree contains setup JSON for 01 and 02, but no target `.olean`
for 01, 02, or 03. Thus neither a successful warning-free compilation nor
an exact final axiom set can be certified. The compiled V3B root adapter
continues to take a supply hypothesis; the actual prepared-manifold
transfer supplying the round-one invariant and Stage-2 paths is unproved.
No additional Lean source or frozen/sibling file was edited during this
post-deadline audit.

## Subsequent read-only status check (08:39:48 GMT+8)

All three source hashes again matched the ledger; no corresponding `.olean`
exists, and no live CdxSolV3B build was visible in the process listing.
The compiled `CdxAstraV3B_01B5` root consumer takes
`CdxAstraV3BControlledSupply`; the compiled `01H2` consumer takes
`CdxAstraV3BSupplyFor CdxAstraV3BFiniteChartInvariant`. Both still require
an actual Stage-2 producer (a V2 witness and branch geometry on the same
parametrization). Neither proves the root unconditionally. No declaration
of `cdxSolV3B_hP1A_v3_uncond` was found. The deadline has elapsed; no
further source edits or build submissions were made in this check.

## Subsequent read-only status check (08:41 GMT+8)

The three source hashes still match exactly, the forbidden-token scan is
clean, and no CdxSolV3B target `.olean` or unconditional root declaration
was found. A further compiled sibling consumer, 
`SwRootWire_04_EnrichedV3BControlledSupplyToHP1A_4D`, provides
`swRootWire_hP1A_v3_of_enriched_v3b_supply`. Its explicit hypothesis is
`SwRootWireEnrichedV3BControlledSupply`, which requires construction of
`S2_r1` and `CdxAstraV3BControlledInvariant` from the supplied halfway
Stage-1 and enriched separated-cap data. The compiled consumer does not
discharge that producer obligation. No final successful build or complete
compiler-reported axiom audit is available for modules 01–03. No Lean
source changes or new build submissions were made after the deadline.

## Final recheck (08:43:17 GMT+8)

The 08:37 deadline had already passed at the start of this recheck.
All three SHA-256 source digests above were reverified; their respective
axiom-print directive counts are 10, 5, and 7. No forbidden proof-escape
token or matching target `.olean` was found. The exact requested root
declaration remains absent. The latest compiled enriched root consumer
still requires `SwRootWireEnrichedV3BControlledSupply` explicitly
(specifically the actual common `S2_r1` and
`CdxAstraV3BControlledInvariant` for the given enriched separated caps).
This is not an unconditional proof. No additional Lean sources, frozen
files, or sibling files were edited, and no new builds were started after
the deadline.

## Recovery and final audit (08:54 GMT+8)

A later turn began after the deadline. It tested an alternative donor
receiving-side package using the compiled assigned-exterior-tube producer,
with both Round-1 radius bounds. The first target build failed with an
elaboration heartbeat timeout in a dependent record; the predicate-based
revision remained queued behind the occupied shared slot pool. Neither
candidate satisfied the release gate, so the queued retry was canceled
and the previous module 02 was restored byte-for-byte from the recorded
source and patch sequence. No unverified replacement theorem is retained.
The original three source files now have exactly the SHA-256 values in
the theorem inventory above (including restored module 02:
`0365247911ce4c720af8c501aca504b4748f165879296da6182d350682cdcd11`).
No frozen or sibling source was modified.

The latest compiled consumers include
`SwRootWire_03_V3BEndgameAdapter4D` and
`SwV3BGlue_03_SwAlphaBodyToControlledSupply4D`.
The latter converts a supplied V2 witness together with the four
full-width Stage-2 path invariants into the frozen root, but does not
construct that witness or those paths. At this audit none of the three
CdxSolV3B target `.olean` files exists, so none has a verified final
compiler axiom audit. The exact root
`cdxSolV3B_hP1A_v3_uncond` remains undeclared.

**Final outcome: not closed.** In particular, the assigned exterior
annulus ends at a retained-base fibre of radius greater than one, while
the donor receiving annulus begins at its own donor-chart rim.
The existence of those two annuli alone does not establish the
parametrized intervening splice, simultaneous clearance, or the
top-cap/round-one witness conditions. The remaining geometric supply
cannot be replaced by the compiled conditional adapter.

## Fresh sibling audit (08:56 GMT+8; deadline already elapsed)

A new compiled sibling, `CdxSolUltra_03_CloseEnrichedV3BSupplyToHP1A_4D`,
was examined read-only. It replaces the local exit-path premise by
convexity of the projected real-wall footprint and has a clean cached
compiler trace. Source SHA-256:
`10f02e334ecef8988555be664abf6012453fb14b5b039c14cc2c486cfa0c6942`.
Compiled SHA-256:
`136286ba9e01089d029e33f1e4a71de11d91ba97cd977e099928176f5a0541ae`.
Its trace reports `[propext, Classical.choice, Quot.sound]` for each of:
- `Poincare4DModern.Core.cdxSolUltra_exit_of_convexRealPatches`
- `Poincare4DModern.Core.cdxSolUltra_stagePaths_of_convexRealPatches`
- `Poincare4DModern.Core.cdxSolUltra_enriched_v3b_supply_of_convexRealPatchSupply`
- `Poincare4DModern.Core.cdxSolUltra_hP1A_v3_of_convexRealPatchSupply`

The last theorem explicitly takes
`hSupply : CdxSolUltraConvexRealPatchSupply`. Accordingly it does not
close the root. The also-compiled `SwAlphaBody_03` real-chart
height-one grope constructor explicitly requires full framed seam
gluing (`hseam_glue`), exact base/torus intersection
(`hbase_inter_torus`), and seam openness (`hseam_open`), alongside
the child-cap data. These are not consequences of the two assigned
donor annuli alone.

All three CdxSolV3B source hashes match the original inventory;
their 10/5/7 axiom directives remain present, the forbidden-token
scan is clean, and none has a target compiled artifact at this audit.
The shared build pool has ten occupied slots (load average above the
limiter threshold). The requested 08:37 deadline had passed before
this turn began, so no fresh post-deadline build or source edit was
started. The requested unconditional declaration is still absent.

## Fresh sibling interface audit (08:57 GMT+8; deadline elapsed)

Two additional compiled interfaces considerably narrow, but do not remove,
the producer obligation. These are read-only inspections of existing
compiler traces, not new target builds.

- `ChildALead_09_RealChartBHitFiberIffAndCollarSplice4D`:
  source SHA-256 `3d7ac47cda4e18d00a117ceba3c217880aa54e26e7625728d7942348b3a61c80`;
  compiled SHA-256 `efefbb35acf2889fac8f383bcafb7702d6f82039f220d7effad2f5e8e4fef1d6`.
  Its cached trace reports `[propext, Classical.choice, Quot.sound]`
  for all seven audited declarations, including
  `Poincare4DModern.Core.childALead09_realBHitWallFrame_fiber_iff_v6StepDKbB`,
  `Poincare4DModern.Core.childALead09_realBHitPatchFrame_exact_and_inj`, and
  `Poincare4DModern.Core.childALead09_globalSplice_realV6StepDKbB_v3b_invariants`.
  The last theorem preserves the outer collar and gives the global
  finite-segment locus and fibre equivalence, but explicitly takes
  an existing stage with patch equality (`hPatch`), splice-annulus
  wall clearance (`hSplice`), and external-map equality (`hExt`).
  It does not produce that stage.

- `SwMultiGlue_01_DisjointSupportCrossingIter4D`:
  source SHA-256 `b478453643aaf10b2f0dbd74d5cb43cbd2d8d8bba4014d5661bcfe4675f7e30a`;
  compiled SHA-256 `f97875a1c5ec81e8b79aa4f65f04d1a65c1d5dcfb5f4cddf2586a2a2f34c69cb`.
  Cached trace is clean and reports `[propext, Classical.choice, Quot.sound]`
  for `Poincare4DModern.Core.swMultiGlue_fin_crossing_v3b_package`
  and the four other audited declarations. The package already
  carries out disjoint-support iteration and path connectivity,
  assuming a family of actual regular framed discs `W_step` satisfying
  the relative agreement, derivative, fixed-obstacle clearance and
  fibre/exit conditions. It does not construct those local steps.

- `SwV3BGlue_01_SwarmToAstraV3BBridge4D`:
  source SHA-256 `da07c95c42d91a2c87e63477e037274c2e96807a4820f238c2bf7336905fec1e`;
  compiled SHA-256 `d519ab0d4088008511fa6941c71bc3bcad6efc96569fbfe0de2c44d4059f48d1`.
  Its cached trace reports `[propext, Classical.choice, Quot.sound]`
  for `Poincare4DModern.Core.swV3BGlue_hP1A_v3_of_stagePathsSupply`
  and all eleven other axiom-print declarations. The exact remaining
  premise of this bridge is `SwV3BGlueStagePathsSupply`: for the
  given prepared inputs, supply the same Stage-2 handoff, a
  `V0Round1WitnessV2`, and the full-width `CdxAstraV3BStagePaths`
  for every A and B branch.

This gives an explicit next proof target, not an unconditional root
proof. In particular, the two actual-source local framed steps and
their donor/seam/top-cap realization must be produced before the
compiled iteration and root bridges can be invoked. No fresh target
build was started after the stipulated deadline. The three exclusive
sources are unchanged, SHA-256 digests still match the original
inventory, and none has a target `.olean`. The forbidden-token scan
is clean. The requested zero-premise root theorem remains absent.

## Reissued task audit (08:59 GMT+8; deadline already elapsed)

The reissued request arrived after the hard 08:37 GMT+8 deadline. The
three exclusive Lean files still match the SHA-256 digests in the
inventory above, with no forbidden proof-escape token found and no
matching `.olean` artifact. No definition/theorem named
`cdxSolV3B_hP1A_v3_uncond` was found. The shared slot pool remained at
10 occupied slots, with 15-minute load average 45.74, so no new
post-deadline build was submitted.

A read-only inspection of the newer `SwV3BSub32_02_ControlledSupplyTopDown4D`
source shows a particularly precise split of the remaining geometric
producer into `SwV3BSub32P1_ParBodyStages sep` (actual regular stages
with full-width wall paths, exact own-stage seam, pairwise body and
obstacle clearance, and body-radius bound) and
`Nonempty (SwV3BSub32P2_ParTopCaps sep B1)` (good, finite-double-point
caps attached to those very same stages, including open-cap clearance
from every body). Its source-level endpoint
`swV3BSub32_hP1A_v3_of_enriched_P1_P2` still explicitly assumes
`SwV3BSub32EnrichedP1P2Supply`. There was no corresponding compiled
`.olean` at the time of inspection; this is an interface observation,
not a verified new theorem or an axiom audit. The newer compiled
`Cdx24_105_Pass01BoxGuardAssembly4D` concerns pre-Stage-1 guard
construction, not either of these Stage-2 producer obligations.

No source file (exclusive, frozen, or sibling) was edited on this
reissued audit. **Root status remains INCOMPLETE**: the actual
source-to-donor framed splice and same-stage cap family have not
been supplied, and the three local candidate modules have not
passed their final compiler release gate.

## Reissued request checkpoint (09:01 GMT+8)

The stated hard deadline (08:37 GMT+8) predates this invocation. A
read-only recheck confirmed all three source digests above, the 10/5/7
axiom-print counts, absence of forbidden proof-escape tokens, and absence
of all three target `.olean` files. The compiled
`CaseASep_08B2_CoveredLiftAndSeparation4D` adds a covered/uncovered
separation result, not the actual Stage-2 body-and-cap producer.
`SwV3BSub32_02_ControlledSupplyTopDown4D` still had no target compiled
artifact. The zero-premise declaration remains absent. No source was
changed or new build started on this expired-deadline invocation.

## New compiled transfer-building-block audit (09:02 GMT+8)

Two sibling modules gained compiled artifacts at 09:01. Their cached
compiler traces each report exactly `[propext, Classical.choice, Quot.sound]`
for the theorem below, with no warning/error in the cached trace.

- `CdxAstraV3B_02D_ActualSelectedCrossingCharts4D`
  - Source SHA-256: `149e6dddfa8a0b263f16153c25d8e1e2ef2a936d9d1aa97035200baca274a5bf`
  - Compiled SHA-256: `4049d0fac50959a4eecf97a76f39448b4ed42e3364f0f92256fe49d7941d5e1a`
  - `Poincare4DModern.Core.cdxAstraV3B_actual_selected_clean_chart`:
    constructs an actual two-plane chart on the selected source
    crossing, including the self-hit case and exact removal of all
    other core sheets from the chart. It does not construct a wall
    crossing or the modified framed stage.

- `CdxAstraV3B_02G_CountableExteriorTubeFamily4D`
  - Source SHA-256: `cca92500472f16637a0fbffe7de889abb907a9f4d4e595cd273a088bc7236642`
  - Compiled SHA-256: `420821cbf29e27f1daf06eedac83229cc7741ae7ac85547a261e02f48c54cb2c`
  - `Poincare4DModern.Core.cdxAstraV3B_disjoint_halfway_exterior_tubes`:
    constructs a countable pairwise-disjoint regular annulus family,
    locally finite under the finite-per-base hypothesis, with core-rim
    endpoints in the halfway neck and retained fibre, prescribed closed
    obstacle and Stage-1 clearance, and loop-fill diameter control.
    The endpoints are core-rim equalities: they do not by themselves
    identify the full source and receiver framings near the seams or
    imply the tighter round-one body/top-cap radius constraints.

These are useful producer-side progress, not the missing unconditional
Stage-2 supply. The remaining bridge must construct the actual framed
two-hit splice from these chart and exterior tubes, prove the V3B
full-width fibre invariant on the resulting complete stages, and
supply the same-stage top caps and V2 round-one witness. The newest
guided-transfer source `CdxAstraV3B_02R` was also inspected; no
corresponding compiled artifact was present at this audit.

As of 09:02, the three exclusive source hashes and 10/5/7 axiom-print
counts remain unchanged, the forbidden-token scan remains clean,
and no target `.olean` exists for any of the three. The requested
unconditional declaration is still absent. The deadline elapsed
before this invocation, so no new target build or Lean source edit
was initiated. Only this permitted ledger was updated.


## Active no-deadline transfer pass (2026-12-08, 09:29 GMT+8)

The user explicitly lifted the 08:37 cutoff. This section supersedes earlier deadline-based inactivity notes. Root status remains **INCOMPLETE**; no unconditional root theorem is claimed. Only the exclusive source prefix and this ledger were written (apart from normal build products).

### 06_FramedExteriorStripRims4D

Full framed exterior-strip rim identities, including both transverse coordinates, and a uniformly clear radial shell in actual retained-base coordinates.

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_06_FramedExteriorStripRims4D.lean` (9699 bytes)
- Source SHA-256: `578ed5e735ebb00ce4dcf93c21adf3451413bbb7b7e41e2a9aab16e6a3728a9f`
- Compiled .olean SHA-256: `9991d33fa5a0d174e5d41f79ad70c8e5efa5cece944bb3ca2f42deca71105d68`
- Successful mandatory wrapper build, zero target-module warnings/errors; forbidden-token scan clean.
- `'Poincare4DModern.Core.cdxSolV3B_exterior_strip_radius' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'Poincare4DModern.Core.cdxSolV3B_raw_base_annulus_full_rims' depends on axioms: [propext, Classical.choice, Quot.sound]`

### 07_FullFramedHalfwayExterior4D

Exact halfway-neck inverse chart on every framed rim point, with the incoming center ray and prescribed retained donor pole preserved; positive normal thinning of a regular annulus.

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_07_FullFramedHalfwayExterior4D.lean` (12735 bytes)
- Source SHA-256: `28300aae3040c3b5373ecbd6036bae1ebc52cf0d7131bd86cfcc7e2b67bceb45`
- Compiled .olean SHA-256: `cea81ddf1356ae9f8c601fe91720640eb7d6b06b585a44aee3409162731125a0`
- Successful mandatory wrapper build, zero target-module warnings/errors; forbidden-token scan clean.
- `'Poincare4DModern.Core.cdxSolV3B_regularAnnulus_thin_normal' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'Poincare4DModern.Core.cdxSolV3B_halfway_neck_full_rims' depends on axioms: [propext, Classical.choice, Quot.sound]`

### 08_FramedExteriorTwoBanks4D

Countable simultaneous full-framed exterior tubes on both fixed donor banks, pairwise disjoint and locally finite, individually avoiding the full B wall, Stage-1 bodies, and all thinned donor bodies.

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_08_FramedExteriorTwoBanks4D.lean` (13748 bytes)
- Source SHA-256: `bcc9d0973cf4b829922d5a3bf37173aea108538d0f67277994e799864456e343`
- Compiled .olean SHA-256: `2803c9af95c9b37132b212b7697b80db5f5d95f37fcfc3a24f0eabbe9012c3f7`
- Successful mandatory wrapper build, zero target-module warnings/errors; forbidden-token scan clean.
- `'Poincare4DModern.Core.cdxSolV3B_disjoint_fullFramed_exterior_tubes' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'Poincare4DModern.Core.cdxSolV3B_actual_twoBank_fullFramed_tubes' depends on axioms: [propext, Classical.choice, Quot.sound]`

The full framed neck-to-retained-base exterior tube producer is now present; its outer endpoint is NOT the thinned donor receiving rim. No full source-to-donor connector or actual real-wall patch was inferred merely from the endpoint formulas.

## Continued verified build results (2026-12-08 09:45 )

### 04_SimultaneousGuidingChords4D

Actual finite-per-partner parallel direction selection, disjoint clean guiding chords, and locally finite rooms for all selected crossings.

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_04_SimultaneousGuidingChords4D.lean` (20123 bytes)
- Source SHA-256: `f0d1525c86c3d08f713cf2c189bacc2a040dfc446125a45fc9ce45e8a670f673`
- Compiled .olean SHA-256: `d3a607f5be8b15e01f8bcbea9ddae477b30011bf26a3e7aee569bbab22bc6edb`
- Successful mandatory wrapper build; zero target-module warnings/errors; forbidden-token scan clean.
- `'Poincare4DModern.Core.cdxSolV3B_parallel_direction' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'Poincare4DModern.Core.cdxSolV3B_parallel_chord_exit' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'Poincare4DModern.Core.cdxSolV3B_crossing_preimages_of_selection' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'Poincare4DModern.Core.cdxSolV3B_actual_parallel_directions' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'Poincare4DModern.Core.cdxSolV3B_partner_injective' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'Poincare4DModern.Core.cdxSolV3B_actual_disjoint_guiding_chords' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'Poincare4DModern.Core.cdxSolV3B_actual_guiding_chord_rooms' depends on axioms: [propext, Classical.choice, Quot.sound]`

### 05_SimultaneousGuidingTubes4D

Actual regular injective full-width guiding tube rooms with a positive closed reserve, and exclusion of a literal own-boundary center target for a self-hit.

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_05_SimultaneousGuidingTubes4D.lean` (9011 bytes)
- Source SHA-256: `a5004cd9a53aaf26913286123d2be30d6aab2faaf19fe535c013d30729b90a68`
- Compiled .olean SHA-256: `3d5f0e270d5ed205ce49d8575eb58e547ecd84ab0543b77cfeb9af6e32413c1c`
- Successful mandatory wrapper build; zero target-module warnings/errors; forbidden-token scan clean.
- `'Poincare4DModern.Core.cdxSolV3B_actual_simultaneous_guiding_tubes' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'Poincare4DModern.Core.cdxSolV3B_self_partner_own_boundary_forbidden' depends on axioms: [propext, Classical.choice, Quot.sound]`

### 09_VerticalMeridianBandFactory4D

Vertical retained-base meridian band factory with arbitrarily small positive width and disjoint bands.

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_09_VerticalMeridianBandFactory4D.lean` (8670 bytes)
- Source SHA-256: `10bc3e1ae4d016f822242424ee5e6fd2b45e6fc45fcdc0fc46573fe16cc5a3b3`
- Compiled .olean SHA-256: `dfdb3c403370892b5aa22c0eeb8b68b1a86e350e99897528d041b2bdca32da18`
- Successful mandatory wrapper build; zero target-module warnings/errors; forbidden-token scan clean.
- `'Poincare4DModern.Core.cdxSolV3B_raw_vertical_meridian_band_factory' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'Poincare4DModern.Core.cdxSolV3B_vertical_bands_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]`

### 10_DonorWallTargetPaths4D

Parallel attachment lies in the prepared wall family; the donor zero-normal torus core avoids both prepared walls.

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_10_DonorWallTargetPaths4D.lean` (7737 bytes)
- Source SHA-256: `3d81978d00fd73683c2ce1135975fdd797c1648b8030f70ba0fe46f81b9a73fb`
- Compiled .olean SHA-256: `e94b4f67a00a9d2d754d7d49a0a57ac3db32fc746042202c5225e77b049e956c`
- Successful mandatory wrapper build; zero target-module warnings/errors; forbidden-token scan clean.
- `'Poincare4DModern.Core.cdxSolV3B_parallelBdry_sub_allCapBdy' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'Poincare4DModern.Core.cdxSolV3B_liftedDonor_core_clear_allCapBdy' depends on axioms: [propext, Classical.choice, Quot.sound]`

### 11_ActualDonorWallArc4D

Actual selected crossing to the assigned donor B attaching-core point through the controlled body room; original source attaching boundary and Whitney obstacle are avoided, but clearance from the other Stage-1 bodies and B wall during transportation is not claimed.

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_11_ActualDonorWallArc4D.lean` (7957 bytes)
- Source SHA-256: `a82a1843cee27fc58718784785e6cd6349c52963e5a22edcfe3b79ba90e3ecc8`
- Compiled .olean SHA-256: `64387ee59418562cd900b6a9dff2a1d03ecc6cc607bf45d374b3168acee8f67a`
- Successful mandatory wrapper build; zero target-module warnings/errors; forbidden-token scan clean.
- `'Poincare4DModern.Core.cdxSolV3B_assigned_pole_to_wallB_core' depends on axioms: [propext, Classical.choice, Quot.sound]`
- `'Poincare4DModern.Core.cdxSolV3B_selected_to_donorWallB_core' depends on axioms: [propext, Classical.choice, Quot.sound]`

### 12_SourceLocalWallCenterTransfer4D

Simultaneous source-local transport to the actual fresh signed-wall central point with all retained partner fibers and outer collars kept literally fixed, positive body control, local finiteness, and distinct selected center images.

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_12_SourceLocalWallCenterTransfer4D.lean` (9546 bytes)
- Source SHA-256: `b5aad28b358eb73f60586e8ac78d1113a9431721fadd056668639efd02a1cf9c`
- Compiled .olean SHA-256: `bb3dda674d1b46f4069d085a548a1810f5aaa0d4a8c7285a191e16d57336d5b4`
- Successful mandatory wrapper build; zero target-module warnings/errors; forbidden-token scan clean.
- `'Poincare4DModern.Core.cdxSolV3B_actual_sourceLocal_wallCenter_transfers' depends on axioms: [propext, Classical.choice, Quot.sound]`


### 13_ActualWallCenterAndTwoFlanks4D

Actual center of every selected crossing on the fresh real B wall and its two flank sites at the two assigned donor poles, on a single source-local capped family. Retained partner fibers and outer collars fixed, round-one body bound and locally finite frame family. This is a three-marked-point result with exact parameter offsets, not a full `hPatch_realChart` or a proof of wall-clear transport.

- Source: `BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_13_ActualWallCenterAndTwoFlanks4D.lean` (17340 bytes)
- Source SHA-256: `cad9e92cf15a75a00499dd67c3bc31682cdb13947be50d8ebf56eb78c10a6dda`
- Compiled .olean SHA-256: `c2405168e64b2acd7cda612d09e42ed438838827aa0d90b082c1526cc88b03a1`
- Successful mandatory wrapper build, zero target-module warnings/errors; forbidden-token scan clean.
- `'Poincare4DModern.Core.cdxSolV3B_actual_wallCenter_and_twoFlank_transfers' depends on axioms: [propext, Classical.choice, Quot.sound]`

## Latest exact closure audit (2026-12-08 09:46 )

**INCOMPLETE — 23 standard-three declarations in 10 newly compiled exclusive modules (04–13).** All ten target compiler traces were audited for warnings/errors and the exact standard-three dependency list; all ten source scans are clean and each source is under 30 KB. No `Final.Frontier_Swarm_V15` import was added. Modules 01–03 are the older, unchanged candidate files, not part of the new verified set.

- Link A: actual disjoint guiding chords and full regular guiding-tube rooms; actual source-local wall-center and both flank pole transfers, including the self-hit case. These prove neither a source-local real-wall chart identity over the full signed wall segment for every normal parameter, nor full-width B-wall clearance on the transition annulus and all remaining source points. A single center equality does not supply a two-hit patch.
- Link B: full-frame halfway exterior rims and countably simultaneous disjoint tube banks, including clear radial meridian-band factories. The omitted implication is the actual framed annular join from the excised source flank to the chosen donor receiving collar (with a common smooth seam germ and body/top-cap avoidance). A full-frame exterior rim identity at retained-base coordinates is not by itself a receiving-rim identity.
- Newly compiled sibling `SwP1Wire_01` supplies paired quarter-bends and a full-fiber half-offset A/B contact test. Its quarter-bend lift takes extended torus-domain and injectivity hypotheses; its contact test is not a construction of the required modified cap. `CdxAstraV3B_02X` supplies an absorbed receiving collar, not the matching actual source rim. `SwV3BSub32_02` gives the certified downstream conditional producer contract. These are consumed or audited without substituting a hypothesized patch for existence.
- Requested `cdxSolV3B_hP1A_v3_uncond : Poincare4DModern.Core.hP1A_v3` has not been established. No statement or compiler trace is represented as an unconditional proof of that target. The remaining proof is geometric rather than a missing downstream import or a compiler warning.
