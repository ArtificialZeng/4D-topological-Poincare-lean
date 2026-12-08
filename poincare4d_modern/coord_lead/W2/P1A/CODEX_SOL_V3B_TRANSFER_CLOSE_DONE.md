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
