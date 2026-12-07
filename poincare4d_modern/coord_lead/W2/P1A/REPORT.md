STATUS: REDUCED (3 residuals: P1ACassonSequentialPendingHyp, P1AWhitneyCompletionHyp_piece, P1AStage4TorusAttachments_piece)

## Pause handover — LEAD decision 18 (stopped 2026-12-05 14:51:24Z)

Work stops after the already-written current block is checked, per binding
LEAD decision 18. No new residual is adopted during the pause. The actual
acceptance file remains the exact three-hypothesis reduction; its last
single-target verification was `build-accept-pause.log` (3731 jobs,
exit 0, only `[propext, Classical.choice, Quot.sound]`). No unconditional
closure is claimed. Frozen target is the adopted `hP1A_v3` in
`Core/TwoScaleProp16InterfaceV3_4D.lean:103`. Frozen interfaces untouched.
The three internal proof workers have finished their current blocks and
stopped; FAB1, A3, A4 have independent lane reports/handovers.

### Open acceptance residuals (exact definitions)

| Name | Definition | Current missing mathematical operation |
|---|---|---|
| `P1ACassonSequentialPendingHyp` | `Core/BKKPR15_16Stage3SequentialPendingCancellation4D.lean:20` | One complete actual selected-label cancellation including finite stationary F clearing. The selected global family, compact support choice, pre-F triple clearance, local full-guide G move, exact actual sphere paste and signed deletion, and cardinal descent are proved. |
| `P1AWhitneyCompletionHyp_piece` | `Core/BKKPR15_16Stage4PieceV3Handoff4D.lean:126` | Actual disc-disc Whitney family + smooth outer collar/punctured Clifford torus, genuine meridian-to-dual pipes, contractions, cap clearance, relative excision and all Q producer fields. A4 owns it until its run ends, then decision 16 transfers to P1A. |
| `P1AStage4TorusAttachments_piece` | `Core/BKKPR15_16Stage4PieceV3Handoff4D.lean:29` | Actual controlled torus chart/seam gluing at the selected punctures, second-stage attachments and final fresh dual. A3 owns it until its run ends. A free-band replacement with proved separated-base geometry compiles but is **not adopted** in the acceptance during this pause. |

### New mathematics compiled in the final block

All log names below are relative to this report's directory; names of
modules begin `Poincare4DModern/Core/BKKPR15_16`, end `4D.lean`.
Each printed theorem has only the three standard axioms (or fewer).
These are actual Lean proofs, not hypotheses or claims of producer closure.

| Module stem | Main compiled theorem(s) / effect | Successful log |
|---|---|---|
| Stage3PendingObstacles | `exists_pending_guide_protection`, `active_core_avoids_pending_obstacle`, `mixedCut_eq_labelPoints` — fixed compact LF individually protected guide neighborhoods; closed foreign pending union; exact source cut | build-Stage3PendingObstacles-2.log |
| Stage3PendingGeometry | `Stage3PendingGeometry.initial`, `finite_current_strict_hits`, `of_supported_edits` — actual ready geometry, carrier, diagonal, fixed guide protection, F incidence, transversality and no foreign sheet triple; finite current intersection sets on compact remainder | build-Stage3PendingGeometry-6.log |
| Stage3PendingProtectedStripAgreement | `rebasePendingOfProtected_arcs_eq`, `rebasePendingOfProtected_stripCore_eq` — exact current source arcs and narrowed strip equations | build-Stage3PendingProtectedStripAgreement-6.log |
| Stage3ActiveCleanAxisRebase | `exists_current_clean_source_margins`, `exists_current_clean_equal_source_margins` and exact current pending rebasing from clean axial source germs; no full old strip assumption after the F push | build-Stage3ActiveCleanAxisRebase-3.log |
| Stage3ActiveAxisSourceGerms | `raw_core_germs_of_source_supports`, `clean_axes_of_new_bad_source_exclusion` — source-local rather than ambient support suffices for unchanged guide germs | build-Stage3ActiveAxisSourceGerms-3.log |
| Stage3ActiveAxisStripAgreement | `rebasePending_stripCore_eq_of_raw` — exact full narrower actual strip equality | build-Stage3ActiveAxisStripAgreement-3.log |
| Stage3LowerPushOffIsolatedSource | `exists_fig15_9_lower_diffeo_isolated_source_4d`, `fig15_9_push_disc_off_whitney_isolated_source_4d` — removes one transverse W-F branch, actual opposite FF hit signs, two-sided compact support, protects complete upper guide; crucial far-annulus exclusion in previously chosen source radius | build-Stage3LowerPushOffIsolatedSource-1.log |
| Stage3StationaryDoubleObstacle | `stage3DiscDoubleImage_closed`, `image_avoids_discDoubleImage`, `whole_core_avoids_discDoubleImage`, `lower_axis_off_spheres` — old FF locus closed by LF, lower Whitney boundary off every sphere except endpoints | build-Stage3StationaryDoubleObstacle-2.log |
| Stage3StationaryClearingInduction | `CoreEditSupported.trans_union_p1a`, `stage3StrictDiscHits_finite_of_sheetHits`, `stage3_finite_stationary_clearing` — actual *finite* local measure descent once one labelled F push is given, aggregating compact supports, exact mixed labels/signs, diagonal, G and fixed F indices | build-Stage3StationaryClearingInduction-2.log |
| Stage3TriplePointsRelativeGerms | `CleanWhitneyState.split_one_triple_point_preserving_germs`, `eliminate_whitney_triple_points_preserving_germs_4d` — relative old/new exact protected hit germs | build-Stage3TriplePointsRelativeGerms-1.log |
| Stage3CleanActualHitRecovery | `CleanWhitneyState.recover_actual_hit_geometry`, `weakenObstacle` — original tagged F/G hit transversality, exact clearance, finite sets and no W self-DP at sheet hits | build-Stage3CleanActualHitRecovery-1.log |
| Stage3PreFTripleClearance | `exists_stage3_preF_triple_clearance` — actual cleaned and rebased active W, genuine collar; same foreign hits/germs, transverse and selfDP-free at actual sheet and foreign hits; control/local normal support, both actual guide sheets | build-Stage3PreFTripleClearance-1.log |
| Stage3NonincidentDiscObstacle | `stage3NonincidentDiscObstacle_closed`, `captures`, `disjoint`, `eq_of_incident_edits` — exclude current nonincident discs before cleaning W, so subsequent F pushes retain original compact control envelope | build-Stage3NonincidentDiscObstacle-1.log |
| Stage3ActualMasterLocal | `exists_stage3_actual_master_local` — actual post-F-clearance local Whitney move, all exact labelled exterior and foreign source charts, compact protected support, full smooth homotopy, all signed self/exterior intersection sets and no triples, actual no F, actual stationary G exterior | build-Stage3ActualMasterLocal-5.log |
| Stage3ActualMasterPaste | `Stage3ActualMasterLocalOutput.exists_next_balanced_state` — actual smooth framed sphere pasted, global F unchanged, exact mixed deletion of the original two target labels, all FF/GG/FG invariants, diagonal and tracked envelope; no fake local source count | build-Stage3ActualMasterPaste-6.log |
| Stage3ActualMasterForeignGeometry | `Stage3ActualMasterLocalOutput.foreign_hit_no_triples`, `foreign_hit_transverse_after_paste` — actual model→pasted sphere derivative transport, exact no foreign triples | build-Stage3ActualMasterForeignGeometry-2.log |
| Stage3ActiveCurrentGenericity | `Stage3PendingGeometry.collar_boundary_in_current_union`, `active_current_genericity_of_hit_agreement` — exact transport of actual current sheet-hit genericity, finite sets and original envelope incidence after reciprocal clearance | build-Stage3ActiveCurrentGenericity-6.log |
| Stage3PendingGeometryModelFinish | `stage3_pending_geometry_local_of_model` — actual global pending W transverse and no-triple clauses from moving model patch, exact stationary germs and foreign hit classification | build-Stage3PendingGeometryModelFinish-5.log |
| Stage4V3ManifoldMeridianTransport | `exists_smooth_convex_compression_v3`, `exists_regular_sphere_manifold_transport_v3` — entire compact frame fixed under smooth convex compression, transport sphere along local chart on an arbitrary smooth M | build-Stage4V3ManifoldMeridianTransport-2.log |
| Stage4V3GermExtension | `exists_v3_compactly_supported_germ_extension` — actual smooth compactly supported correction of a local transverse germ | build-Stage4V3GermExtension-2.log |
| Stage4PieceCrossBandNecessity | `preparedThinMap_fixed_extended_band_v3`, `stage4_piece_requires_extended_band_pairwise_v3` | build-Stage4PieceCrossBandNecessity-2.log |
| Stage4PieceCrossBaseThinning | `Q.protected_band_subset_collar`, `Q.exists_disjoint_free_thinned_bases` | build-Stage4PieceCrossBaseThinning-1.log |
| Stage4PieceCrossBaseFamily | `Q.exists_collar_safe_thinning_at_v3`, `baseFamilyBoundedAt_v3`, `Q.exists_disjoint_base_families_v3` | build-Stage4PieceCrossBaseFamily-1.log |
| Stage4PieceCrossPrepared | `Q.nonempty_separatedBaseFamilies`, `stage4_v3_of_crossPrepared_torus`, `p1a_reduction_v3_crossPrepared` | build-Stage4PieceCrossPrepared-1.log |

### IN PROGRESS, NOT COMPILED

Fresh-object check after final serial builds. Every active P1A source
below is intentionally left in place, with no admitted proof; a draft
without an object is **not proved** and is not imported by the current
acceptance. The first two are the current unfinished local blocks.

| File stem (same Core/BKKPR15_16 prefix, 4D.lean suffix) | Exact unfinished declaration / error location and next action |
|---|---|
| Stage3StationaryLowerSetup | `exists_stationary_lower_setup` line 87 onward, most proof drafted. Last `build-Stage3StationaryLowerSetup-2.log`: line 256 unresolved unqualified `stripClock` and `endParam`, then linarith; use fully qualified names or the already compiled `D.lower_axis_off_spheres`. Line 283/284 exact chart-lift source substitution leaves a `sheetCore ... (Sum.inl ...)` goal. No object. This selects actual isolated moving-source ball, finite Z, closed obstacle and compact source coverage; finish before applying the lower primitive. |
| Stage3PendingGeometryActualMaster | `stage3_pending_geometry_local_of_actual_master` line 32 onward; `build-Stage3PendingGeometryActualMaster-3.log`, line 76 redundant `exact` after rw closes goal; line 99 explicitly type both pairs in `L' × Euc 2` before the subtype-tag inequality. Consumes the compiled model-finish theorem + actual master foreign geometry and exact sphere paste. No object. |
| Stage3CleanActualTaggedSources | `exists_clean_actual_whitney_state_with_tagged_sources` line 27; older full-rho aggregate, last build3 stopped at ExternalSourceHits dependency (now compiled); superseded by compiled CleanActualLocalGuideSources. No need to build for actual master. |
| Stage3FullGuideActualSphereMove | `Stage3MixedWhitneyArcs.exists_actual_sphere_move_full_guides` line 43–188; never built, superseded by compiled ActualMasterLocal + ActualMasterPaste. |
| Stage3FullMasterForeignTransport | `stage3_full_master_foreign_hit_geometry` l36 and `stage3_foreign_transverse_actual_moved_sphere` l139; old build2 failed Fin.addCases expected-type elaboration; typed ascriptions patched but not rebuilt; superseded by compiled ActualMasterForeignGeometry and ModelFinish. |
| Stage3MovingGuideOldHits | `sphereStripParam_not_crossBad` l24, `sphereStripParam_old_mixed_hit` l38, endpoint l80, GG l96; never built, duplicate of compiled MovingStripOldLabels. |
| Stage3PendingDiscIncidence | `PendingDiscHitAgreement` l29, `pendingDiscHitAgreement_of_supported_edit` l39, original incidence l61, nonincident union l77/l81/l88 and envelope l100; never built, superseded by compiled PendingGeometry and NonincidentDiscObstacle. |
| Stage3PendingFiniteHits | `stage3_pending_strict_hits_finite` l26; never built, superseded by compiled PendingGeometry.finite_current_strict_hits. |
| Stage4V3PatchClearance | Drafts `v3_meridian_patch_misses_own_caps` l20, `v3_full_clearance_of_closing_parts` l72, `v3_meridian_patch_misses_old_collar` l133, never built; independent later GeneralPatch/GeneralDual are compiled. |
| Stage4MeridianClosure | Previous wave legacy file, attempt `build-meridian.log` fails already at l95, 210, 225 etc, 100-error cap; not used by current V3 proof. New actual meridian model, full local height-two witness, transport and V3 exact dual interface replace this route. A3 owns remaining real tubing geometry. |

Independent lane files at this check: FAB1's
`BKKPR15_16Stage3_FAB1_StationaryFBranchPush4D.lean` still has no object;
see their own report for exact proof status. A3 and A4 were still running
in their last handovers; A3's `_A3_UnitHandleGrope4D` is now being
extended (fresh object temporarily unavailable at this check, previous
version built and used by the local model); A4's `_A4_CliffordModel4D`
unbuilt. These are other lane-owned files and are not edited or built
by P1A while those lanes work. Use their final HANDOVER and REPORT
for the true final object state. `BKKPR17_18PushOffApply4D` lies outside
our write domain, see P1B. No frozen file touched.

### Cross-band issue and compiled repair (not yet adopted)

The old fixed `Q.bandStart` profile is already identity for
`‖u‖ >= (1 + 2*a)/4`, which may be below the outer half band. If
two retained full-width bands collide there outside the maximum hole
radii, the old torus residual implies their disjointness regardless of
how small the chosen rho. This necessary condition is compiled. There
is **no fully instantiated Q countermodel** here; do not report the
old fixed-band residual FALSE on this evidence alone. The stronger
free-threshold construction does prove actual pairwise-separated base
families for every admissible selected puncture family: choose
`Q.bandStart k < a' k < 1/2`, retain the prescribed collar exactly,
choose positive width bounds, and place the full retained base images
inside pairwise disjoint compact LF controlled N. No arbitrary global
chart or arbitrary OG is used. The additive alternative residual
`P1AStage4TorusAttachments_crossPrepared` at
`Core/BKKPR15_16Stage4PieceCrossPrepared4D.lean:60` chooses the
puncture sizes, geometrically separated actual base family, normal
thinning and the actual torus/stage2/fresh-dual data. It feeds the
same `hP1A_v3` through the compiled reduction at line 155.
This is the preferred resume route for A3, subject to lead gate;
**the current Accept/P1A remains the old three names above**.

### Single next step upon resumption (hardest Casson residual)

Complete **one actual stationary F clearance step** from the existing
`Stage3StationaryLowerSetup` and FAB1 signed state conversion:
the selected strict W-F hit is *not* a mixed FG crossing. Use the
compiled `exists_fig15_9_lower_diffeo_isolated_source_4d` with the
actual earlier selected source ball, finite forbidden Z and closed
obstacle (all G, actual FF double locus, all other ext patches, far
lower strip/annulus, foreign W and protected guides), then
`replaceDiscByGlobalDiffeoOnBall`. The higher-level
`fig15_9_push_disc_off_whitney_isolated_source_4d` additionally asks
`IsClosed K_D`; the frozen input may not give `IsClosed K` itself
(only K ∪ all boundary regions), so use the compiled low-level
primitive with closed total obstacle and its disjoint support, rather
than assuming K closed. Preserve exact other strict W tags/germs, no
new W hit, separately record closed source support missing all active
and pending axes; new FF pair lies off the guide axis because the
moved branch no longer meets W at all. FAB1 exact FF signed family
bookkeeping + `Stage2BalancedDETData.after_signed_local_edit` gives
the new state with identical mixed points and signs. Apply the
compiled `stage3_finite_stationary_clearing`. This is the single
next local output needed before applying the already compiled actual
G master/paste and pending geometry update.

Detailed assembly after that step: take fixed guide N and E via
`exists_pending_guide_protection` and `T.control_envelopes`;
ready = `Stage3PendingGeometry T N`. Active reciprocal clearance
preserves all actual sheet hits, then `exists_stage3_preF_triple_clearance`
clears W self-DPs at all actual hits without changing foreign W; guard
against nonincident F (compiled closed union). Current clean source
margins are regenerated after F clearing using compiled axis germ and
bad-point lemmas. Rebase pending D on subtype L preserving exact
pairs/signs; narrow W collar over current strips. Apply
`exists_stage3_actual_master_local` with foreign maps indexed by
L\{k}, then `exists_next_balanced_state` and foreign hit geometry.
The fixed protected guide neighborhoods and aggregate supports feed
`Stage3PendingGeometry.of_supported_edits`; actual deleted cut is
`D.labelPoints k` by `mixedCut_eq_labelPoints`. `T.PendingLabelCancellationRule`
then follows with exactly this reachable state predicate. The compiled
`singleCancellation_of_pending` and LF iteration give Casson
geometric duals. Do not enlarge the input radius or introduce an
extra acceptance hypothesis without actual new proof.

A4 and A3 should be taken over only after their respective lane
handover reports indicate the session ended, under decision 16:
use their compiled modules, never edit stopped A-lane files. A3's
`BKKPR15_16_A3_Height2Model4D` is compiled and already used by the
concrete local smooth model witness; A4's relative excision model
and disc Whitney family (latest A4 report) are compiled. Full Q and
family non-vacuity are still open. P1C's pre-contraction torso request
is plausible but requires final tubing/body/cap clearance, not merely
Q.private_hit_room; communicated at 14:33Z. No cross-lane type changed.

## Current acceptance — exact selected sequential pending-label cancellation

Compiled 2026-12-05 14:09Z:
```lean
theorem Poincare4DModern.Accept.p1a_closed
    (hCasson : Poincare4DModern.Core.P1ACassonSequentialPendingHyp)
    (hWhitney : Poincare4DModern.Core.P1AWhitneyCompletionHyp_piece)
    (hTorus : Poincare4DModern.Core.P1AStage4TorusAttachments_piece) :
    Poincare4DModern.Core.hP1A_v3
```
Proof `p1a_reduction_v3_sequential_pending hCasson hWhitney hTorus`.
Exact audit:
```
info: Poincare4DModern/Accept/P1A.lean:10:0: 'Poincare4DModern.Accept.p1a_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (3731 jobs).
```
Log `build-accept-v3-sequential-pending.log`. Three actual local producer
residuals remain. A9 and P1B notified by FRONTIER line. No unconditional claim.

### Milestone 14:34Z — actual model-patch geometry and non-vacuity

The remaining three statements and the acceptance type are unchanged.
The following actual new lemmas are compiled, each with only the three standard axioms:

* `Stage3PendingArcRebase4D`: fixed original source charts, exact
  pending-pair restriction and rebasing (build-Stage3PendingArcRebase-3.log).
* `Stage3ForeignWhitneyPatches4D`: exact locally finite foreign W–W
  source patches, compact exclusion set, smooth local extensions
  (build-Stage3ForeignWhitneyPatches-4.log).
* `Stage3PendingActiveWhitneyClearance4D`: selected active W reciprocal
  clearance against all current pending foreign self-double points while
  preserving exact current sheet hits and collar equations
  (build-Stage3PendingActiveWhitneyClearance-1.log).
* `Stage3ExternalSourceHits4D`, `Stage3CleanExternalMerge4D`,
  `Stage3FullMasterSourceClassification4D`, `Stage3CleanActualLocalGuideSources4D`,
  `Stage3ThinCleanSupport4D`: exact actual original and foreign source
  classification, merged balanced external patches, isolated protected
  compact support, actual broad stationary F/G guards. Builds 3, 5, 4, 3, 4 respectively.
* `Stage3SphereModelBalance4D`, `Stage3PatchTripleAndExternal4D`,
  `Stage3MovingStripOldLabels4D`: both model sphere sign transports,
  local→global triple clearance, exact two old mixed labels and no GG
  source on the moving rectangle. Builds 5, 6, 2 respectively.
* `Stage4V3FullLocal_NonVacuity4D` and `Stage4V3ModelNeighborhood4D`:
  explicit nonempty actual Euclidean smooth height-two grope with
  root transverse sphere, product patch, normalization and neighborhood
  geometry (imports A3's compiled Height2Model and UnitHandleGrope;
  builds 1/1). This is a local geometric witness, not yet the full
  prepared Q / global producer witness.

LEAD decision 16: A3/A4 still running at the last 14:26Z handover.
Their completed objects are preserved; on a lane's stop P1A takes its
remaining piece under a new suffix, not by editing its files. FAB1
continues the selected stationary F push, with current exact support and
label-preserving edit contract. A3/P1C notified that Q's original
pre-contraction capped torus may be reserved at q, but its clearance
from newly attached grope pieces must actually be proved.

Current unbuilt steps: exact model master record/paste; pending protection
and old→edited strip rebasing, current reachable W geometry; pre-F
self-double/foreign clearance and finite stationary F clearing;
actual master-to-next-ready state. These are not new acceptance
hypotheses. A3/A4 selected Whitney and tubing remain separate producers.
The internal audit identified a potential retained full-width transition
band collision for fixed Q.bandStart; active proof of choosing a larger
effective start a' < 1/2 via compact/LF separation underway without
changing the accepted V3 target.

### Newly proved Casson mathematics

- `Stage3SequentialWhitneyFamily4D` gives well-founded actual choice of every W,
  all prior compact W cores as finite smooth extra probes, with avoidance of
  original strict sheet-hit and previous transverse pair-hit points. Thus whole
  genuine sheet genericity, pairwise W-W transversality, no W-W-original-sheet
  triple or distinct W-W-W triple. `exists_stage3_sequential_mixed_whitney_family`.
  `Stage3ForeignWhitneyHits4D` derives finite foreign hit sets and provides
  `exists_p1a_initial_sequential_whitney_family`, with all exact initial radii.
  Both compiled, standard axioms. `Stage3WhitneyExtraProbes4D` and
  `Stage3WholeWhitneyExtra4D` proved full finite extra probe construction.
- `Stage3PendingPairBookkeeping4D` proves exact original two-point labels
  `pendingMixed_univ`, disjoint labels, `pendingMixed_remove`, and
  `singleCancellation_of_pending`: a local actual cancellation of a chosen
  pending W label, deleting exactly its two source crossings, implies the
  old global `SingleCancellationRule` with exact cleaner-pair preservation and
  fixed carrier support. No new pairing of remaining labels, no assumption of
  finite global index set. This and sequential selection yield the new exact
  residual `P1ACassonSequentialPendingHyp` (one local pending label), replacing
  the old arbitrary inner-only `P1ACassonPreparedActualCancellationHyp`.
- `Stage3SupportedSignedEdits4D`: closed-support actual core germ equality,
  exact signed decomposition of supported deletions/insertions,
  `Stage2BalancedDETData.mixed_signed_edits_of_disc_edit` proves unchanged
  all mixed source points, all their signs and distinguished flags during
  stationary F pushes, and supported no-triple lemma. PASS.
- `Stage3SphereStripPatchTransport4D`: actual spherical parameter chart
  global diffeo (explicit inverse), smooth current sphere strip with full
  regularity, constant orientation factor on whole moving source patch,
  injective-image signed-set transport. PASS.
- `Stage3MovingSphereMixedDeletion4D`: exact global mixed signed deletion
  from actual old patch containing just its two target points and new patch
  disjoint all discs, preserving every retained sign/germ and distinguished
  diagonal. `Stage3MovingSphereGGBookkeeping4D`: actual local moving/exterior
  and moving/moving balanced sets suffice for all global GG signed edits,
  proving swapped order via even dimension, disjoint exact decomposition and
  all unchanged old signs. Both compiled.
- `Stage3PreserveTransverseAvoidPoints4D`, `Stage3AmbientWhitneyPostcomp4D`,
  `Stage3ReciprocalPointClearance4D`, `Stage3ActiveWhitneyReciprocalClearance4D`
  give actual locally supported ambient regular change of active W preserving
  existing transversality and exact original core germs, with both ways of
  avoiding foreign self-double points/active self-double hits. All PASS.
- `Stage3TriplePointsAvoiding4D`: actual finite Whitney triple splitting
  avoiding extra closed obstacles and retaining surviving values.
  `Stage3FullGuideEnvelope4D`: broad actual original F/G guide capture.
  `Stage3TwoScaleMoveFullGuides4D` **strengthened master**
  `whitney_move_twoScale_core_full_guides_with_homotopy_4d` compiled,
  resolves width circularity: full original broad F clearance, stationary G
  collision only at exactly the moving coordinate, strict external/self
  hit interior, with actual smooth frame homotopy and balanced local crossings.
- Actual tagged source patches and source-cover geometry, excluded-source
  closed obstacles, and current-state protected guide rebasing in progress.
  FAB1 (decision 10) assigned stationary F branch push using actual Fig15.9
  theorem, root owns moving G assembly and global readiness. A4 (13:02/14:02)
  audit of repaired Q zero defects, plans actual excision, model and Whitney
  producer; A3 assigned actual final torus and upper stages.
- Concrete local model: `v3_meridian_euclidean_nonvacuous` explicit smooth
  regular full-frame sphere, exact product patch, offpatch/positive-positive
  support; chart transport and normal reparam, actual normalized A3 genus-one
  root meridian with full protected-collar clearance; exact inward collar
  normalization; all PASS. General arbitrary embedded exact product patch
  yields local trans/sign/unique/higher clearance and `ofGeneralProductMeridians`.
  Full V3/OG and Q nonvacuity still mandatory, not yet claimed.


## Previous acceptance — decision 9 corrected selected-output certificate

Exact compiled statement (2026-12-05 13:35Z):
```lean
theorem Poincare4DModern.Accept.p1a_closed
    (hCasson : Poincare4DModern.Core.P1ACassonPreparedActualCancellationHyp)
    (hWhitney : Poincare4DModern.Core.P1AWhitneyCompletionHyp_piece)
    (hTorus : Poincare4DModern.Core.P1AStage4TorusAttachments_piece) :
    Poincare4DModern.Core.hP1A_v3
```
Proof `p1a_reduction_v3_piece hCasson hWhitney hTorus`. Exact audit:
```
info: Poincare4DModern/Accept/P1A.lean:10:0: 'Poincare4DModern.Accept.p1a_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (3707 jobs).
```
Single target build, `build-accept-v3-piece.log`. No claim of closure. All
three actual producer residuals remain; none discharged merely by a repair.

### Decision 9 repaired geometry and new proved mathematics

* `BKKPR15_16Stage4RelativeCollarExcision4D`: `P1ARelativeCollarExcision.exists_disc_move`
  pastes actual local relative disc maps in pairwise disjoint LF selected charts,
  with compact supports missing the boundary, preserving the obstacle and avoiding
  every closed outer half. Each point changes in at most one chart.
  `P1ARelativeCollarExcision.one_connected` derives controlled global filling by
  a three-link chain, not an assumed global filling. PASS.
* `BKKPR15_16Stage4PiecePrepared4D`: new producer-owned
  `P1APreparedStage3Output_piece` on actual genuine input at
  `p1aPieceInputRadius η = p1aPreparedGeometricRadius (stage4PieceRadius_A3 η)`.
  S, transverse surface, contraction and cap pairing at the fine piece scale;
  actual smooth model/caps, private nonzero hit, central-core/full-width band
  clearances, foreign/full collar avoidance, local relative excision in place
  of C.ray. `toOG`, `inner_subset`, `inner_clearance` prove the literal OG
  geometry, global complement and cap-scale weakening. PASS.
* `Stage4PiecePunctures4D`: `P1APreparedStage3Output_piece.exists_whitney_punctures`
  chooses punctures avoiding the private hit q while eliminating every Whitney
  coincidence, by positive bounds from distances to q and central margin. PASS.
* `Stage4PieceBase4D`: `P1APreparedStage3Output_piece.exists_collar_safe_thinning`
  proves a common positive normal width on central compact core away from old
  closed own half and LF closed foreign collars; full-width protected band
  already clear. `exists_thinned_base` gives actual injective regular chart.
  Both PASS build-Stage4PieceBase-2.log.
* `Stage4PieceTorus4D`: `P1APunctureChoice_piece.baseFamily` takes minimum of
  both thresholds; `P1ATorusChartPieces_piece.tubing` assembles actual base
  and selected torus charts. `Stage4PieceInward4D` proves exact closed collar
  matching and normalized holes. `Stage4PieceV3Handoff4D`:
  `stage4_v3_of_piece_torus`, `p1a_reduction_v3_piece` prove exact adopted V3
  at the actual finer existential input with no scale enlargement. All audits
  only [propext, Classical.choice, Quot.sound]. A3/A4 producer geometry,
  actual torus and final fresh dual remain.

### Casson and former unbuilt files

* `Stage3SphereAndArcs4D` now builds (3197 jobs, build-Stage3SphereAndArcs-1.log).
  Split actual sphere patch `replaceSphereByMovedPatch4D` (full regularity),
  arc avoidance of finite disjoint embedded discs in D² and S², and
  disjoint-open disc pasting all standard axioms.
* `Stage3LowerPushOffAvoidUpper4D`: actual Fig15.9 stationary-disc push off
  strict lens, compact support avoiding upper G arc and closed obstacles,
  exact two opposite-sign points, control, boundary-safe framing and
  pointwise support. PASS build-LowerPushOffAvoidUpper-1.log.
* `Stage3LocalEditBookkeeping4D`: `Stage2BalancedDETData.after_signed_local_edit`
  derives all invariant fields from exact signed finite edits, fixed diagonal
  labels, boundary-safe tracked carriers and no triples. `SignedLocalReplacement.balanced`,
  `delete_pair`, exact signed cardinal decrease. PASS build-Stage3LocalEditBookkeeping-3.log.
* `Stage3WholeBandWhitney4D`, `Stage3TransverseTransport4D`, `Stage3OuterSlotTransverse4D`,
  `Stage3WholeWhitney4D`, `Stage3FiniteWhitneyHits4D`, `Stage3FiniteWholeWhitney4D`,
  `Stage3WholeWhitneyFiniteChoice4D`, `Stage3ActualHitPatches4D`: full actual strict
  interior genericity including transition band/twist slots; old points/guide
  avoidance, finite actual source-label hits, isolated smooth external hit
  patches without duplicated sphere hemisphere charts. All PASS.
* `Stage3CarrierInterior4D`, `Stage3WhitneyBoundaryCore4D`,
  `Stage3SelectedWholeWhitneyFamily4D`, `Stage3NarrowWhitneyFraming4D`:
  selected LF whole generic W family, actual guide clearance from foreign W,
  compact carrier interiors, simultaneous normal/top narrowing with exact same
  cores and collar. All PASS. Next sequential W-W genericity and W-W-F/G triple
  avoidance (agent), exact clean state from finite hit patches (agent),
  signed local F push and G sphere replacement (root).
* A3 owns torus, A4 owns Whitney completion, root owns Casson and interface.
  Decision 8 concrete nonempty witnesses still in progress in parallel.

### Residuals found false: new evidence

See existing section below for the two arbitrary-OG models. The former Q
also imposed contradictory radial geometry for intersecting distinct F' cores.
A4's `preparedStage3Output_disjoint_distinct_disc_cores` in
`BKKPR15_16_A4_PreparedObstruction4D` compiled (A4 build-obstruction-8.log,
standard axioms). Actual selected Whitney output cannot be required to produce
that record for intersecting clean F' families. New Q removes C.ray, derives
controlled global filling from a local escape certificate (still actual
producer work). A3's fixed-base obstruction and inadequate scale ladder are
addressed by the new positive thresholds, puncture choice, and Q fields.
These repairs do not change adopted V3.

## Previous acceptance milestone — adopted V3, finer initial scale

LEAD decision 5 (11:59Z; P1A SIGN 12:29Z, P1B consumer compiled) is adopted. The exact current acceptance is:
```lean
theorem Poincare4DModern.Accept.p1a_closed
    (hCasson : Poincare4DModern.Core.P1ACassonPreparedActualCancellationHyp)
    (hWhitney : Poincare4DModern.Core.P1AWhitneyCompletionHyp_fineTorus)
    (hTorus : Poincare4DModern.Core.P1AStage4TorusAttachments_v3) :
    Poincare4DModern.Core.hP1A_v3
```
Proof: `p1a_reduction_v3_fine hCasson hWhitney hTorus`. Exact successful audit:
```
info: Poincare4DModern/Accept/P1A.lean:10:0: 'Poincare4DModern.Accept.p1a_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (3700 jobs).
```
Log build-accept-v3-fine.log. The refined Casson residual is a SINGLE
local cancellation step on the chosen smooth, framed and oriented mixed Whitney
family, with actual inner genericity for real F/G sheets and old double-point and
guide-arc avoidance. Its support carriers and compact locally finite envelopes
are determined from the original geometry. Stage2, global mixed pairing, actual
arc/collar/Whitney disc preparation, finite inner iteration and outer locally
finite stabilization are compiled. The transition band is being removed from
the remaining geometric hypotheses (whole-band gluing theorem itself now
compiled). Actual localized finger pushes, sphere patch and their sign/clearance
bookkeeping are not yet completed.

Stage4: the selected puncture centres and positive size bounds, regular normal
thinning, exact closed inward seam match, inverse smooth puncture normalization,
strict puncture clearance and controlled compact union (actual grope + fresh
framed dual) neighborhoods are all proved. A fresh transverse sphere of the
FINAL grope is required, not the earlier Q.contraction (BKKPR pp.235–237,
Remark16.3). The exact nine V2 fields and all V3 handoff fields follow from
actual selected `P1AStage4FreshDualData` and the torus/upper-stage construction.
No arbitrary OG universal residual or assumed neighborhood.

Decision 7: A3 owns the prepared stage4 producer, A4 the Whitney completion.
All earlier named Props retained for them. New exact A3 target
`P1AStage4TorusAttachments_v3` announced at 12:41Z; A4's current `P1AWhitneyCompletionHyp_fineTorus` uses actual fine Casson output and includes CrossGeneric,
BadCentral and BandReady. A3 at 12:47Z compiled a fixed-base clearance
necessity and exact scale obstructions; these show this selected-output
certificate still requires strengthening (actual core and protected-band
collar clearance, fine piece and cap triviality scales). The old residual names
must remain; further internal repair must proceed with A3/A4, not over arbitrary
Q. A4 is also investigating a possible structural defect of the inherited
radial complement certificate. No claim these residuals have been proved.
Decision 8 requires concrete nonempty non-vacuity witnesses of prepared Stage3
and V3; A3 and A4 are working on these and P1A is auditing full V3 geometry.
Current reduction remains checkpoint until those types are validated/repaired.

### Newly verified principal declarations and exact build evidence

* `BKKPR15_16Stage3TwoScaleMove4D` former unbuilt master:
  `whitney_move_twoScale_core_with_homotopy_4d`,
  `whitney_move_twoScale_core_4d` compiled and audited (build-two-scale-move-4.log,
  build-two-scale-move-audit.log). Actual 2-scale immersed Whitney move on a
  clean prepared patch, signed external and self crossing balance, smooth
  homotopy with matching collar, finite signed pairs and zero triple points.
* `Stage3MixedWhitneyArcs.exists_oriented_controlled_collar_on_strips`,
  `exists_oriented_framedWhitneyDisc_on_strips` (build-oriented-strips-3.log)
  remove both endpoint sign hypotheses using exact affine and reflected sphere
  orientation transport.
* `exists_stage3_finite_surface_probes`,
  `exists_stage3_finite_double_point_probes`,
  `Stage3MixedWhitneyArcs.exists_finite_guide_arc_probes` (build-finite-probes-2.log)
  enumerate actual nearby sheets/old double points/curves on a compact control
  slab. `Stage3MixedWhitneyArcs.exists_framedWhitneyDisc_with_actual_probes`
  (build-actual-probes-1.log) certifies actual inner region.
* `exists_p1a_initial_mixed_whitney_family_with_actual_probes` and
  `exists_stage3_selected_mixed_whitney_family_with_actual_probes` (build-selected-actual-family-1.log):
  real simultaneous selected W family, actual inner genericity and anchored
  envelopes (no full-band claim). `Stage3SingleMixedCancellation.cancelPair`,
  `stage3_iteration_plan_of_single_mixed_cancellation` (build-single-cancellation-2.log)
  finite descent on actual excess intersection cardinality before the outer
  LF schedule.
* `Stage3SelectedMixedWhitneyFamily.pairSupport_track`,
  `exists_single_cancellation`,
  `p1a_casson_geometric_fine_of_prepared_single` (build-prepared-local-cancellation-1.log)
  derive the full iteration from the individual move and the actual selected
  support and envelope construction. `p1a_casson_geometric_fine_of_prepared_actual`
  (build-actual-local-cancellation-1.log) supplies real inner-region genericity
  simultaneously. The input scale chosen is `p1aPreparedGeometricRadius`,
  nested with enough headroom for two Whitney circle/filling operations;
  `p1aPreparedCassonRadius` is much finer than the older Casson radius.
* `exists_stage3_disc_pair_strips` (build-disc-strip-routing-4.log) routes
  both sides of each remaining disc pair, finite actual incidence and retained
  dual-parameter avoidance (A4 can reuse).
* `FramedWhitneyDiscOnCollar4D.exists_rebased_upper_as_lower`
  (build-reversed-whitney-3.log) reflects and rebases an actual Whitney lens,
  choosing a smaller regular collar and preserving its ambient carrier.
* `Stage3MixedWhitneyArcs.exists_open_collar_capture`
  (build-collar-capture-2.log) selects local ambient open neighborhoods of the
  actual arcs to capture the original sheets. `stage3_exists_isolated_boundary_neighborhoods`
  and `stage3_exists_relative_carrier_thickness` compile
  (build-collar-isolation-2.log).
* `exists_framed_whitney_disc_on_collar_with_band_4d` compiles
  (build-whitney-glue-band-1.log), genuinely chooses the perturbation and
  intermediate band avoiding a given closed probe obstacle, with the original
  boundary collar fixed; further exact sheet capture is being assembled.
* `P1APreparedStage3Output.exists_thinned_base` (build-prepared-base-3.log),
  `P1ATorusChartPieces.tubing` (build-prepared-torus-2.log),
  `Stage1PuncturedTubing.exists_diskReparam_inwardMatch`,
  `P1ABaseFamily.closed_inward_match`,
  `P1ATorusChartPieces.exists_final_inwardMatch` (build-v3-inward-2.log).
* `exists_stage4_grope_neighborhoods_withDual`,
  `assemble_twoScale_prop16_2_gropes_v3` (build-v3-neighborhoods-1.log);
  `stage4_v3_of_selected_torus` (build-v3-torus-1.log);
  `P1BGeometricHandoffV3.ofEnlargedInput`,
  `p1a_reduction_v3_fine` (build-v3-fine-input-3.log). All compiled
  with only the three standard axioms. Exact output transport abstracts the
  actual OG record before applying the final consumer; no type weakening.

Master sphere patch wrapper file still has elaboration errors
(build-sphere-arcs-1.log), now being split/repaired. Stage4 meridian closure
belongs to helper A3 after decision 7. The complete geometric Casson
one-step rule, A4 prepared output, and A3 actual tubing/fresh sphere remain
open.

## Earlier acceptance milestone — local Casson scheduling

The compiled module `Core/BKKPR15_16Stage3LocalCancellationReduction4D.lean` proves four new links:
```lean
Stage2BalancedDETData.activePair_carriers_lf (S : Stage2BalancedDETData P δ) :
    LocallyFinite (Stage3PairCarrier S)
Stage3LocalMixedCleanup.supports_lf (Q : Stage3LocalMixedCleanup S₀) :
    LocallyFinite Q.U
stage3_iteration_plan_of_local_mixed_cleanup (Q : Stage3LocalMixedCleanup S₀) :
    Nonempty (Stage3CassonIterationPlan S₀)
p1a_casson_iteration_of_local_cancellation (h : P1ACassonLocalCancellationHyp) :
    P1ACassonIterationHyp
```
Finite active partner incidence follows from compact initial carriers and local finiteness. The proper-control proximity lemma derives local finiteness of every selected active support from the initial anchors. An injection of active pairs into ℕ yields the actual epoch schedule; the monotone pair-clean invariant proves every required diagonal/off-diagonal threshold and skips already clean pairs. Thus global scheduling is no longer residual; the remaining local cancellation rule must preserve prior cleanliness and the compact-carrier invariant. This is strictly local geometric work rather than the global progress plan.

`Accept/P1A.lean` now takes `P1ACassonLocalCancellationHyp` instead of `P1ACassonIterationHyp`; both prepared residuals remain unchanged. Build-local-cancellation-3.log and build-accept-local-cancellation.log passed. Latest audit:
```
info: Poincare4DModern/Accept/P1A.lean:13:0: 'Poincare4DModern.Accept.p1a_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (3662 jobs).
```
Also independently built `BKKPR15_16Stage3AmbientWhitneyArcs4D` (build-ambient-arcs-3.log), proving mixed arcs with ambient disjointness, local finiteness, controlled loop filling, and `BKKPR15_16Stage3StripGeometry4D` (build-strip-geometry-2.log), proving regular parametrized strip derivatives. These are geometric pieces for the local rule, not a proof of the rule yet.

## Further compiled geometric links, continuation 2

These are independently compiled, actual geometric pieces; the current
three-names acceptance signature is unchanged until their full producer
is assembled.

* `BKKPR15_16Stage3WhitneyCircleControl4D`: `Stage3MixedWhitneyArcs.exists_control_neighborhoods`, `stage3_whitney_one_connected`, `Stage3MixedWhitneyArcs.exists_controlled_loop_filling`, `stage3_framedWhitneyDisc_from_prepared_collar` prove actual separated controlled compact neighborhoods of the mixed arcs, the topological loop filling at the exact nested scale, and the smooth framed Whitney filling from a regular boundary collar. All standard axioms (build-circle-control-1.log).
* `BKKPR15_16Stage3MixedStripCollars4D`: `Stage3MixedWhitneyArcs.discStripMap_regular`, `sphereStripMap_regular`, `exists_controlled_collar_on_strips`, `exists_framedWhitneyDisc_on_strips` prove the real strip charts, regular derivatives, and the collar and framed filling when endpoint signs are normalized, with finite smooth probe conditions (build-mixed-strips-3.log).
* `BKKPR15_16Stage3StripOrientation4D`: `stage3_sphere_plus_constant_sign` and `stage3_const_sign_of_regular_plane_map` give the sign comparison data to remove that last sign hypothesis (build-strip-orientation-2.log).
* `BKKPR15_16Stage3WhitneyRadiusBudget4D`: `p1aBalancedRadius_not_le_cassonLoopBudget` proves the previous numerical source radius insufficient even before the Casson enlargement; `stage3_fine_initial_balanced_data` and `stage3_fine_initial_mixed_neighborhoods` run actual existing Stage1/2 and the new arcs at a finer existential input scale (build-radius-budget-2.log). Exact source radius is δ_W/49152 and input δ_W/1572864 for 1-Lipschitz δ_W. A smaller initial input is allowed by the adopted target.
* `BKKPR15_16Stage3AnchoredWhitneyEnvelopes4D`: generic actual compact anchor supports give finite incidence, local finiteness and a three-link control-small sheet envelope containing every incident Whitney carrier; `Stage3MixedWhitneyArcs.anchored_control_envelopes` specializes this to the paired initial sheets (build-anchored-envelopes-1.log).
* `BKKPR15_16Stage3FramedWhitneyCarriers4D`: `FramedWhitneyDiscOnCollar4D.compactCarrier_small`, `Stage3MixedWhitneyArcs.image_subset_framedWhitney_compactCarrier` prove the actual chosen immersed Whitney handle compact carrier contains its boundary strips, is small and compact (build-framed-carriers-1.log).
* `BKKPR15_16Stage3SecondWidth4D`: `stage3_second_width_pairs` extracted and repaired the previous uncompiled second-width argument, including its compact capture bound and the two-times smaller scale; the theorem now compiles (build-second-width-3.log). It produces four signed self-coincidences from an original Whitney crossing with two controlled width choices, with exact uniqueness. The master move file uses this theorem; its remaining final algebraic-balance and patch proof errors are being repaired.
* `BKKPR15_16Stage3DiscArcs4D`: `exists_stage3_whitney_pairs_with_injective_endpoints` proves both sides of the complete disc-disc Whitney pairing injectively label the tagged endpoints across the whole family, including same-disc pairs. This extends the old coverage-only theorem (build-disc-arcs-2.log).
* `BKKPR15_16Stage3ScaleTransport4D`: `TwoScaleGenuineSmoothCInfDETInput.enlargeRadius` transports input to the existing prepared structure preserving every underlying map, exact sign labels and charts, and `TwoScaleProp16_1Output.ofEnlargedInput` transports the actual output back to the original small input unchanged. This avoids duplicating or editing a compiled prepared structure merely to repair the input scale (build-scale-transport-1.log).
* `BKKPR15_16Stage4PreparedPunctures4D`: `P1APreparedStage3Output.finite_whitneyBad`, `exists_whitney_punctures` prove finite preimages from genuine cross-transversality and local finiteness and choose separated positive punctures with protected collar radius. These are the actual puncture selection and retained-core lemmas for Stage 4, conditional on the specified geometric genericity and central bad-preimage conditions (build-prepared-punctures-1.log).

All listed logs end in Build completed successfully; the new principal axioms reports are [propext, Classical.choice, Quot.sound]. The local support cancellation, prepared Whitney completion, and prepared height-two tubing remain the current open residuals. No claim that these intermediate lemmas suffice by themselves.

## Continuation 2 — earlier adopted prepared handover

LEAD decision 4 implemented in new Core/BKKPR15_16Stage4PreparedReduction4D.lean. The chosen P1APreparedStage3Output carries actual smooth regular outer collar charts, exact rescaled inner handle matching, actual corner Clifford torus and complementary puncture disk, meridian disks with unique sheet hits, framed tubing formulas into dual pushoffs, contracted spheres and final cap tubing/clearance/algebraic data. These are residual producer requirements; no claim that arbitrary OG meets them. toOG constructs the frozen output directly on these selected surfaces; inner_subset, inner_clearance, fine_whitney_union and fine_transverse establish the geometric handover from the prepared output without additional assumptions. The original arbitrary-OG residual has been removed from acceptance.

At the prepared-handover checkpoint the acceptance theorem was exactly:

```lean
theorem Poincare4DModern.Accept.p1a_closed
    (hCasson : Poincare4DModern.Core.P1ACassonIterationHyp)
    (hWhitney : Poincare4DModern.Core.P1AWhitneyCompletionHyp_prepared)
    (hTubing : Poincare4DModern.Core.P1AStage4TubingAttachments_prepared) :
    Poincare4DModern.Core.hP1A_v2
```

Successful single-target builds build-prepared-2.log and build-accept-prepared.log. Exact axiom audit at that checkpoint:
```
info: Poincare4DModern/Accept/P1A.lean:10:0: 'Poincare4DModern.Accept.p1a_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (3660 jobs).
```
The new prepared producer and derived handover properties have standard axioms only. The remaining Casson, prepared Whitney and prepared grope constructions are open. The subsequent work aims at actual local geometric moves; the change to prepared handover is not claimed as a closure of a residual.

## Residuals found false

LEAD decision 4 (2026-12-05T11:39Z), specifically approved in continuation 2: replace arbitrary-OG tubing residuals with prepared handover; strengthen the selected Whitney output certificate as necessary, without changing the adopted hP1A_v2 target. The counterexamples below remain the reason for the replacement. The clearance-only partial repair was compiled but not adopted, since it does not fix arbitrary non-smooth inner collars. Work now proceeds on a prepared certificate (smooth collars, preserved Whitney inner region, clearance and genuine transverse data) and actual Casson/Whitney/tubing geometry.

### Precise counterexamples to the old residual (mathematical, not whole-model Lean certificates)

**Model 1: obstacle-intersecting inner collar.** Take compact, oriented smooth M=S⁴, a stereographic R⁴ chart with coordinates (u,v)∈R²×R², K=∅, constant proper control r=0, ι=κ=Unit, and any positive constant radii (hFineW, hFineCap and every geometric diameter inequality are automatic). Compactness makes the cocompact proper-control condition automatic. Choose R>2 and β>0 small. Original and modified disc are the same embedded framed disc (u,v)↦(Ru,βv) on D²×D², core D={|u|≤R,v=0}, attaching image B={|u|=R,|v|≤β}. A meridional S² in the affine hyperplane u₂=0 centered at (R,0,0,0), radius a with β<a<R, meets D once transversely at (R−a,0,0,0), misses B. Its trivial two-plane frame uses the radial vector and constant e_{u₂}, with thickness σ small enough to avoid B and σ<a. Orient its parameterization so the unique sign is +1. These maps extend smoothly to the Euclidean parameter spaces via the chart inverse; the frame derivatives are invertible where required, cores embedded, boundary and all empty off-diagonal/self pairs/Whitney data hold. The unique transverse intersection has a local straightening chart, available at no control cost.

Choose ε=0.1, y₀=(3ε,0). The Whitney disc W has framing (u,v)↦(u/2,y₀+εv) and boundary b_W of radius 1/2; its frame misses D∪B. Choose a smooth function φ on [1/4,1], supported away from [1/2,1] and vanishing near both ends, with φ(3/8)=-3ε. The collar
```
C(u,v)=(u,y₀+φ(|u|)e₁+εv), 1/4≤|u|≤1, |v|≤1
```
is an embedding with open collar interior (triangular shear), exact seam for W and smooth outer boundary, disjoint from B. Its closed outer half has φ=0 and misses D. But C((3/8,0),0)∈D belongs to the **open inner half**. Thus no smooth punctured tubing preserving the inner half can miss OG.obstacleW; equally, no nine-clause V2 output on *this* OG can have both hN₀_disj and hInner_GW. The field `collar_extension_of_flat_interior` of OG is vacuously satisfied, because every proposed W_int must miss the obstacle while containing this inner point. There is no requirement that κ label actual D double points in frozen OG. The transverse capped-surface fields at the singleton k are supplied by a small local genus-one shifted Clifford model through an interior W point (existing `exists_shifted_genus1_clifford_cappedSurface_at_point`); this is possible off D∪B, with embedded disjoint cap cores and no other index.

Control/loop predicates: S⁴ is simply connected. In R⁴\B, B is the star-shaped normal plate t=0, |v|≤β around the boundary S¹; radial outward pushing along its 3-dimensional normal fibers identifies its complement up to homotopy with a tubular-circle complement, which is simply connected by codimension-three general position on filling discs. In X=R⁴\(D∪B) use the open sets U={v≠0}∩X and V={|u|>R}. Radial normalization of v to radius β+1 retracts U to R²×S¹, V retracts to S¹×R², and U∩V retracts to S¹×S¹. The two generators are killed in opposite factors, so van Kampen gives π₁(X)=0. The closed outer C-half is a star-shaped cylinder in the normal 3-disc of the circle |u|=3/4, v=y₀. A tubular ball of radius 0.28 around that circle contains the cylinder (sqrt(0.25²+0.1²)<0.28), misses D and B since 0.28<0.3 and R>2, and permits the same radial pushing argument; removing this circle-neighborhood does not introduce π₁. Add the point at infinity by an exterior-ball neighborhood with simply connected overlap ≃S³. These prove every required controlled loop filling because r=0 and every radius is strictly positive. All remaining singleton/disjointness/local finiteness/regularity conditions follow from the embedded model. This proves the old universal tubing residual false. The compiled necessity lemma in this continuation confirms the exact obstruction at the Lean interface.

**Model 2: clearance still fails to ensure smooth compatibility.** Use two disjoint compact S⁴ components M=S⁴⊔S⁴, same constant control and one original disc/meridional sphere in component 1 as above. IsDeltaEtaOneConnected only quantifies loops; every loop lies in one component. In component 2 let W framing be (u/2,v), b_W standard, and define
```
C(u,v)=(u,w(|u|)v),
w(s)=1                    for s≥1/2,
w(s)=1+sqrt(1/2−s)        for 1/4≤s<1/2.
```
This is allowed by `OuterWhitneyCollar4D` (continuous embedding, open interior, no smoothness requirement for collar map). Seam and closed outer half standard; all obstacle disjointness automatic. The loop-filling conditions follow as above (component 2 only has a normal tubular-circle neighborhood removed). The OG collar extension is genuinely satisfied: given any admissible W_int its connected handle image meets b_W in component 2, hence stays there; glue to C by the existing `FlatFramedDiskEmbedding.glueOuterCollar`. Take the unique moving disc index and empty movingPatch; the original framing in component 1 is injective, maps outside all Whitney charts in component 2, so each fixed-chart incidence condition of `TwoScaleWhitneyCollarExtension` holds. All size bounds automatic, and a local capped genus-one transverse model through a W point exists.

Suppose T : Stage1PuncturedTubing for this OG existed. Its retained base Q={p∈StandardHandle | ∀j, δ_j≤‖p.1−u_j‖} is compact, and the seam corner p₀=(u=(1,0),v=(1,0)) is in Q by ‖u_j‖+δ_j<1. T.F is smooth regular near handleToEuc4(p₀), injective on the retained base, and agrees with b_W on the whole attaching region. In local Euclidean coordinates put t>0 small and choose the inner collar points with u=(1/2−t²,0), v_model=(1−t/4,0). They lie in outerCollarInnerOpen and their ambient coordinates are
```
x(t)=(1/2−t²,0,1+3t/4−t²/4,0).
```
Thus x(t)→b_W(p₀), tangent at 0 is (3/4)e_v outward in the normal disk. Preservation demands preimages in the retained Q. Compactness and injectivity imply those preimages approach p₀; the regular local inverse H of F near the corner must give them eventually. Boundary agreement on (1,0,1−s,0) for s≥0 gives DF(p₀)e_v=e_v (one-sided differentiability, full smooth extension); hence DH(b_W(p₀))e_v=e_v. Differentiability gives v₁(H(x(t)))=1+3t/4+o(t)>1 for small t, contradicting membership in StandardHandle, irrespective of punctures. Therefore even P1AStage4TubingAttachments_inner is false as a universal assertion over arbitrary topological collars. BKKPR Prop.16.2 pp.232–234 starts from actual smooth Whitney and transverse-surface geometry, not these arbitrary collars. These models do **not** disprove existence of a geometrically prepared OG for the adopted target.

### Continuation 1 progress (before decision)

No acceptance residual completely closed. Actual new verified mathematical pieces:
- `BKKPR15_16Stage3TriplePoints4D.lean`: separated the previous unbuilt module's Part A into its own module, importing it from BKKPR15_16Stage3TwoScaleMove4D so all existing public declarations retained; repaired derivative compositions, local chart transfer using `isManifoldTransverseAt_iff_chart`, shrink inequalities and finite-set cardinal lemma. `CleanWhitneyState.split_one_triple_point` and `eliminate_whitney_triple_points_4d` both compile with exactly standard axioms. The finite triple-point elimination in the local Casson move is now proved, given its pre-existing local geometric data. The huge master two-scale move (Part B) is still uncompiled, not used by acceptance.
- `BKKPR15_16Stage3CrossPairing4D.lean`: `exists_stage3_cross_whitney_pairs` proves mixed FG signed pairing, excluding the distinguished dual points, with BOTH tagged endpoint maps injective and finite fibers over each disc and sphere, endpoints interior on disc. This is the exact combinatorial setup for disjoint Whitney strips; it does not construct the strips or global support geometry.
- `BKKPR15_16Stage3CassonTransverse4D.lean`: `Stage3CassonGeometricData.geom_dual_transverse` derives the exact reflected-hemisphere transversality field from existing FG transversality without a geometric hypothesis. Relevant to removing inherited fields from Whitney completion.
- `BKKPR15_16Stage4FineInnerClearance4D.lean`: `p1a_tubing_requires_inner_clearance`, `exists_twoScale_prop16_1_output_fine_inner_of_stage3`, `exists_p1aFineProp16Output_inner`, `p1a_reduction_inner_clearance` compiled. This adds a mathematical property to the literal producer, and a weaker residual which feeds exact adopted target. It is a partial repair only; both models make clear why further lead direction is needed. No frozen theorem edited.

All successfully audited declarations above use [propext, Classical.choice, Quot.sound]. Builds single target each, serialized. Commands followed required PATH prefix. Successful logs: build-triple-points-audit.log, build-cross-pairing-2.log, build-casson-transverse.log, build-fine-inner-1.log. Failed intermediate builds: build-triple-points-1.log, build-cross-pairing-1.log; both repaired. Accept/P1A retained exactly as previous checkpoint pending decision.

### Full statements of continuation's new principal theorems


#### BKKPR15_16Stage3TriplePoints4D.lean

```lean
lemma CleanWhitneyState.split_one_triple_point
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {m : ℤ} {r_W r_top : ℝ} {Φ_col : Euc4 → M} {K_disj : Set M}
    {N_ext : ℕ} {extSurf : Fin N_ext → Euc 2 → M} {extDom : Fin N_ext → Set (Euc 2)}
    (hK_cl : IsClosed K_disj)
    (hext_sm : ∀ j, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (extSurf j))
    (hext_cpt : ∀ j, IsCompact (extDom j))
    (S : CleanWhitneyState m r_W r_top Φ_col K_disj extSurf extDom)
    {p₁ : Euc 2} (hp₁ : p₁ ∈ S.tripleSet) :
    ∃ (r_W' r_top' : ℝ) (S' : CleanWhitneyState m r_W' r_top' Φ_col K_disj extSurf extDom),
      r_top' ≤ r_top ∧ S'.img_sub = S.img_sub ∧
      S'.tripleSet.ncard < S.tripleSet.ncard
```

```lean
theorem eliminate_whitney_triple_points_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {m : ℤ} {r_W r_top : ℝ} {Φ_col : Euc4 → M} {K_disj : Set M}
    {N_ext : ℕ} {extSurf : Fin N_ext → Euc 2 → M} {extDom : Fin N_ext → Set (Euc 2)}
    (hK_cl : IsClosed K_disj)
    (hext_sm : ∀ j, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (extSurf j))
    (hext_cpt : ∀ j, IsCompact (extDom j))
    (S : CleanWhitneyState m r_W r_top Φ_col K_disj extSurf extDom) :
    ∃ (r_W' r_top' : ℝ) (S' : CleanWhitneyState m r_W' r_top' Φ_col K_disj extSurf extDom),
      r_top' ≤ r_top ∧ S'.img_sub = S.img_sub ∧ S'.tripleSet = ∅
```

#### BKKPR15_16Stage3CrossPairing4D.lean

```lean
theorem exists_stage3_cross_whitney_pairs
    (S : Stage2BalancedDETData P δ) :
    ∃ (κ : Type) (pair : κ → Stage3CrossWhitneyPair S),
      (∀ (i j : ι) (x : ClosedD2) (u : SphereS2),
        (S.F₁ i).core x = (S.G₁ j).core u →
        (i = j → (x, u) ≠ (S.diag_dual_pt i).1) →
        ∃ k s, ((pair k).disc, (pair k).discPoint s) = (i, x) ∧
          ((pair k).sphere, (pair k).spherePoint s) = (j, u)) ∧
      Function.Injective (fun p : κ × Bool => ((pair p.1).disc, (pair p.1).discPoint p.2)) ∧
      Function.Injective (fun p : κ × Bool => ((pair p.1).sphere, (pair p.1).spherePoint p.2)) ∧
      (∀ i : ι, {k : κ | (pair k).disc = i}.Finite) ∧
      (∀ j : ι, {k : κ | (pair k).sphere = j}.Finite)
```

#### BKKPR15_16Stage3CassonTransverse4D.lean

```lean
theorem Stage3CassonGeometricData.geom_dual_transverse
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (A : Stage3CassonGeometricData P δ)
    (i : ι) (x : ClosedD2) (u : SphereS2)
    (hhit : (A.F i).core x = (A.G i).core u) :
    IsManifoldTransverseAt 4 (discCoreMap4D (A.F i))
      (fun v : Euc 2 => (A.G i).extMap (sphereReflectTo u (sphereS2HemispherePlus v), 0)) x.1 0
```

#### BKKPR15_16Stage4FineInnerClearance4D.lean

```lean
theorem exists_twoScale_prop16_1_output_fine_inner_of_stage3
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_3 δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (S : Stage3CleanDualOutput P δ_3)
    (hscale : ∀ t : HalfLine, δ_3 t ≤ δ_out t)
    (hscale_fine : ∀ t : HalfLine,
      δ_3 t ≤ chainControlRadius
        (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega)) 3 (by omega) t)
    (pushTubes : S.Stage3FramingPushoutTubes)
    (hcharts : S.OuterCollarMatchesTwistedModel)
    (collarTubes : ∀ k, (S.outerCollar k).ClosedHalfTube)
    (hTpw : Pairwise (Disjoint on fun k => Set.range (collarTubes k).map))
    (hTlf : LocallyFinite (fun k => Set.range (collarTubes k).map))
    (hCenter : ∀ k (p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64)), p.2.1 = 0 →
      (collarTubes k).map p ∈ stage3WhitneyObstacle P S.F')
    (hRay : ∀ k (p : BoundaryS1 × Outer.Q3Open (1 + 1 / 64)) (a : ℝ) (_ha : 1 ≤ a)
      (hp : Outer.q3Gauge (a • p.2.1) < 1 + 1 / 64),
      (collarTubes k).map p ∉ stage3WhitneyObstacle P S.F' →
      (collarTubes k).map (p.1, ⟨a • p.2.1, hp⟩) ∉ stage3WhitneyObstacle P S.F')
    (hTsmall : ∀ k, HasControlDiameter r (chainControlRadius η_fill 3 (by omega))
      (Set.range (collarTubes k).map))
    (hpipe : ∀ t, δ_3 t ≤ chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega) t)
    (hgeom : ∀ t, δ_geom t ≤
      chainControlRadius (chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega))
        2 (by omega) t)
    (hloop : ∀ t, δ_out t ≤
      chainControlRadius (chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega))
        2 (by omega) t)
    (q : S.κ → M)
    (hq : ∀ k, q k ∈ Set.range (S.whitney k).core)
    (hq_clean : ∀ k l, k ≠ l → q k ∉ Set.range (S.whitney l).core) :
    ∃ OG : TwoScaleProp16_1Output P δ_out η_fill,
      (∀ k : OG.κ,
        HasControlDiameter r (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
          (Set.range (OG.whitney k).framing ∪ Set.range (OG.outerCollar k).collarMap)) ∧
      (∀ k : OG.κ,
        HasControlDiameter r (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
          (OG.transverseCapSurf k).carrier) ∧
      (∀ k : OG.κ, Disjoint ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) OG.obstacleW)
```

```lean
theorem exists_p1aFineProp16Output_inner_of_stage3
    (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι}
    (S : Stage3CleanDualOutput P (p1aFineStage3Radius η_fill))
    (C : Stage3FineScaleProp16Certificate S η_fill) :
    ∃ OG : TwoScaleProp16_1Output P (p1aRebasedOuterRadius η_fill) η_fill,
      (∀ k : OG.κ, HasControlDiameter r
        (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 (by omega))
        (Set.range (OG.whitney k).framing ∪ Set.range (OG.outerCollar k).collarMap)) ∧
      (∀ k : OG.κ, HasControlDiameter r
        (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 (by omega))
        (OG.transverseCapSurf k).carrier) ∧
      (∀ k : OG.κ, Disjoint ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) OG.obstacleW)
```

```lean
theorem exists_p1aFineProp16Output_inner
    (hStage3 : P1AStage3CompletionHyp) (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι) :
    ∃ OG : TwoScaleProp16_1Output P (p1aRebasedOuterRadius η_fill) η_fill,
      (∀ k : OG.κ, HasControlDiameter r
        (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 (by omega))
        (Set.range (OG.whitney k).framing ∪ Set.range (OG.outerCollar k).collarMap)) ∧
      (∀ k : OG.κ, HasControlDiameter r
        (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 (by omega))
        (OG.transverseCapSurf k).carrier) ∧
      (∀ k : OG.κ, Disjoint ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) OG.obstacleW)
```

```lean
def P1AStage4TubingAttachments_inner : Prop :=
  ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill),
    (∀ k : OG.κ, HasControlDiameter r
      (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
      (Set.range (OG.whitney k).framing ∪ Set.range (OG.outerCollar k).collarMap)) →
    (∀ k : OG.κ, HasControlDiameter r
      (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
      (OG.transverseCapSurf k).carrier) →
    (∀ k : OG.κ, Disjoint ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) OG.obstacleW) →
    ∃ (T : ∀ k : OG.κ, Stage1PuncturedTubing (OG.b_W k)
        ((OG.outerCollar k).collarMap '' outerCollarInnerOpen))
      (A : ∀ k : OG.κ, Stage2BasisAttachments (T k).stage),
      Nonempty (Prop16_2GropePieceControl OG T A)

```

```lean
theorem p1a_tubing_requires_inner_clearance
    (h : P1AStage4TubingAttachments)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill)
    (hFineW : ∀ k : OG.κ, HasControlDiameter r
      (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
      (Set.range (OG.whitney k).framing ∪ Set.range (OG.outerCollar k).collarMap))
    (hFineCap : ∀ k : OG.κ, HasControlDiameter r
      (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
      (OG.transverseCapSurf k).carrier) :
    ∀ k : OG.κ, Disjoint ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) OG.obstacleW
```

```lean
theorem p1a_tubing_inner_of_original
    (h : P1AStage4TubingAttachments) : P1AStage4TubingAttachments_inner
```

```lean
theorem p1a_reduction_inner_clearance
    (hCasson : P1ACassonIterationHyp) (hWhitney : P1AWhitneyCompletionHyp)
    (hTubing : P1AStage4TubingAttachments_inner) : hP1A_v2
```

---

# Prior checkpoint evidence (previous session, retained exact declarations and build logs)

## Initial dependency chain (source and object inventory)
* Input → generic finite intersections / locally finite Stage 1: PROVED, `stage1_generic_position_det_input`, `TwoScaleGenuineSmoothCInfDETInput.countable_index` in BKKPR15_16GlobalProp16Unconditional4D (object present).
* Stage 1 → balanced discs and duals (Stage 2): PROVED, `stage2_tube_disc_intersections_into_duals`, same module.
* Stage 2 → `Stage3CleanDualOutput P δ_3`: MISSING global locally finite geometric-dualization iteration; local move files exist but TwoScaleMove and SphereAndArcs have no objects.
* Stage 3 → fine-scale `TwoScaleProp16_1Output P δ_out η_fill`: PROVED conditionally, `exists_twoScale_prop16_1_output_fine_of_stage3`; MISSING producers for pushout tubes, twisted model chart match, closed half-tubes with radial avoidance, and clean points. The argument hloop is incompatible with the frozen radius formula in general (N3); this proves a route obstruction, not by itself falsity of the existential target.
* Stage 4 → smooth stage 1 and height-2 grope: conditional `Stage1PuncturedTubing.stage`, `Stage2BasisAttachments.grope`, `prop16_2_stage1_from_ambient_tubing`, `prop16_2_stage2_from_smooth_caps`; MISSING ambient punctured tubing and attaching caps.
* Stage 4 → transverse sphere: conditional `Stage1MeridianClosure.exists_sphere`, `exists_transverse_framed_sphere_of_meridian_cap`; MISSING closure disc in correct complement; MeridianClosure4D no object.
* All 12 conjuncts: conditional `exists_stage4_grope_neighborhoods` (1–5, 8–9), `Prop16_2PieceControl` (7,10,11), `outerCollarInnerOpen_subset_stage1_intSet` (12), `Stage1MeridianClosure.exists_sphere` (6). `exists_twoScale_prop16_2_stage4_of_tubing_and_closure` / `assemble_twoScale_prop16_2_of_tubing_and_closure` compose these assuming missing geometry. Objects present for all cited compiled modules; no claim yet of closure.

## Interface milestone (2026-12-05T11:13Z)
Re-read INTERFACE_NOTES.md. W2-P1B published v2 decision: η₀ := chain(chain(η_fill,3),5), δ_out := chain(η₀,2), omit S_W and its three clauses, preserve all other clauses. Target now `hP1A_v2` in their new interface file. N3 is a route obstruction, not a proven counterexample. A4′ local sphere producer's stated clean dual cannot hit a disc' core by its complement type (as documented in INTERFACE_NOTES); this is not a counterexample to the whole hP1A. 

## Milestone: no-sphere Prop. 16.2 assembly
New `BKKPR15_16Stage4GropeNoSphere4D.lean`: `exists_stage4_grope_neighborhoods_noSphere` and `assemble_twoScale_prop16_2_gropes_noSphere` both compiled after one cap/body union-order fix; exact V2 nine clauses, no stronger assumptions on N₀ (not asserted open or pairwise disjoint). Log `build-grope-no-sphere-2.log` prints standard axioms. New geometry-only `Prop16_2GropePieceControl` omits the three sphere fields. The remaining producer must supply punctured tubular bases and smooth upper stage/cap attachments with its six set estimates. Re-read interface: P1B has compiled V2 consumer at 11:14Z; seam caveat respected.

## Milestone: fine-scale Prop. 16.1 route at V2 radii
`BKKPR15_16Stage4FineScaleReduction4D.lean` compiled. New scale ladder chooses δ₃ = chain(chain(gropeHeightRaisingRadius δ_out,3),3), δ_bal = chain(δ₃,8), δ_geom = chain(δ_bal,8). `exists_p1aFineProp16Output_of_stage3` discharges all scale hypotheses including hloop via rebasing; `exists_p1aFineProp16Output` discharges Stage 1 and Stage 2 via their existing theorems. Named residual `P1AStage3CompletionHyp` constructs a compatible clean Stage 3 output plus `Stage3FineScaleProp16Certificate` (pushout, collar chart/half-tube geometry and clean points). Compiled `p1a_old_outerRadius_not_le_rebased` proves the original hloop premise impossible at constant 1, not that old hP1A itself is false. All three printed only [propext, Classical.choice, Quot.sound]. See build-fine-reduction.log.

## Milestone: global supported iteration (generic and Casson specialization)
`BKKPR15_16Stage3GlobalIteration4D.lean` compiled: 
- `stage3_stabilize_locallyFinite_edits`: fixed compact envelopes, locally finite support blocks and equality of an entire sheet under edits disjoint from its envelope imply exact eventual stabilization of every component.
- `stage3_iterate_local_step`: recursively applies a supported local transition preserving a step-indexed invariant, then stabilizes.
- `stage3_casson_finalize_of_local_edits`: passes all Stage2 unary/binary/ternary certificates to the stabilized family (control/locally finite, immersion/boundary, FF/GG balances, no triples, clean FG diag/offdiag given eventual elimination).
- `stage3_casson_geometric_of_iteration_plan`: applies the global iteration to a single local step contract and the finite-stage cleanliness invariant; still conditional on geometric support/envelope construction and the local transition. Not unconditional global Stage3; the later FF Whitney family is also open.
All four axiom audits standard; see build-global-iteration-3.log. Interface re-read, v2 unchanged.

## Mathematical gaps (not suppressed by V2)
* BKKPR Lemma 15.3 pp. 224–225: locally supported regular homotopies cancel extra disc-dual intersection pairs without unbalancing other intersections. The global recursion has now been proved, but the geometric rule producing each invariant-preserving local transition (and the right supports) is not. FQ §2.10 pp. 40–41 explains that arbitrary consecutive local moves need not stay small; control of the whole move and its affected sheets is essential.
* BKKPR Prop. 16.1 pp. 230–232: on the geometrically clean families one pairs disc-disc intersections and constructs a second family of framed Whitney discs and outer collars, piping interiors using the duals. The existing collar/pushout interface additionally needs actual thin-sheet chart match, radial half-tubes and clean private core points; those have no general producer. `OuterCollarMatchesTwistedModel` still uses thick-sheet conditions; suspect incompatibility at a collar center is conditional on a quantitative bump bound not established for the chosen bump base, so no unconditional counterexample is claimed.
* Prop. 16.1's *book* transverse surface has additional geometry not recorded in the frozen fields: actual Clifford tori at paired intersections, meridian caps tubed into geometric dual spheres, and pushing Whitney interiors off caps. The fine-scale Lean producer instead gives a local shifted model with an existential `transverse_hit` only. This suffices for the literal frozen record, but does not justify arbitrary choices of that record as inputs to the geometric construction in Prop. 16.2. In particular the stage-4 residual is a sufficient formal geometric hypothesis, not a theorem deriving from the weaker OG fields alone.
* Prop. 16.2 pp. 233–235: construct a smooth punctured tubular base with torus insertions and its basis attachments, with controlled supports and cross-index piece estimates. The precise remaining piece construction is `P1AStage4TubingAttachments`. Existing model-chart/ambient-tubing realizations and assembler prove the downstream clauses but do not produce the global actual pieces. No sphere closure is required by V2. The stage-4 residual uniformly quantifies over OG with the fine scale; a sharp future repair of that residual should select compatible OG geometry as in the book rather than assert it for arbitrary OG.

## Final acceptance and remaining obligations

The final acceptance file is `Poincare4DModern/Accept/P1A.lean`. It has only imports, the requested theorem, and the axiom print. The exact theorem signature (the three assumptions are named Props in lane files) is:

```lean
theorem Poincare4DModern.Accept.p1a_closed
    (hCasson : Poincare4DModern.Core.P1ACassonIterationHyp)
    (hWhitney : Poincare4DModern.Core.P1AWhitneyCompletionHyp)
    (hTubing : Poincare4DModern.Core.P1AStage4TubingAttachments) :
    Poincare4DModern.Core.hP1A_v2
```

The final build was successful, with exact output (build-accept-2.log):

```
ℹ [3658/3658] Built Poincare4DModern.Accept.P1A (1.9s)
info: Poincare4DModern/Accept/P1A.lean:21:0: 'Poincare4DModern.Accept.p1a_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (3658 jobs).
```

Residuals:
1. **P1ACassonIterationHyp**, on the already balanced Stage2 data, constructs an invariant-preserving supported local step, compact lf envelopes, and progressive cleaning thresholds in a `Stage3CassonIterationPlan`. Initial data is widened by `Stage2BalancedDETData.weakenForCasson` without changing framed objects; the Casson radius is chain(δ₃,2), leaving reserve for further geometry. The local rule, not the countable iteration, is now the residual. The iteration theorem proves exact stabilization and final certificates. The uniform envelope lemma proves existence of such envelopes if one establishes a bounded control-track estimate relative to original carriers (not itself established by a local-move proof).
2. **P1AWhitneyCompletionHyp**, on finalized Casson data, supplies the second, disc-disc Whitney family and `Stage3FineScaleProp16Certificate` while retaining disc and sphere cores (framing may be thinned). The new signed pairing theorem produces the exact combinatorial coverage field, using a single ordering of distinct disc indices and an unordered self-intersection half; pairing uniqueness is not yet stated, and no geometric disjoint arcs/collars/Whitney fillings are produced by it. BKKPR pp. 230–232 provides the intended geometric argument for this residual, with actual cap geometry still needing stronger certificates as discussed above.
3. **P1AStage4TubingAttachments**, after a fixed fine Prop.16.1 output, supplies only the smooth puncture/tubing and attaching maps plus piece clearance and diameter estimates. The nine hP1A_v2 clauses (including neighborhoods, interior except seam, cap/body separation, and inner collar inclusion) then follow in Lean. This is a sufficient uniform hypothesis; the full book argument needs compatible geometrically prepared OG, and this uniformity is not proved. BKKPR pp. 233–235 describes its intended geometry. No claim that arbitrary weaker OG fields imply it.

These hypotheses are not closed; they isolate the local geometry before the output assembly. No residual assumes the DET, hP1A_v2, an already-built flat Whitney interior, or existence of N₀/G_W satisfying the nine output predicates. The previous two-hypothesis preliminary acceptance is superseded by the above three smaller residuals.

## Additional compiled leaves

* `BKKPR15_16Stage3Pairing4D`: `exists_stage3_whitney_doublePoint_pairs_of_casson` and `exists_stage3_whitney_doublePoint_pairs_cover_of_casson`, standard axioms. Exact labeled point coverage (up to swap) plus the image-only coverage field; no uniqueness/collar geometry claimed.
* `BKKPR15_16Stage3ControlEnvelopes4D.stage3_exists_control_envelopes`: proper control map yields compact locally finite envelopes for a compact locally finite family with a fixed bounded control-coordinate excursion; no geometric bound on the actual moves assumed proved.
* `BKKPR15_16Stage4MeridianObstruction4D.exteriorSphere_disjoint_disc_core`: for every OG and every sphere typed in the exterior obstacle complement, its core is disjoint from each OG.disc' core. This is a compiled obstruction to using the typed G'_B as a clean dual of the stationary disc sheet. Standard axioms. V2 consumer repair is P1B's published and compiled replacement.

## Old unbuilt modules (attempted, not counted as proved)

* `BKKPR15_16Stage3TwoScaleMove4D`: first build failed with 55 source diagnostics. Repaired numerous local failures in Part A (chart, norm/displacement, transversality, cardinality, rewriting) and Part B early patch equations, preserving statements. Second build reports 17 diagnostics, including remaining local graph/derivative proof errors and deterministic 12,000,000 heartbeat exhaustion in the 1700+ line master Whitney move. Increasing heartbeat budget did not complete it. See build-stage3-move.log and build-stage3-move-2.log (line numbers before final header honesty edit). Still no object; do not import it into acceptance.
* `BKKPR15_16Stage3SphereAndArcs4D` imports the unbuilt TwoScaleMove module, so is still blocked on that prerequisite. No independent claim about its own proof bodies.
* `BKKPR15_16Stage4MeridianClosure4D`: single-target attempt reached the maximum 100 source errors (+ terminal error), with linarith/rewrite/type issues already in the early Euclidean model and then throughout. The sphere has been removed by V2 and the local-dual typing obstruction is proved separately, so this legacy module is not used by the acceptance result.
* `BKKPR17_18PushOffApply4D` is outside this lane's write domain; not modified. B6 belongs to P1B.

## Builds

All commands used the required PATH prefix and one single-target build at a time. Logs in `coord_lead/W2/P1A/`:

| Target suffix of Poincare4DModern.Core (except Accept) | Log | Result |
|---|---|---|
| BKKPR15_16Stage3TwoScaleMove4D | build-stage3-move.log | FAILED (55 source diagnostics) |
| BKKPR15_16Stage4GropeNoSphere4D | build-grope-no-sphere.log, build-grope-no-sphere-2.log | PASS on retry |
| BKKPR15_16Stage4MeridianClosure4D | build-meridian.log | FAILED (100 error limit) |
| BKKPR15_16Stage4FineScaleReduction4D | build-fine-reduction.log | PASS |
| Accept.P1A (preliminary) | build-accept.log | PASS |
| BKKPR15_16Stage3GlobalIteration4D | build-global-iteration.log, -2.log, -3.log | PASS on third attempt |
| BKKPR15_16Stage3TwoScaleMove4D | build-stage3-move-2.log | FAILED (17 source diagnostics) |
| Accept.P1A (final; builds CassonReduction and GropeReduction as deps) | build-accept-2.log | PASS |
| BKKPR15_16Stage3Pairing4D | build-pairing.log, build-pairing-2.log | PASS on retry |
| BKKPR15_16Stage3ControlEnvelopes4D | build-envelopes.log, build-envelopes-2.log | PASS on retry |
| BKKPR15_16Stage4MeridianObstruction4D | build-meridian-obstruction.log | PASS |

Final build command:
```sh
PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Accept.P1A
```

## Files touched

New core files:
- BKKPR15_16Stage3GlobalIteration4D.lean
- BKKPR15_16Stage3CassonReduction4D.lean
- BKKPR15_16Stage3Pairing4D.lean
- BKKPR15_16Stage3ControlEnvelopes4D.lean
- BKKPR15_16Stage4FineScaleReduction4D.lean
- BKKPR15_16Stage4GropeNoSphere4D.lean
- BKKPR15_16Stage4GropeReduction4D.lean
- BKKPR15_16Stage4MeridianObstruction4D.lean

Existing unbuilt file edited: BKKPR15_16Stage3TwoScaleMove4D.lean (unsuccessful local proof repairs; no declarations removed/renamed). New acceptance: Poincare4DModern/Accept/P1A.lean. Report and build logs in coord_lead/W2/P1A/, append-only interface notes. No root import, manifest, vendor, source-book or frozen interface edits. Rechecked frozen SHA-256:
```
b4fb7e00045a4703c761c50c736ead8a05bc4482e6e68d47004019de332e4498  Outer/BKKPR20_ActiveEndToEndBridge5D.lean
20ad427b27293a898bc05ec333a6e6634c5a1cbad4661035d106d30c89e51533  Core/TwoScaleDETInterface4D.lean
6d095d9cd33a939e11e4ae883b1181d93912ce4b98c59a5e076e3412c2cc5123  Core/TwoScaleProp16Interface4D.lean
d3df933bac64d736741765b16ab27488594f6736d10cd5112e9478897bd4786a  Final/MasterReduction.lean
```

## Exact declarations (source signatures)

The following are copied from the compiled lane source signatures, in their module context (implicit section variables as in those files). Bodies omitted for theorems; the residual Prop definitions are reproduced in full. The remaining input/output data records are defined in the cited modules.

### BKKPR15_16Stage3GlobalIteration4D.lean

```lean
theorem stage3_stabilize_locallyFinite_edits
    {X : Type*} [TopologicalSpace X] {ι : Type*} {A : ι → Type*}
    (a : ℕ → ∀ i, A i) (U : ℕ → Set X) (E : ι → Set X)
    (hU : LocallyFinite U) (hE : ∀ i, IsCompact (E i))
    (hfixed : ∀ n i, Disjoint (U n) (E i) → a (n + 1) i = a n i) :
    ∃ (af : ∀ i, A i) (τ : ι → ℕ),
      ∀ i n, τ i ≤ n → a n i = af i
```

```lean
theorem stage3_iterate_local_step
    {X : Type*} [TopologicalSpace X] {ι : Type*} {A : ι → Type*}
    (U : ℕ → Set X) (E : ι → Set X)
    (I : ℕ → (∀ i, A i) → Prop)
    (a₀ : ∀ i, A i) (h₀ : I 0 a₀)
    (hU : LocallyFinite U) (hE : ∀ i, IsCompact (E i))
    (hstep : ∀ n a, I n a → ∃ b, I (n + 1) b ∧
      ∀ i, Disjoint (U n) (E i) → b i = a i) :
    ∃ (a : ℕ → ∀ i, A i) (af : ∀ i, A i) (τ : ι → ℕ),
      a 0 = a₀ ∧ (∀ n, I n (a n)) ∧
      (∀ i n, τ i ≤ n → a n i = af i)
```

```lean
theorem stage3_casson_finalize_of_local_edits
    (S : ℕ → Stage2BalancedDETData P δ)
    (U : ℕ → Set M) (E : ι → Set M)
    (hU : LocallyFinite U) (hE : ∀ i, IsCompact (E i)) (hE_lf : LocallyFinite E)
    (hE_sub : ∀ n i, Set.range ((S n).F₁ i).framing ∪ Set.range ((S n).G₁ i).framing ⊆ E i)
    (hfixed : ∀ n i, Disjoint (U n) (E i) →
      (S (n + 1)).F₁ i = (S n).F₁ i ∧ (S (n + 1)).G₁ i = (S n).G₁ i)
    (hdiag : ∀ i, ∃ b : ℕ, ∀ n, b ≤ n → ∀ x₁ x₂ u₁ u₂,
      ((S n).F₁ i).core x₁ = ((S n).G₁ i).core u₁ →
      ((S n).F₁ i).core x₂ = ((S n).G₁ i).core u₂ → x₁ = x₂ ∧ u₁ = u₂)
    (hoff : ∀ i j, i ≠ j → ∃ b : ℕ, ∀ n, b ≤ n →
      Disjoint (Set.range ((S n).F₁ i).core) (Set.range ((S n).G₁ j).core)) :
    Nonempty (Stage3CassonGeometricData P δ)
```

```lean
theorem stage3_casson_geometric_of_iteration_plan
    (S₀ : Stage2BalancedDETData P δ) (Q : Stage3CassonIterationPlan S₀) :
    Nonempty (Stage3CassonGeometricData P δ)
```


### BKKPR15_16Stage3CassonReduction4D.lean

```lean
lemma p1aBalancedRadius_le_casson (η_fill : ControlRadius) (t : HalfLine) :
    p1aBalancedRadius η_fill t ≤ p1aCassonRadius η_fill t
```

```lean
def P1ACassonIterationHyp : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι)
    (S2 : Stage2BalancedDETData P (p1aBalancedRadius η_fill)),
    Nonempty (Stage3CassonIterationPlan
      (S2.weakenForCasson (p1aBalancedRadius_le_casson η_fill)))
```

```lean
def P1AWhitneyCompletionHyp : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aCassonRadius η_fill)),
    ∃ S : Stage3CleanDualOutput P (p1aFineStage3Radius η_fill),
      (∀ i, (S.F' i).core = (A.F i).core) ∧
      (∀ i, (S.G' i).core = (A.G i).core) ∧
      Nonempty (Stage3FineScaleProp16Certificate S η_fill)
```

```lean
theorem p1aStage3Completion_of_casson_and_whitney
    (hcasson : P1ACassonIterationHyp) (hwhitney : P1AWhitneyCompletionHyp) :
    P1AStage3CompletionHyp
```


### BKKPR15_16Stage3Pairing4D.lean

```lean
theorem exists_stage3_whitney_doublePoint_pairs_of_casson
    (A : Stage3CassonGeometricData P δ) :
    ∃ (κ : Type) (pair : κ → Stage3WhitneyDoublePointPair P A.F),
      ∀ i j (x y : ClosedD2), (i, x) ≠ (j, y) →
        (A.F i).core x = (A.F j).core y →
        ∃ k s,
          (((pair k).firstDisc, (pair k).firstPoint s) = (i, x) ∧
            ((pair k).secondDisc, (pair k).secondPoint s) = (j, y)) ∨
          (((pair k).firstDisc, (pair k).firstPoint s) = (j, y) ∧
            ((pair k).secondDisc, (pair k).secondPoint s) = (i, x))
```

```lean
theorem exists_stage3_whitney_doublePoint_pairs_cover_of_casson
    (A : Stage3CassonGeometricData P δ) :
    ∃ (κ : Type) (pair : κ → Stage3WhitneyDoublePointPair P A.F),
      ∀ i j (x y : ClosedD2), (i, x) ≠ (j, y) →
        (A.F i).core x = (A.F j).core y →
        ∃ k s, (A.F i).core x =
          (A.F (pair k).firstDisc).core ((pair k).firstPoint s)
```


### BKKPR15_16Stage3ControlEnvelopes4D.lean

```lean
theorem stage3_exists_control_envelopes
    {M : Type*} [MetricSpace M] [LocallyCompactSpace M] {ι : Type*}
    (r : M → HalfLine) (hr : Continuous r)
    (hp : Tendsto r (cocompact M) (cocompact HalfLine))
    (A : ι → Set M) (hA : ∀ i, IsCompact (A i)) (hlf : LocallyFinite A)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ E : ι → Set M,
      (∀ i, IsCompact (E i)) ∧ LocallyFinite E ∧
      (∀ i, A i ⊆ E i) ∧
      (∀ i (x y : M), y ∈ A i → dist (r x) (r y) ≤ R → x ∈ E i)
```


### BKKPR15_16Stage4FineScaleReduction4D.lean

```lean
lemma p1aFineStage3Radius_le_outer (η_fill : ControlRadius) (t : HalfLine) :
    p1aFineStage3Radius η_fill t ≤ p1aRebasedOuterRadius η_fill t
```

```lean
lemma p1aFineStage3Radius_le_pipe (η_fill : ControlRadius) (t : HalfLine) :
    p1aFineStage3Radius η_fill t ≤
      chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega) t
```

```lean
lemma p1aGeometricRadius_le_outer (η_fill : ControlRadius) (t : HalfLine) :
    p1aGeometricRadius η_fill t ≤ p1aRebasedOuterRadius η_fill t
```

```lean
def P1AStage3CompletionHyp : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι)
    (_S2 : Stage2BalancedDETData P (p1aBalancedRadius η_fill)),
    ∃ S : Stage3CleanDualOutput P (p1aFineStage3Radius η_fill),
      Nonempty (Stage3FineScaleProp16Certificate S η_fill)
```

```lean
theorem exists_p1aFineProp16Output_of_stage3
    (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι}
    (S : Stage3CleanDualOutput P (p1aFineStage3Radius η_fill))
    (C : Stage3FineScaleProp16Certificate S η_fill) :
    ∃ OG : TwoScaleProp16_1Output P (p1aRebasedOuterRadius η_fill) η_fill,
      (∀ k : OG.κ, HasControlDiameter r
        (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 (by omega))
        (Set.range (OG.whitney k).framing ∪ Set.range (OG.outerCollar k).collarMap)) ∧
      (∀ k : OG.κ, HasControlDiameter r
        (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 (by omega))
        (OG.transverseCapSurf k).carrier)
```

```lean
theorem exists_p1aFineProp16Output
    (hStage3 : P1AStage3CompletionHyp) (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι) :
    ∃ OG : TwoScaleProp16_1Output P (p1aRebasedOuterRadius η_fill) η_fill,
      (∀ k : OG.κ, HasControlDiameter r
        (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 (by omega))
        (Set.range (OG.whitney k).framing ∪ Set.range (OG.outerCollar k).collarMap)) ∧
      (∀ k : OG.κ, HasControlDiameter r
        (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 (by omega))
        (OG.transverseCapSurf k).carrier)
```

```lean
lemma chainControlRadius_of_constant_value (ε : ControlRadius) (c : ℝ)
    (hc : ∀ t : HalfLine, ε t = c) {N : ℕ} (hN : 1 ≤ N) (t : HalfLine) :
    chainControlRadius ε N hN t = c / (4 * (N : ℝ))
```

```lean
lemma p1a_old_outerRadius_not_le_rebased :
    ¬ ∀ η_fill : ControlRadius, ∀ t : HalfLine,
      chainControlRadius (chainControlRadius η_fill 5 (by omega)) 2 (by omega) t ≤
        p1aRebasedOuterRadius η_fill t
```


### BKKPR15_16Stage4GropeNoSphere4D.lean

```lean
theorem exists_stage4_grope_neighborhoods_noSphere
    (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
    (hSmall : ∀ k, HasControlDiameter r
      (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
      (G_W k).toEmbeddedCappedGrope4D.carrier)
    (hOwn : ∀ k, Disjoint ((G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map)
      ((OG.outerCollar k).collarMap '' outerCollarClosedHalf))
    (hCross : ∀ k l, k ≠ l →
      Disjoint (G_W k).toEmbeddedCappedGrope4D.carrier
        (Set.range (OG.outerCollar l).collarMap)) :
    ∃ N₀ : OG.κ → Set M,
      (∀ k, Disjoint (N₀ k) OG.obstacleW) ∧
      (∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k)) ∧
      (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) ∧
      (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k)) ∧
      (∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf)) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap))
```

```lean
theorem assemble_twoScale_prop16_2_gropes_noSphere
    (h : Prop16_2GropePieceControl OG T A) :
    ∃ (N₀ : OG.κ → Set M)
      (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)),
      (∀ k, Disjoint (N₀ k) OG.obstacleW) ∧
      (∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k)) ∧
      (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) ∧
      (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k)) ∧
      (∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf)) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap)) ∧
      Pairwise (fun k₁ k₂ =>
        Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
          (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ →
        Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
          (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        (G_W k).stage1.toThickened.intSet)
```


### BKKPR15_16Stage4GropeReduction4D.lean

```lean
def P1AStage4TubingAttachments : Prop :=
  ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill),
    (∀ k : OG.κ, HasControlDiameter r
      (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
      (Set.range (OG.whitney k).framing ∪ Set.range (OG.outerCollar k).collarMap)) →
    (∀ k : OG.κ, HasControlDiameter r
      (chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega))
      (OG.transverseCapSurf k).carrier) →
    ∃ (T : ∀ k : OG.κ, Stage1PuncturedTubing (OG.b_W k)
        ((OG.outerCollar k).collarMap '' outerCollarInnerOpen))
      (A : ∀ k : OG.κ, Stage2BasisAttachments (T k).stage),
      Nonempty (Prop16_2GropePieceControl OG T A)
```


### BKKPR15_16Stage4MeridianObstruction4D.lean

```lean
theorem exteriorSphere_disjoint_disc_core
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill)
    (G : CInfFramedSphere M OG.obstacleWExt) (i : ι) :
    Disjoint (Set.range G.core) (Set.range (OG.disc' i).core)
```

