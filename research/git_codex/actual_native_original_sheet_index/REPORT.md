# Actual native original-sheet index: both frozen targets proved

Both unchanged targets in NativeSheetIndexTarget are PROVED:
`Poincare4D.ActualNativeSheetIndexSpec.twoSheetGermIndexTarget` and
`Poincare4D.ActualNativeSheetIndexSpec.originalBandSphereIndexTarget`.
Both literal expanded raw consumers and the original-band two-endpoint sum-zero
iff compile. ALL23 std3/safety passes across all 8 owned modules, including 7
generated/internal declarations and 0 private declarations. Current builds have
zero warnings. No input remains open in the assigned two targets.

Contract `8d5cd90066283e3057f6359aab032ea8451b6759`.
Exclusive scope `research/git_codex/actual_native_original_sheet_index/`.
Supplied spec seal `66c72b50fb980bd57998bb5a91fa78286a684b53` and predecessor
host seal `0fdeb69a29d3a977f4bfc6cbfb7d09c0698dea24` are recorded as supplied;
no Git command was used to claim an independent author commit.

## Freeze and actual mathematical producers

Target001 passed with exit 0 and zero warnings before TARGET_FREEZE and every
proof attempt. Target was copied exactly from the named frozen spec and never
edited, SHA256 `1176d301ded194674e4cf2c457b782ff6b38ed47847c83a624d59b49c267f424`.
The spec's passing Target002 receipt/log are preserved in provenance/.

1. `ActualSphereGermDerivatives.lean` / `build/ActualSphereGermDerivatives-001.json`
   proves the actual chain-rule comparison for ANY full two-dimensional sheet
   germ in the target. It keeps mfderiv of originalSphereSourceDiffeomorph as the
   actual precomposition; it never assigns that derivative Id. Equality of
   derivatives comes from full neighborhood equality, not just matched-arc
   values or a point equality. The actual source diffeomorphism's smoothness is
   consumed. Separate point equality is obtained from the same full germ, and
   both original endpoint derivatives are identified with the literal old
   originalLeftDerivative/originalRightDerivative. The true native basepoint
   equalities and mathlib mfderiv_congr_point transport the slice derivative
   without rewriting dependent tangent instance arguments incorrectly.
2. `ActualOutwardSourceChange.lean` / `build/ActualOutwardSourceChange-002.json`
   derives the native ordered pair change from the existing actual outward
   spherePositiveChangeTarget_holds, ambient velocity chain, canonical CROSS
   normal inclusion and injectivity of the genuine tangent inclusion. The
   coefficients are exactly changeA/changeB from the frozen target, and the
   determinant is exactly changeFactor > 0. It proves the literal sheet-matrix
   source action with matrix [[a,-b],[b,a]]. There is no arbitrary native-coordinate
   determinant positivity assumption and no replacement of the CROSS normal.
3. `TwoSheetGermIndexCore.lean` / `build/TwoSheetGermIndexCore-003.json`
   proves the full reusable first target. BOTH actual source changes are
   produced for the original meeting and the supplied regular arcs through its
   two original sphere points. Existing jointMatrix_source_det gives precisely

       sphereJointDet = cL * cR * originalJointDet E t,
       0 < cL, 0 < cR.

   The existing real original endpoint producer supplies nonzero originalJointDet.
   Existing localSign_sources_pos supplies sign invariance. The full first-sheet
   germ identifies the ambient point used in nativeOrientationCorrection, giving
   orientedSphereIndex = orientedEndpointCoefficient and the ±1 result. The
   actual original_endpoint_index_independent theorem and the COMPLETE sealed
   nativeEndpointOrientationConstancyTarget_holds give

       actualCoorientedArcIndex ... ηL sL
         = correctedEndpointFactor oX E 0 * orientedSphereIndex ... .

   No new orientation-constancy or desired sign premise is introduced, and the
   endpoint constancy producer is reused rather than redone.
4. `OriginalBandSphereIndexMain.lean` / `build/OriginalBandSphereIndexMain-003.json`
   proves the full original-band target. It produces the FullLevel manifold
   instance from the target's actual regular-band lemmas, without Boundaryless.
   original_selected_native_maps gives BOTH full two-dimensional global maps;
   these supply the germs internally. original_selected_family_smooth gives
   smoothness on the real metric-sphere source. The SAME g, R, B, target level t,
   selected v and transported belt/attaching tubes are retained. No slice is
   reselected, and a nonzero parallel sphere is not identified with the old zero
   belt sphere. The maps remain literally originalParallelBeltFamily D₂ h₂ B t ht v
   and originalAttachingFamily D₃ h₃ B t ht. No germ or sign-success input was added.
5. `NativeSheetIndexRawConsumers.lean` /
   `build/NativeSheetIndexRawConsumers-001.json` repeats BOTH entire frozen
   telescopes and conclusions literally, including all regularity, matching,
   let-bound charted/manifold instances and actual named original maps.
   The delivery verifier compares both statements byte-for-byte with Target.
6. `NativeSheetIndexCancellation.lean` /
   `build/NativeSheetIndexCancellation-002.json` proves the actual original-band
   interface at the two actual endpoints: the sum of geometric oriented indices
   is zero iff the sum of cooriented indices is zero. It internally specializes
   the original-band result to the actual γL/γR at 0 and 1, deriving their regularity
   on Icc and using the sealed common factor's ±1 result. Its original band raw
   telescope has no extra success or vanishing input. The unused edge binder is
   named _E solely for the linter; the proof consumes that exact supplied E.
   This theorem proves NEITHER sum zero. It assigns no SignedFamilyGeometry label.

## Checkpoints, exact kernel coverage and preserved failures

CHECKPOINT1_GERM_DERIVATIVES.json binds the author-compiled full-germ derivatives;
CHECKPOINT2_TWO_SHEET_GERM_TARGET.json binds the full first target and actual source
changes. Their immutable object snapshots are under checkpoint1_objects/ and
checkpoint2_objects/. Development continued directly through the authorized
checkpoints without ordinary review waits. CHECKPOINT3_BOTH_TARGETS.json binds
the final full targets, raw consumers and actual sum iff to the all-owned gate.

`build/AuditNativeSheetIndex-001.json` is the passing gate. Ownership is determined
by MODULE ORIGIN with export filtering off, including all private/generated
entries whether or not they lie in the main namespace. All 23 owned declarations
recursively use only propext, Classical.choice and Quot.sound. The gate rejects
owned axioms, nonstandard axioms, unsafe, partial and implementedBy. It follows
owned proof-body closures to verify actual supplier edges: full-germ chain rule,
source diffeomorphism, sphere positive change/CROSS inclusion, BOTH matrix
factors and local sign algebra, actual arc independence, COMPLETE endpoint
constancy, actual selected maps and smoothness, both targets and raw consumers.
It does not represent imported bank declarations as newly owned or claim a
fresh full-bank audit.

All 14 build attempts are preserved: 9 successful and 5 failed;
peak monitored live RSS 4153507840 bytes. No watchdog kill occurred.
Failures were one scalar commutativity simplification, two native/dependent
basepoint rewrite issues, a no-progress dsimp and a negative-unit sum simplification.
One earlier successful band build had a linter suggestion; the accepted current
source was corrected and recompiled with no warnings. Failed source snapshots,
logs, receipts, and environment/wrapper snapshots are all immutable and hash-bound.
No failure was repaired with a new successful-output assumption or a Target edit.

Every build uses the same actually version-checked official Release Lean 4.35.0
binary, 8,000,000 heartbeats, a 240-second wall watchdog and a 5-GiB live RSS cap.
All source/environment/wrapper/object/log hashes and build chronology are checked.
Ten named supplier source/object pairs, each with a matching passing historical
receipt and log, are pinned under provenance/DIRECT_SUPPLIERS.json. Their actual
objects are resolved from the inherited read-only prefix environment. No supplier
bank was rebuilt or written and no whole-project search or review was performed.
All earlier sealed C2 sources and receipts remain unchanged.

## Handoff and honest remaining DAG

Run `python3 research/git_codex/actual_native_original_sheet_index/environment/verify_delivery.py`.
It verifies freeze chronology, official compiler, every attempt/snapshot/log,
current objects, checkpoint objects, exact expanded consumers, original-band iff
prefix, ALL23 coverage, all ten source/object/receipt supplier pins and bounded
preparation time. Final artifacts are RECEIPT.json, MANIFEST.json,
HOST_COMMIT_FILES.json, BUILD_ACCOUNTING.json and REMAINING_DAG.json.
The exact host manifest lists only this new exclusive scope; binaries are
local-only and separately hash-bound. The coordinator owns host commit.

No missing input remains in these two frozen targets or the requested sum iff.
The arbitrary family sign field is NOT identified with the geometric index here.
Pairwise/group-ring vanishing, incidence comparison before/after parallel
replacement, actual embedded Whitney disks, DET, framed plumbing, handle
cancellation and the original Poincare theorem remain separate downstream work.
In particular an iff between zero sums supplies neither vanishing assertion.
No broader original theorem completion is claimed.

No Git, new models/subagents, foreign/other-scope writes, supplier rebuild,
UI, network/account/billing change or push occurred.
