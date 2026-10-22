# Actual compression coordinates: global smoothness and hemisphere rank proved

Both unchanged frozen targets are PROVED:
`Poincare4D.ActualCompressionHemisphereRankSpec.compressionCoordinatesSmoothTarget`
and `Poincare4D.ActualCompressionHemisphereRankSpec.compressionHemisphereRankTarget`.
The literal expanded raw consumers, explicit pole consumer and closed-cap-region
consumer compile. ALL37 std3/safety passes over 5 owned modules, including 9
internal/generated declarations and 0 private declarations. Current builds have
zero warnings. No input remains open in these two assigned targets.

Contract `091078c9610c5b5c23d425154c4bd1f5f9f86571`.
Exclusive scope `research/git_codex/actual_compression_hemisphere_rank/`.
Supplied frozen-spec seal `c5921afaba69adea5a3c2b7283a40997cbe0a069`; supplied
predecessor host seal `ba52d2b36422c70367417543f2f09a5307c522e6`.
These are supplied provenance, not independently obtained author Git commits.
All prior C2 scopes, the original compression sphere and simultaneous Bottom
rounding author scope remain unchanged.

## Freeze and exact new mathematical producers

CompressionHemisphereRankTarget-001 passed with no warnings before TARGET_FREEZE
and every new proof attempt. Target is unchanged from the exact supplied source,
SHA256 `e888401e7b1d0dd14d9e1dab7c0992482215df8860b32a2eeeadda9e8fffb789`.
The spec's matching passing target receipt/log are also preserved in provenance/.

`source/CompressionCoordinateDifferentials.lean`, accepted receipt
`build/CompressionCoordinateDifferentials-003.json`, constructs ordinary real
continuous-linear coordinate projections on E3 and the literal horizontal complex
projection. It PROVES equalities with the ORIGINAL CompressionSphere.sh,
CompressionSphere.sxy and CompressionSphere.capCoord. The last is still exactly
(2 / Real.sqrt 3 : ℝ) • sxy. Global native C∞ smoothness follows from these real
continuous-linear maps composed with the actual cellBoundary3_val_smooth supplier.
The original transported canonical CellBoundary 3 atlas is unchanged.

The same module exports the three exact native derivative identities. The
original sxy derivative is horizontalProjection composed with the TRUE sphere
inclusion derivative; capCoord uses capProjection composed with that SAME
inclusion derivative. The chain rule uses the actual mfderiv_comp and the
ordinary continuous-linear derivative. Only normed MODEL tangent fibers are
canonically identified when simplifying the model-linear derivative. The moving
sphere tangent plane is never identified with a globally fixed horizontal plane.
The literal named global smoothness theorems are original_sh_smooth,
original_sxy_smooth and original_capCoord_smooth; the frozen smoothness target
is discharged by compressionCoordinatesSmoothTarget_holds.

`source/CompressionHemisphereRankMain.lean`, accepted receipt
`build/CompressionHemisphereRankMain-002.json`, proves nonzero 2/√3 and the actual
kernel/rank argument. For a source kernel vector u, put v=d(inclusion)_p u.
The cap chain identity and nonzero scalar give horizontalProjection(v)=0,
hence v₀=v₁=0. The EXISTING cell_sphere_inclusion_range theorem gives
inner(p.val,v)=0 using the true radial orthogonal complement. Existing
real_inner_dot and the literal THREE-coordinate calculation give

    (CompressionSphere.sh p) * v₂ = 0.

The ONLY geometric rank premise is the frozen sh p≠0; therefore v₂=0 and v=0.
EXISTING cell_sphere_inclusion_injective then gives u=0. Subtracting two source
vectors yields the exact injectivity of the original native capCoord derivative.
No CrossProduct or tangent-range supplier is rebuilt or reproved.

The exported original_capCoord_derivative_injective and
compressionHemisphereRankTarget_holds use no sxy≠0 premise. The explicit
original_pole_derivative_injective consumer accepts sxy p=0: the ORIGINAL sphere
equation forces nonzero height, so BOTH poles are included. There is no global
injectivity claim for capCoord and no rank assertion at the equator.

`source/CompressionHemisphereRankRawConsumers.lean`, receipt
`build/CompressionHemisphereRankRawConsumers-001.json`, repeats BOTH entire
frozen target bodies literally, using the exact IPlane alias and original maps.
The delivery verifier checks byte-for-byte expanded statement agreement.
It additionally exports exact_raw_closed_cap_region_rank:
for every p and b>0 with b≤|sh p|, the same cap derivative is injective. This
includes the exact closed thresholds ±b; it asserts no open constant germ there
and does not construct or differentiate any rounding profile.

## Checkpoints, actual owned gate and all preserved attempts

CHECKPOINT1_SMOOTHNESS_AND_NATIVE_CHAIN.json binds the author-compiled global
smoothness and exact derivative identities, with immutable checkpoint1_objects/.
Work continued directly through the authorized rank/consumer checkpoint without
an ordinary review wait. CHECKPOINT2_BOTH_TARGETS.json binds all current sources,
objects and receipts to `build/AuditCompressionHemisphereRank-001.json`.

The passing gate audits ownership by MODULE ORIGIN, with export filtering off,
including generated/private entries and any owned declarations outside the main
namespace. All 37 owned declarations recursively use only propext,
Classical.choice and Quot.sound. Owned axioms, nonstandard axioms, unsafe, partial
and implementedBy are rejected. Actual supplier edges are checked through owned
proof-body closures: canonical sphere inclusion smoothness, native chain rule,
true radial range/injectivity, actual inner-product calculation, full rank,
exact raw consumers and the explicit original pole equation. Imported bank
constants are not represented as newly owned or a fresh full-bank audit.

All 8 build attempts are preserved: 5 passed and 3 failed;
peak monitored live RSS 4027908096 bytes. No watchdog kill occurred.
The first failure exposed an unconstrained differentiability-order metavariable,
fixed by explicitly choosing ∞. The second required simplifying canonical
normed-model tangent-fiber maps in the model-linear derivative; the moving
sphere inclusion was retained. The rank failure used unavailable selector/
dot-product lemma names; definitional complex projections and the actual
unqualified dotProduct resolved it. No failure was repaired by a target edit,
success premise, nonpolar restriction or different cap coordinate.

All source snapshots/logs/receipts and environment/wrapper snapshots are immutable
and SHA-bound. Every build uses the actually version-checked official Release
Lean 4.35.0 binary, 8,000,000 heartbeats, a 240-second wall watchdog and a 5-GiB
live RSS cap. The supplied tested merged prefix environment is reused, including
the canonical-sphere CrossProduct namespace overlay and exact old IPlane model
module. No reference dependency was rebuilt or written.

Six named supplier source/actual resolved-object pairs are pinned in
provenance/DIRECT_SUPPLIERS.json. Five have matching successful historical
source/object receipts and logs. CanonicalCellSphere is a legacy source/object
pin for which no matching historical receipt was found in its named build
directory. That provenance limitation is explicit; no historical receipt is
invented, no supplier rebuild is claimed, and it is not a mathematical assumption
added to either target. Current own builds and recursive standard-three checks
use the exact tested imported object and actual canonical-sphere API.

## Handoff and honest residual scope

Run `python3 research/git_codex/actual_compression_hemisphere_rank/environment/verify_delivery.py`.
It verifies exact freeze chronology, compiler SHA, all attempts and snapshots,
current source/object matching, import chronology, immutable CP1 objects, exact
expanded raw consumers, complete ALL37 coverage, named supplier resolution and
bounded preparation time. Final artifacts: RECEIPT.json, MANIFEST.json,
HOST_COMMIT_FILES.json, BUILD_ACCOUNTING.json and REMAINING_DAG.json. Host manifest
contains only this new exclusive scope; binary objects are local-only and
separately hash-bound. The coordinator owns host commit.

There is NO missing input in either assigned target. This leaf does NOT construct
rounding profiles, the actual ambient collar, central/transition-region rank,
whole compression-sphere immersion, orientation, separation or an algebraic dual.
At ±b the profile author must use genuine vanishing derivatives on the closed
constant sides, not a fabricated open constant germ. Bottom's rounded-compression
scope is read-only and was not edited. Global capCoord injectivity and equator
rank are not asserted. No original whole-compression or Poincare theorem is claimed.

No Git, new models/subagents, foreign/other-scope writes, dependency rebuild,
full-project scan/review, UI, network/account/billing change or push occurred.
