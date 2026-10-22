# Actual retained-cylinder geometry: full native target proved

The unchanged `Poincare4D.ActualRoundedRetainedTorus.nativeRetainedCylinderTarget`
is PROVED, with literal expanded raw consumer. The actual original cylinder is
globally native C∞, a full-map embedding, recovers the original height and cylDir,
and has injective native derivative at EVERY source point. An actual smooth
band diffeomorphism with inverse (cylDir, sh) is constructed internally.
ALL46 std3/safety passes across all 7 owned modules, including 14
internal/generated declarations (including 1 private declaration). Current
sources compile with zero warnings. No assigned native-target input remains open.

Contract `3603cb00153e9e420ec2d034fe9dc2642d9909ff`.
Exclusive scope `research/git_codex/actual_retained_cylinder_geometry/`.
Supplied spec seal `ab5831b40a87dd263d17a211e9fca103f3d68e0e`; supplied predecessor
host seal `3bd748fb8f66b2b84318c88077bc2b564a774721`. These are supplied provenance;
no Git command or author commit is claimed. All sealed previous scopes and
other-author work are unchanged.

## Frozen raw target and actual proof checkpoints

RetainedTorusTarget-001 passed with zero warnings before TARGET_FREEZE and every
new proof attempt. The ENTIRE target file is byte-identical to the supplied spec,
SHA256 `41f6a365b00b7a346f47f4f87d74189f265905a10b858755ce702ad5925797ca`.
It includes the unchanged original cylinderVector/cylinderPoint definitions and
norm proof; no convenient replacement sphere, Circle atlas or parameter map is
introduced. Its OTHER proposition originalRetainedTorusTarget is only a frozen
definition in this scope, not a theorem proved by this packet. The spec's matching
passing Target002 receipt/log are preserved in provenance/.

1. `ActualCylinderInverse.lean` / `build/ActualCylinderInverse-002.json`
   proves exact original height recovery, the literal sxy equation and actual
   cylDir recovery for the supplied cylinderPoint. Radius positivity follows
   from the real source heightWindow and a<1. The map bandPoint codRestricts
   the actual original P to the original sphereBand. bandInverse is exactly
   `(CompressionSphere.cylDir p, CompressionSphere.sh p)` with the real window
   membership proof. Both inverse identities are PROVED. Surjectivity onto the
   band reuses EXISTING CompressionSphere.cylinder_injective, with the actual
   recovered height giving equality of its original cylinder phase. This also
   reuses its old sxy_eq_smul_cylDir argument transitively; no old C0 torus
   coverage or angular clock theorem is reproved.
2. `ActualCylinderSmooth.lean` / `build/ActualCylinderSmooth-002.json`
   proves global native C∞ of the ACTUAL cylinderVector on Circle × heightWindow.
   The genuine Circle inclusion into ℂ is smooth in Circle's existing sphere
   atlas. Real.sqrt is composed only at the proved strictly positive argument
   1-h². The three actual components are assembled by the ordinary real
   Euclidean continuous-linear equivalence. Mathlib's actual smooth
   codRestrict_sphere, transported through the TRUE existing equality of the
   canonical sphere subsets, gives smoothness of the ORIGINAL cylinderPoint.
   The private equalSet_cylinder_codRestrict bridge transports the exact old
   atlas; it does not choose a new chart on the source sphere. bandPoint has
   the genuine induced open-subtype atlas.
3. `ActualCylinderBandDiffeomorph.lean` /
   `build/ActualCylinderBandDiffeomorph-004.json` proves smoothness of the
   ORIGINAL cylDir on sphereBand. The existing original sxy is nonzero there;
   its normalization is proved REAL smooth as `(norm z)⁻¹ • z`. The norm and
   its inverse are used only away from zero. This is real differential geometry,
   not holomorphic norm smoothness or a global Circle angle chart. The existing
   sealed original_sxy_smooth and original_sh_smooth are reused read-only.
   Smooth codRestrict to the original Circle and open heightWindow gives the
   actual smooth inverse. The definition cylinderBandDiffeomorph is consequently
   an ACTUAL diffeomorphism Circle × heightWindow a to sphereBand a, with both
   inverse identities and smoothness internally proved.

   The full original map embedding is the homeomorphism onto the real band
   followed by genuine open-subtype inclusion. For native rank, at each actual q
   the inverse is extended arbitrarily outside the open band, using q as a default.
   It is asserted smooth ONLY near P(q), via the actual open-subtype smoothness
   equivalence. The composite with P equals identity on the whole source, because
   P always lies in that open band. The genuine native mfderiv_comp identity gives
   a left inverse of the native derivative, hence injectivity. No derivative of
   an inclusion is assigned Id and no successful rank/frame input is supplied.
   No global smoothness of cylDir at the poles or of the arbitrary extension is
   asserted. All source points retain |h|<a<1/2 exactly as frozen.
4. `NativeRetainedCylinderMain.lean` /
   `build/NativeRetainedCylinderMain-001.json` exports
   `Poincare4D.ActualRetainedCylinderGeometry.nativeRetainedCylinderTarget_holds`.
   Its proposition is exactly the frozen nativeRetainedCylinderTarget, with
   ONLY the original a, 0<a and a<1/2 inputs, exact original P and actual native
   models. All four requested conclusions are actual produced proofs.
5. `NativeRetainedCylinderRawConsumer.lean` /
   `build/NativeRetainedCylinderRawConsumer-001.json` repeats the ENTIRE frozen
   native raw body, including its let-bound P, original recovery functions and
   native mfderiv. The verifier checks byte-for-byte statement equality.

CHECKPOINT1_ACTUAL_INVERSE_AND_SMOOTHNESS.json binds the author-compiled actual
inverse/recovery and C∞ modules, with immutable checkpoint1_objects/. Work
continued directly without ordinary review wait. CHECKPOINT2_FULL_NATIVE_TARGET.json
binds the actual band diffeomorphism, full raw theorem/consumer and final gate.

## Kernel safety, resources and preserved attempts

`build/AuditNativeRetainedCylinder-001.json` is the passing gate. Ownership is
checked by MODULE ORIGIN with export filtering off, including all private and
generated declarations and the owned cylinderPoint.congr_simp outside the author
namespace. All 46 owned declarations recursively use only propext,
Classical.choice and Quot.sound. Owned axioms, nonstandard axioms, unsafe,
partial and implementedBy are rejected. Actual supplier edges are checked through
owned proof-body closures: original cylinder uniqueness/recovery, actual sphere
atlas equality and vector smoothness, sealed original coordinate smoothness,
produced inverse/diffeomorphism, embedding, genuine local open-subtype inverse
and chain rule, native rank, full Main and exact raw consumer. Imported bank
constants are not counted as newly owned or claimed as a full-bank audit.

All 12 actual build attempts are preserved: 7 passed and 5 failed;
peak monitored live RSS 4087840768 bytes. No watchdog kill occurred.
Failures involved subtype-expression unfolding/layout, missing proof-only finite
rank facts and a continuous-linear coercion, unavailable derivative API guesses,
and inference that selected complex-field rather than REAL division smoothness.
The accepted normalization uses real inverse-norm scalar multiplication, and the
rank proof differentiates the produced actual local inverse. Deprecated branch
rewrite names from an earlier failure were corrected. No failure was repaired by
altering Target, adding a geometric success premise, changing the sphere/Circle
atlas or substituting another cylinder parameterization.

Every attempt has immutable source, log, environment and wrapper snapshots plus
source/object/log receipt hashes. Official Release Lean 4.35.0 was actually
version-checked and its binary SHA is verified. All builds use 8,000,000
heartbeats, a live 240-second watchdog and 5-GiB RSS cap. The supplied tested
prefix environment is reused with only the owned object directory prepended;
legacy advisory 900-second/40-GiB fields were explicitly set to the real 240/5
bounds. No reference dependency was rebuilt or written.

The first administrative delivery verification failed because the separately owned
supplier preparation environment changed after our copy, including its prefix.
That failure is preserved under verification/VerifyDelivery-001.*. Our actual
source-bound build environment remained unchanged across every attempt. The
EXACT old tested supplier environment was recovered read-only from its immutable
hash-named archive and copied to provenance/TESTED_SUPPLIER_ENVIRONMENT.json.
The corrected verifier binds our prefix to that exact snapshot, not the mutable
current supplier configuration. SUPPLIER_ENVIRONMENT_DRIFT.json records both
observed hashes and this distinction. No mathematical build or gate failed in
this administrative check, and no author proof/environment was changed.

Seven named supplier source/resolved-object pairs are pinned in
provenance/DIRECT_SUPPLIERS.json, with six matching successful historical
source/object receipts/logs. CanonicalCellSphere has the explicitly preserved
legacy limitation: no matching historical receipt was found in its named build
directory. Its source and the actual tested resolved object are pinned, without
inventing a receipt or rebuilding it. The inspected CellSphereTangent API remains
available; this rank proof uses the actual smooth inverse instead of redoing
its tangent-range theorem. No other author's clock/profile/sigma proof is supplied
or duplicated by this packet.

## Handoff and honest remaining scope

Run `python3 research/git_codex/actual_retained_cylinder_geometry/environment/verify_delivery.py`.
It verifies frozen source/spec equality and chronology, official compiler,
all attempts/snapshots, current source/object bindings and local import chronology,
CP1 objects, exact raw signature, full ALL46 coverage, named supplier resolution,
actual bounds and bounded preparation time. Final artifacts: RECEIPT.json,
MANIFEST.json, HOST_COMMIT_FILES.json, BUILD_ACCOUNTING.json and REMAINING_DAG.json.
The host manifest lists only this new exclusive scope; binary objects are
local-only and separately hash-bound. The coordinator owns host commit.

There is NO missing input in the assigned native cylinder target. Clock selection,
local IFT, trimmed phase coverage and the actual original sphere/sigma consumer
remain with Bottom/root's existing assignment. This packet does not prove
originalRetainedTorusTarget, turn a one-hit statement into an algebraic dual,
or close Casson/DET or the original global theorem. No new model, Git command,
foreign/other-scope write, public push, account/security/UI change or dependency
rebuild occurred.
