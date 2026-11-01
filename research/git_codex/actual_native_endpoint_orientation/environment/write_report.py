#!/usr/bin/env python3
import datetime,json,re
from pathlib import Path
r=Path(__file__).resolve().parent.parent
j=json.loads((r/'build/AuditEndpointOrientationFinal-001.json').read_text());assert j['exit_code']==0
log=Path(j['log_path']).read_text();count=int(re.search(r'^COUNT\t(\d+)$',log,re.M)[1]);rows=re.findall(r'^AUDIT\t[^\n]+$',log,re.M);private=sum(x.split('\t')[2]=='true' for x in rows);generated=sum(x.split('\t')[3]=='true' for x in rows)
a=[json.loads(p.read_text()) for p in (r/'build').glob('*.json')];passed=sum(x['exit_code']==0 for x in a);failed=len(a)-passed;peak=max(x['peak_rss_bytes'] for x in a)
s='''# Actual native endpoint orientation: genuine partial proof packet

**The full frozen nativeEndpointOrientationConstancyTarget remains UNPROVED.**
This packet proves actual second-tube frame construction, native normal-column
normalization, endpoint block determinant/kappa identification, genuine ambient
orientation/frame comparison at endpoints, native TOTAL-space continuity of the
two sphere columns, and the pointwise own-factor endpoint conversion. The
preferred-chart constancy of the full auxiliary frame sign remains the exact
missing producer; no successful frame or constancy hypothesis was added to hide it.

Human contract `2a7bf7e63f5b84745cb9198d8dab9bdbc49b0011`.
Exclusive scope `research/git_codex/actual_native_endpoint_orientation/`.
Predecessor host seal from the task: `5ff4d7db3d9d0e7a34dfc648294abeecf3bee43f`.
Spec `aea4d5ceea63482585271f28f63011b390cb805c`.
No Git, new models/subagents, foreign writes, predecessor rewrites, UI, push,
network/account/billing changes, supplier recompilation or bank census occurred.
The coordinator owns host commit. No author commit SHA is claimed.

## Frozen target, exact original inputs, and actual new proofs

`source/NativeOrientationTarget.lean` is unchanged from the accepted spec,
SHA256 `8763b48f4bd5976883f52e09381ff50bbcfd80d92a91e747f556ff4347c6383c`.
Target-001 passed before TARGET_FREEZE and before ANY new proof attempt; the
Target was never edited. Its TWO inherited unused explicit E-binder warnings
are intentionally preserved. All other current proof/consumer/gate builds have
zero warnings. The Target typechecks; that is not a claim that its theorem is proved.

All new mathematical constants are in `Poincare4D.ActualNativeEndpointOrientation`.

1. `ActualSecondTubeFrame.lean` constructs `rightSpherePair` from the SAME γR
   velocity and the actual `CanonicalSphereArcNormal.canonicalNativeNormal`.
   Independence is supplied internally by the genuine CROSS-normal theorem,
   SAME original γR regularity on Icc ONLY, and the actual ribbon smoothness.
   The normal is not replaced by a coordinate quarter-turn. `rightTubeFrame` is
   an ACTUAL CLE from E2×E2 to NativeFour at the SAME second-tube point
   wholeTube Q S (b,γR t), built from its true wholeTubeDerivativeAt.
   `ballInclusion` retains the ACTUAL open-normal-ball inclusion derivative as
   a CLE. The true chain-rule theorem `second_tube_normal_derivative` proves
   DN(dTube v)=ballInclusion(b)(v.1). The normal columns are normalized with that
   CLE's actual inverse. No inclusion derivative or normalBallValueDerivative
   was assigned Id. The output reading is PROVED to be exactly v.1.
   `rightTubeFrame_sphere_columns` proves the other two columns are precisely
   originalRightDerivative E t. `endpoint_frame_reading` identifies this reading
   with the old NS only at the TWO actual original meetings, using their real
   point equality; it makes no such identification along the lower arc elsewhere.
2. `EndpointFrameBlock.lean` proves the explicit 2+2 block matrix with lower
   blocks Id and zero, and proves its determinant is the upper-right block's
   determinant. This explicitly uses the even block-swap parity. Its specialization
   to the PRODUCED original frame gives the actual equality

       originalPairOrientation(E,t) * rightFrameDet(E,t) = originalRightNormalDet(E,t).

   All normal/sphere coordinates are the literal old coordinates. Nonzero pair
   determinant comes from the existing real original endpoint transversality
   producer. `endpoint_kappa_eq_frame_sign` consequently proves the old κ equals
   integerSign(rightFrameDet) AT THE ENDPOINTS ONLY. No successful frame is a raw
   input to this specialized original-data theorem.
3. `EndpointPointwiseConversion.lean` proves nativeOrientationCorrection squared
   is one, correctedEndpointFactor squared is one and is ±1 at each endpoint,
   and the genuine OWN-factor conversion

       correctedEndpointFactor(oX,E,t) * orientedEndpointCoefficient(oX,E,t)
         = integerSign(endpointDelta(E,t)).

   It actually consumes endpointOrientationFactor_sq and the existing actual
   endpoint coefficient conversion. This is not the requested common χ(0)
   conversion: replacing the own factor by χ(0) requires the missing constancy.
4. `NativeFrameOrientationAlgebra.lean` puts the produced frame into the exact
   native E4 basis via euclideanCoordinates4 and splitEuclideanEquiv. It proves
   its linear determinant is the previously computed rightFrameDet, using genuine
   conjugation invariance, and proves this determinant is nonzero on Icc.
   `native_orientation_comparison` proves the actual orientation/determinant
   comparison against the FROZEN literal standardNativeOrientation. It uses the
   real orientation map/determinant lemmas and the genuine ambientSmoothOrientation
   derived from the SUPPLIED ManifoldOrientation oX. `auxiliaryOrientationSign`
   is a computed ambient-versus-frame comparison at the SECOND tube point. It
   is not defined to be constant. `corrected_endpoint_eq_auxiliary_sign` PROVES
   χ(t)=this auxiliary sign at t=0 and t=1 only. The native coordinate matrix or
   ambient orientation's pointwise native values are never asserted continuous.
5. `ActualFrameSphereContinuity.lean` proves genuine native TOTAL-tangent-bundle
   continuity of the right velocity and canonical CROSS columns, through the
   actual tangent maps of γR and normalSlice Q S b. It uses the genuine existing
   canonicalNativeNormal_continuous theorem. These statements remain valid even
   though untransported native coordinate vectors need not be continuous. This
   does not yet prove preferred-chart continuity for the full four-frame.
6. `NativeOrientationCheckpoint.lean` exports these actual original-data results
   with the ENTIRE original raw X/oX/r/s/O/T/Q/S/a/b/A/γL/γR/E telescope and no
   additional geometric success premise. `NativeOrientationConsumer.lean` repeats
   that full original telescope and the exact PARTIAL conclusion explicitly.
   The verifier checks their byte-for-byte agreement and their original prefix
   against the frozen Target. This is an exact raw CHECKPOINT consumer, not a
   claimed consumer proving the unproved full constancy Target. No theorem called
   nativeEndpointOrientationConstancyTarget_holds was introduced.

## Real author checkpoints, kernel safety, and preserved failures

`CHECKPOINT1.json`, `build/AuditEndpointFrameCP1-002.json`: actual second-tube
frame, endpoint κ comparison and own-factor conversion, ALL47 std3/safety.
All five successful checkpoint objects are copied and hash-bound in
checkpoint1_objects/. After this author-compiled checkpoint, work continued
immediately to the actual orientation comparison and sphere-column continuity.
No routine review wait was requested.

`CHECKPOINT2.json`, `build/AuditEndpointOrientationFinal-001.json`: the real
partial Main/expanded consumer and all proofs, ALL{count} across ten modules.
All owned declarations are checked by MODULE ORIGIN, with export filtering off,
including declarations outside the author namespace (for example a generated
Orientation.congr_simp), {private} private and {generated} internal/generated entries.
Only propext, Classical.choice and Quot.sound are allowed recursively. Owned
axioms, sorryAx, unsafe, partial and implementedBy are rejected. Supplier-edge
checking traverses OWNED generated proof bodies, because Lean extracted some
true regularity inputs into generated helper proofs. Imported bank declarations
are not counted as owned or subjected to a full bank audit.

{attempts} actual builds, {passed} successful and {failed} failed; peak live RSS {peak:,}
bytes. All failed source snapshots/logs/receipts are preserved. Failures concern
actual namespace/model/binder elaboration, two missing zero-block simplifications,
redundant tactics, determinant coercions, and an initial gate that checked only
direct proof edges and missed generated proof-helper edges. The gate was fixed
to follow those OWNED helper bodies; its failure was not erased. No failure was
repaired by inserting desired frame/constancy/sign premises or altering Target.

Every build used official Release Lean 4.35.0, 8,000,000 heartbeats, a 240-second
watchdog and live 5-GiB RSS cap. Source/environment/log/object hashes and immutable
snapshots are bound by each receipt. The prepared read-only package-prefix union
and split payloads were reused; no supplier was rebuilt or written.
`provenance/DIRECT_SUPPLIERS.json` binds eight named API source/object pairs and,
where provided, matching successful source/object/log receipts. The two legacy
parallel/normal-reading source pins had no historical receipt supplied; that
limitation is explicit. No historical receipt is invented for them. The named
orientation transport/pullback APIs were read and pinned separately as PENDING
APIs, not falsely marked as an applied constancy proof.

`environment/verify_delivery.py` verifies freezes, chronological builds and local
imports, all attempts, current kernel objects, CP1 object snapshots, standard-three
all-owned coverage, named supplier resolution, the exact expanded checkpoint
consumer and the honest OPEN full-Target status. It produces immutable
RECEIPT.json / MANIFEST.json and the exact HOST_COMMIT_FILES.json for coordinator
commit. Binary objects are local-only and separately hash-bound.

## Exact honest remaining DAG

The missing mathematical producer is

    IsLocallyConstant (fun t : Icc (0:ℝ) 1 => auxiliaryOrientationSign oX E t t.property).

It must be proved for the ACTUAL produced rightTubeFrame and supplied oX, without
adding a frame-continuity or constancy certificate as a new raw hypothesis.
The required substep is continuity of the full frame after transporting all four
columns to ONE genuine preferred chart near each t. The two sphere columns now
have native total continuity. The normal columns still need their actual
whole-tube/chart transport argument, with the fixed b inclusion inverse retained.
Then genuine ambientSmoothOrientation preferred-chart local constancy and the
existing orientation transport-variation API can give local constancy of the
auxiliary comparison. Preconnected Icc will give equality at 0 and 1. Combining
that equality with corrected_endpoint_eq_auxiliary_sign gives χ(0)=χ(1); the own
factor conversion then yields the frozen common-χ(0) conversion. Neither that
local-constancy producer nor these final full-Target conclusions is proved here.

In particular: do NOT assert κ or χ along the LOWER arc is constant for every t;
only compare the auxiliary SECOND-tube sign at the two meetings. No globally
continuous native coordinate frame or native orientation field is asserted. No
Boundaryless X assumption was added. The actual original-sphere identification
supplier recorded by the task at edc0a07b1293da7fce3097d441b37db33af1f24c was not
duplicated or consumed: full original sheet germs/geometric label comparisons
are separate from this constancy proof. Arbitrary SignedFamilyGeometry.sign
labels are not made geometric here. Oriented/group-ring vanishing, Whitney/DET,
2–3 cancellation, framed plumbing and the original Poincare theorem remain
separate downstream obligations. This packet claims none of them.
'''.format(count=count,private=private,generated=generated,attempts=len(a),passed=passed,failed=failed,peak=peak)
(r/'REPORT.md').write_text(s)
remaining=dict(local_contract='PARTIAL_GENUINE_GEOMETRIC_CHECKPOINT',full_raw_target_proved=False,common_chi_conversion_proved=False,completed=['actual SAME right-tube frame from real derivative and CROSS pair','actual inverse inclusion normalization and native normal reading identity','actual endpoint-only block determinant and kappa/frame sign comparison','genuine ambient orientation/frame comparison at endpoints','actual native total continuity of right sphere velocity/cross columns','own endpoint factor square-one, sign, and own-factor coefficient conversion','full original raw checkpoint telescope and expanded consumer'],missing_actual_producer='IsLocallyConstant (fun t : Icc (0:ℝ) 1 => auxiliaryOrientationSign oX E t t.property)',pending=['full four-frame continuity in actual preferred charts, including true normal-column transport','actual auxiliary ambient/frame comparison local constancy on Icc','preconnected endpoint equality chi(0)=chi(1)','assembly of full frozen common-chi coefficient conversion'],new_success_premise_added=False,false_lower_arc_all_times_constancy_claim=False,downstream=['original sheet germ and genuine label comparisons (not duplicated)','actual oriented/group-ring vanishing','Whitney/DET, framed plumbing, 2-3 cancellation and original Poincare theorem'],full_theorem_claim=False)
(r/'REMAINING_DAG.json').write_text(json.dumps(remaining,indent=2)+'\n')
(r/'provenance/DELIVERY_TIME.json').write_text(json.dumps(dict(prepared_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),all_real_builds_finished=True,full_target_proved=False),indent=2)+'\n')
print('Prepared honest PARTIAL report from ALL'+str(count)+' actual gate and '+str(len(a))+' preserved attempts')
