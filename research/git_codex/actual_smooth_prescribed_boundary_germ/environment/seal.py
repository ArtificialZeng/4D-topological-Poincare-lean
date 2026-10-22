#!/usr/bin/env python3
import pathlib,json,hashlib,datetime
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
f=json.loads((r/'FINAL_VERIFICATION.json').read_text());start=datetime.datetime.fromisoformat('2026-10-22T16:26:06+00:00');end=datetime.datetime.now(datetime.timezone.utc);elapsed=(end-start).total_seconds();assert elapsed<1800
(r/'RUN_ACCOUNTING.json').write_text(json.dumps(dict(started_at=start.isoformat(),sealed_at=end.isoformat(),elapsed_seconds=elapsed,budget_seconds=1800,per_compiler_timeout_seconds=240,per_compiler_rss_limit_bytes=5368709120,watchdog='Darwin proc_pid_rusage resident_size every 0.25 seconds, fail closed',attempts=f['attempts'],successes=f['successes'],failures=f['failures'],watchdog_failures=f['watchdog_failures'],peak_rss_bytes=f['peak_rss_bytes'],git_used=False,models_dispatched=False,foreign_writes=False,pushed=False,delivery='BOUNDED_PARTIAL_PROOF_PACKET',assigned_target_complete=False,original_theorem_complete=False),indent=2)+'\n')
(r/'REPORT.md').write_text(f'''# Actual smooth prescribed boundary germ: genuine partial proof packet

Status: PARTIAL. The unchanged `smoothPrescribedBoundaryGermTarget` is NOT proved.
No theorem `_holds` for that full target is exported. Full CP1 (all anchor germs
and their gluing) and CP2 (new smooth section and relative nonzero homotopy) remain
open. The source contains actual compiled native geometric progress, not a
conditional full-target wrapper. All residual inputs/outputs are distinguished below.

Human-supplied root contract: 47c07579a36c44dbd098db838c685fe10e93e4fe.
Only NEW research/git_codex/actual_smooth_prescribed_boundary_germ was written.
No Git, new models, UI, foreign writes or push. Root owns the host commit.

## Frozen exact original target

source/SmoothPrescribedGermTarget.lean is BYTE-FOR-BYTE the immutable SPEC source
from actual_zero_framing_next_spec, human-supplied commit
848bd2388041f203106393831cc7965e92cdee77. Its SHA256 remains
724aca207e3b9a9a13fd11ce40a0077358e2650b88b314b59c8270bf5aca39e2.
The namespace ActualZeroFramingNextSpec and the entire original telescope and
conclusion are unchanged. It compiled before Core, then was frozen in
TARGET_FREEZE.json. The two originally documented unused-binder warnings at
lines56/64 are preserved because the source must remain byte-identical. Every
CURRENT CORE and GATE build has zero warnings. The raw proposition is a definition,
not a proof of the desired germ.

New proof namespace: `Poincare4D.ActualSmoothPrescribedBoundaryGerm`.
Every geometric theorem retains the SAME selected E/W/B/B'/G/theta and actual
source. Coefficient theorems retain SAME supplied D'.coordinates/diskCoordinates.
No Boundaryless on ambient X/W, smoothness of circleFrontier or e, favorable new
frame, integer-zero certificate or desired germ success is introduced.

## Actual proved core and exact consumers

1. ActualCornerSmooth proves firstCoordinateVelocity_smoothOn and
   secondCoordinateVelocity_smoothOn by differentiating the actual chart/curve
   maps on their genuine open curve-source intervals. coordinateNormalVector_smoothOn
   proves both quarter-turn columns smooth on the FULL ORIGINAL TWO-VARIABLE
   open square. cornerSection_smoothOn lifts them through the ACTUAL inverse-chart
   tangent map and proves the REAL base identification by chart.left_inv. It
   does not identify unrelated tangent fibers or merely declare an old homeomorphism
   smooth. cornerSection has a zero junk value off the square; only smoothness
   on its actual square is claimed.
2. OriginalCornerFields instantiates these results for BOTH actual selected old
   corners C0 and C1, including C1's reversed original curves. originalZeroField
   and originalOneField are each ONE smooth two-variable native field shared by
   BOTH incident edges. originalZeroField_axes/originalOneField_axes identify
   their restrictions with the literal zeroCornerNative/oneCornerNative. The
   edgeCurve_zero_corner/edgeCurve_one_corner theorems prove the old clamp is
   identically zero on the larger t<=rho/4 or t>=1-rho/4 segments. The retained
   rho/8 anchors lie inside these actual neighborhoods; no kink smoothness is
   asserted across the old clamp transitions.
3. ActualMiddleSmooth proves native_constant_smul_smooth using actual tangent
   trivializations and their real linearity. tubeCoordinateLift_smooth is proved
   through the true normal-ball inclusion derivative, product tangent bundle,
   and actual wholeTube tangent map. middleNative_smooth then proves BOTH actual
   selected middle curves are globally native smooth: canonicalNativeNormal_smooth
   for the lower curve, and the original smooth normal plus its quarter turn
   for the upper curve. This proves smoothness of the literal native curves;
   it does not yet produce their ambient-source scalar germs in D'.
4. AnchorSupportGerms derives the STRICT physical support interval from actual
   edgeMiddleOpen fitting. patchInterior_horizontal shows every changed relative
   interior point has physical x between width/2 and 1-width/2. From G.outside_germ
   it PRODUCES an actual OPEN complex-source equality room for old/new beta on
   BOTH corner anchor segments, BOTH physical branches, including vertices.
5. LiteralAnchorValues exports original-G consumers prescribed_zero_anchor,
   prescribed_one_anchor and prescribed_middle_anchor. They use G.literal_old,
   actualFrontierLift, both physical branch formulas and the exact old clamp/
   middle equations. The actual transported prescribed lift is identified with
   the genuine selected corner field or middleNative, retaining its real
   ambient base transport. e1 is not relabeled canonical and no arbitrary
   normal frame replaces these literal fields.
6. CornerPullbackGerms constructs zeroSourceField/oneSourceField using the
   ORIGINAL sourceCornerHomeoZero/One inverse and planeCoordinates. Actual
   inverse smoothness is used ONLY on the genuine corner image, where it is
   already proved. old_zero_source_germ/old_one_source_germ combine B.eq_open
   on its genuine interior K with W.zero/W.one. G.outside_germ then proves
   equality of B' to that old corner base on an ambient open germ. The actual
   native_cast_germ_smoothAt uses that BASE EQUALITY, so the pullback corner
   fields are truly smooth as sections over B'.beta. No tangent transport to
   a different ambient point is asserted smooth without the equality germ.
7. MovingCornerCoefficients consumes originalCoefficient_contMDiffAt for the
   SAME D'.coordinates, proving smooth actual moving-frame corner coefficient
   germs. originalCoefficient_disk_value proves their equality to the literal
   supplied D'.diskCoordinates through coordinate_restrict and the actual
   globalTrivialization, not a new favorable coordinate system.
8. CornerAnchorCoefficients supplies exact original-G/D' corner consumers
   zero_anchor_coefficient and one_anchor_coefficient. For EVERY side:Bool and
   EVERY t in the retained zero/one corner segments (including endpoints),
   the FIXED functions

       originalCoefficient D'.coordinates (zeroSourceField E B'.beta)
       originalCoefficient D'.coordinates (oneSourceField E B'.beta)

   are smooth at the actual complex source point and have value EXACTLY

       (D'.diskCoordinates <frontierBase(physicalEdge side t),
          mk(transportedPrescribedLift B B' theta (physicalEdge side t))>).2.

   The source-inverse and corner-patch membership are DERIVED internally.
   These are real smooth germs on all four original corner segments, not just
   matching values at the vertices or independently chosen edge fields.
9. ActualCoefficientMargin proves actual physical Frontier compactness, the
   original complete anchor predicate closed, and actual prescribedCoefficient
   continuous/nonzero using G.new_quotient_continuous/nonzero and D'.real-linear
   full coordinate map. prescribedCoefficient_uniform_margin PRODUCES delta>0
   with 2*delta<=norm(coefficient p) on EVERY Frontier point by compactness.
   No lower-bound success is input.
10. ActualContinuousExtension proves the original Frontier base is a CLOSED
    embedding into the real complex source. prescribedCoefficient_continuous_extension
    uses existing real Tietze extension for real/imaginary parts to PRODUCE
    f:C(complex,complex) equal to the literal prescribed coefficient on the
    ENTIRE physical Frontier. Off-frontier nonzero values are not claimed or
    needed. Neither an extension nor a successful homotopy is an input.

## Actual checkpoints, not a claim of full CP1/CP2

| Real compiled checkpoint | Gate receipt | All-owned declarations |
| --- | --- | ---: |
| CP1a: both native corner fields, both smooth middle curves, literal anchor values and actual base germs | build/AuditGermCP1a-001.json | 46 |
| CP1b: actual D' corner coefficient germs on ALL corner anchors, compactness and uniform margin | build/AuditGermCP1b-001.json | 63 |
| Partial final checkpoint: actual ambient continuous coefficient extension | build/AuditGermCP3-001.json | {f['all_owned_declarations']} |

The CP3 name is the verification stage name only; it does NOT assert the task's
mathematical CP2 complete. FINAL_VERIFICATION.json explicitly records
assigned_target_complete=false, full_CP1_complete=false, CP2_complete=false,
full_anchor_germ_gluing_produced=false and final_native_section_and_homotopy_produced=false.

All {f['owned_modules']} proof modules passed module-origin std3/safety on
{f['all_owned_declarations']} constants, including {f['private_declarations']}
private and {f['internal_declarations']} generated/internal declarations. This
includes generated equation/congruence declarations in supplier namespaces by
OWNED MODULE origin. All three gate modules introduce zero constants. The only
transitive axioms allowed are propext/Classical.choice/Quot.sound; sorryAx,
owned axioms, unsafe/partial/implementedBy are rejected. All current source files
and objects have exact successful source/receipt/object bindings.

Official Lean4.35.0, binary hash and environment are pinned in
 environment/ACTUAL_VERSION.json. Compiler watchdog is 240 seconds and 5 GiB,
monitored live every0.25s. {f['attempts']} actual attempts: {f['successes']} exit0,
{f['failures']} failures, {f['watchdog_failures']} watchdog failures. Peak RSS
was {f['peak_rss_bytes']} bytes. Every failed source, log, environment snapshot
and receipt is preserved. Earlier warning-bearing corner source was corrected
and superseded, with original history retained. Current Core/Gate warnings0;
unchanged SPEC warnings2, as explicitly documented by root.

Failures were actual namespace/notation and source-model elaboration, typed
composition/set membership, genuine tangent-map/product normalization, source
corner axis normalization, and compact/minimum/closed-anchor unfolding. No
failure was repaired with a desired-output assumption. Source/object/log hashes
bind the final mathematical leaves, not an architecture claim.

SUPPLIERS.json binds {f['supplier_source_object_receipt_bindings']} DIRECT named
source/object/selected successful receipt AND LOG triples, with exact copied
bytes. It marks the frozen target SPEC ONLY. RelativeSmoothApproximation is
recorded as AVAILABLE BUT NOT APPLIED: its actual anchor-germ input has NOT been
produced for all anchors. No dependency bank rebuild, broad object census or
full-library hash sweep occurred. All {f['previous_manifest_entries_preserved']}
manifest entries of the preceding sealed ratio packet remain unchanged. Its
human-supplied host prefix is39f3b87e0; no full host SHA is fabricated.

## Exact honest remaining DAG

The FIRST unclosed geometric producer is the SAME D' coefficient germ for BOTH
middle arcs, EXTENDED THROUGH ACTUAL AMBIENT SOURCE STRIPS. middleNative_smooth
and prescribed_middle_anchor are proved, but they do not themselves prove
smoothness of the coefficient reader along the moving B' quotient, nor its
scalar ambient extension. The correct next local function first reads the
native curve in D' at the ACTUAL edge source (t,0) or (t,t*(1-t)); only its scalar
coefficient is then extended by the actual physical time coordinate. Transporting
the native vector to a different ambient point off the edge is NOT a substitute.

After that local leaf, the still-UNPROVED finite gluing statement is precisely:

    exists U:Set complex, IsOpen U and
      (forall p:Frontier, prescribedAnchor E p -> frontierBase p in U) and
      exists g:complex->complex, ContMDiffOn IPlane IPlane infinity g U and
        forall p:Frontier, prescribedAnchor E p ->
          g(frontierBase p)=prescribedCoefficient G D' p.

The complete corner germs above are inputs now PRODUCED by this packet; the
middle strip germs and their finite smooth gluing remain to be proved. This
statement is NOT added as a premise to the frozen target or asserted as a theorem.

Then, still OPEN in this assigned scope:

* Use the PRODUCED anchor germ, actual continuous extension and uniform margin
  with the existing smooth_relative_approximation. It has not been applied yet.
* Reconstruct u in the SAME actual D' frame and prove native smoothness. Prove
  nonzero on Frontier by closeness, and produce an actual OPEN nonzero room Omega.
* Construct the explicit joint same-fiber interpolation H. Prove every stage
  nonzero by the margin, both endpoint equations, and stationarity on ALL middle
  and corner anchors. Unrelated nonzero vectors cannot simply be interpolated.
* Freeze/prove the full original-G/insertedSigma consumer and any circle/winding
  transport, using circleFrontier only as continuous. No such full consumer is
  exported in this partial packet.

C1 production of G/relative coordinates, C2 inserted WholeCollar, root Euler and
the other orientation task are separate. Full-disk smooth first column from zero
class, completion, prescribed thickening, fixed-radius physical tube matching,
Whitney moves, embeddedness, DET and the original Poincare theorem are not proved.
No integer-zero assumption was needed or introduced here.

HOST_COMMIT_FILES.txt is the exact source/evidence inventory; binary objects are
excluded and their true hashes are in OBJECT_BINDINGS.json. MANIFEST.json hashes
every host file except itself. Root host-seals after writer exit. No unrelated
successor, dispatch, model, or ordinary review wait is created.
''')
(r/'HANDOFF.md').write_text('''# Partial native prescribed-germ handoff

FULL RAW TARGET OPEN. Preserve SmoothPrescribedGermTarget.lean byte-for-byte.
Its recorded SHA is724aca207e3b9a9a13fd11ce40a0077358e2650b88b314b59c8270bf5aca39e2.
No full `_holds` proof or conditional full-target success wrapper is exported.

Actual proved APIs, namespace Poincare4D.ActualSmoothPrescribedBoundaryGerm:

* OriginalCornerFields: originalZeroField_smooth/originalOneField_smooth,
  originalZeroField_axes/originalOneField_axes, edgeCurve_zero_corner/one_corner.
* ActualMiddleSmooth: middleNative_smooth for BOTH literal native middle curves.
* AnchorSupportGerms: actual_corner_equality_room from actual fitting + G.outside_germ.
* LiteralAnchorValues: prescribed_zero_anchor/one_anchor/middle_anchor, SAME G/theta.
* CornerPullbackGerms: zeroSourceField_smoothAt/oneSourceField_smoothAt in ACTUAL B' fibers.
* MovingCornerCoefficients: actual D' smooth coefficient germs and literal disk-coordinate equation.
* CornerAnchorCoefficients: zero_anchor_coefficient/one_anchor_coefficient for ALL
  four corner segments, including vertices; exact original prescribed coefficient values.
* ActualCoefficientMargin: prescribedCoefficient_continuous/nonzero/uniform_margin.
* ActualContinuousExtension: prescribedCoefficient_continuous_extension on the WHOLE actual Frontier.

Next genuine missing leaf: smooth SAME D' coefficient along each actual middle
edge, extended as SCALAR coefficients into a real ambient source strip. Native
middle-curve smoothness and its literal theta value are proved; do not mistake
these for the missing strip coefficient germ. Then finite anchor-germ gluing,
existing relative approximation, new native section/open nonzero room, and explicit
joint relative nonzero homotopy remain. See REPORT.md for the precise missing
proposition and verified source geometry.

ALL46 -> ALL63 -> ALL65, standard3/safety. This is partial CP1 progress; full CP1
and task CP2 remain OPEN. All failed source/log/receipt history is retained.
No Git/models/foreign edits. Root commits after this writer exits.
''')
(r/'RECEIPT.json').write_text(json.dumps(dict(status='ACTUAL_PARTIAL_PROOF_PACKET_STD3_SAFETY_PASS',contract='47c07579a36c44dbd098db838c685fe10e93e4fe',scope=str(r),assigned_target_complete=False,full_CP1_complete=False,CP2_complete=False,proof_namespace='Poincare4D.ActualSmoothPrescribedBoundaryGerm',frozen_raw_target_sha256=sha(r/'source/SmoothPrescribedGermTarget.lean'),final_checkpoint='CP3_ALL65.json',final_gate_receipt='build/AuditGermCP3-001.json',final_gate_receipt_sha256=sha(r/'build/AuditGermCP3-001.json'),receipt_index_sha256=sha(r/'RECEIPTS.json'),object_bindings_sha256=sha(r/'OBJECT_BINDINGS.json'),original_theorem_complete=False),indent=2)+'\n')
files=sorted(p for p in r.rglob('*') if p.is_file() and 'objects' not in p.relative_to(r).parts and p.name not in ['HOST_COMMIT_FILES.txt','MANIFEST.json','SEAL_VERIFICATION.json'])
files += [r/'HOST_COMMIT_FILES.txt',r/'MANIFEST.json',r/'SEAL_VERIFICATION.json']
(r/'HOST_COMMIT_FILES.txt').write_text('\n'.join(str(p.relative_to(r.parents[2])) for p in sorted(files))+'\n')
(r/'SEAL_VERIFICATION.json').write_text(json.dumps(dict(status='PASS_EXACT_PARTIAL_INVENTORY',host_inventory_entries=len(files),manifest_entries=len(files)-1,binary_objects_in_host_inventory=False,hash_algorithm='SHA256',manifest_hash_excludes_manifest_itself=True,assigned_target_complete=False),indent=2)+'\n')
m={str(p.relative_to(r)):sha(p) for p in sorted(files) if p.name!='MANIFEST.json'}
(r/'MANIFEST.json').write_text(json.dumps(m,indent=2)+'\n');assert all(sha(r/p)==h for p,h in m.items())
print(json.dumps(dict(files=len(files),manifest_sha256=sha(r/'MANIFEST.json'),receipts_sha256=sha(r/'RECEIPTS.json'),elapsed_seconds=elapsed,assigned_target_complete=False),indent=2))
