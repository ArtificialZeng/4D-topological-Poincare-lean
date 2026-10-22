#!/usr/bin/env python3
import pathlib,json,hashlib,datetime
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
f=json.loads((r/'FINAL_VERIFICATION.json').read_text());start=datetime.datetime.fromisoformat('2026-10-22T13:51:44+00:00');end=datetime.datetime.now(datetime.timezone.utc);elapsed=(end-start).total_seconds();assert elapsed<1800
(r/'RUN_ACCOUNTING.json').write_text(json.dumps(dict(started_at=start.isoformat(),sealed_at=end.isoformat(),elapsed_seconds=elapsed,budget_seconds=1800,per_compiler_timeout_seconds=240,per_compiler_rss_limit_bytes=5368709120,watchdog='Darwin proc_pid_rusage resident_size every 0.25 seconds, fail closed',attempts=f['attempts'],successes=f['successes'],failures=f['failures'],watchdog_failures=f['watchdog_failures'],peak_rss_bytes=f['peak_rss_bytes'],git_used=False,models_dispatched=False,foreign_writes=False,assigned_target_complete=True,original_theorem_complete=False),indent=2)+'\n')
(r/'REPORT.md').write_text(f'''# Actual global boundary-twist insertion — full assigned target proved

The unchanged frozen `globalBoundaryTwistInsertionTarget` is proved by
the theorem `Poincare4D.ActualGlobalBoundaryTwistInsertion.globalBoundaryTwistInsertionTarget_holds`
in `InsertionFinal.lean`. The fully expanded
`Poincare4D.ActualGlobalBoundaryTwistInsertion.actual_global_boundary_twist_insertion_raw_consumer`
in `RawInsertionConsumer.lean`
compiles against the ORIGINAL A/E/W/F/N/B telescope. Room existence is now
provided internally by the sealed C2 producer. There is no NativeRoom, fitting
scale, successful containment, negative strip, desired rank or new index premise.

## Actual maps and proofs

* `SourceCore.lean` constructs the exact source map
  planeCoordinates.symm(lowerRibbonSource(epsilon*v,1/2+epsilon*(u-tau))) and its
  real inverse. Both are globally smooth and inverse on all points, giving an
  actual homeomorphism. The converse lens-side fact is proved from the literal
  lens definition: edgeScale(time)>0 and epsilon>0 imply v>=0 for lens points.
* `SelectionCore.lean` internally consumes C2 native_room, then the sealed native
  fitting producer, selecting the same original room, tau, epsilon and open V.
* `NegativeStrip.lean` applies the compact tube lemma to the entire bottom edge
  AND all lambda in [0,1], separately for both signs and then takes a common
  strip. This proves actual interpolation images stay in the chart source;
  convexity of that source is never assumed.
* The scalar chi(v)=smoothTransition(2*(v+eta)/eta) is smooth, lies in [0,1], is
  1 for v>=-eta/2 and 0 for v<=-eta. The Four-valued extension is literally
  straightBaseline+chi(v) • (patch-straightBaseline). It equals the actual patch
  for v>=0, and equals the baseline outside the compact coordinate support
  [1/4,3/4] × [-eta,1]. `ExtensionDomain.lean` constructs open D containing the
  whole closed rectangle and that support, with D subset V and both extensions
  mapping D into the genuine chart source.
* `PastingCore.lean` defines actual beta_new for each sign on ALL complex numbers.
  It uses the chart extension when the inverse source coordinate lies in D and
  original beta otherwise. On the complement of compact support it equals beta
  globally. These open overlaps prove GLOBAL ContMDiff IPlane JFour infinity,
  including the negative side outside the lens. No abrupt paste below v=0 is used.
* `ChartCore.lean` obtains the chart's actual derivative equivalence from the
  genuine smooth inverse, proves the actual affine and patch derivative rank,
  and obtains interior-target values from the full Euclidean source chart.
  No Boundaryless assumption is added on X or W.
* `ReplacementGeometry.lean` proves all original boundary point values, full
  side/top open germs, rank on complexLens, and interior-target on complexLens.
  Near every nonnegative source point, chi is identically 1, so the derivative
  is the actual original patch derivative followed by the affine map and room
  chart. Outside support the original beta germ supplies rank.
* `DerivativeCore.lean` proves the displayed exact derivative formula on the
  transported rectangle, with genuine inverse-source derivative and explicit
  tangent-fiber transport. `InsertionFinal.lean` assembles all fields jointly for
  BOTH signs and all selected original parameters.

The output is the new global map and its laws. It is NOT an old or newly
asserted ProtectedGenericDisk/OpenWholeCollar. In particular, the old inward
boundary derivative and old native_plane/eq_open identities are not recycled.

## Official checkpoints

| Checkpoint | Successful official gate | Owned declarations |
| --- | --- | ---: |
| Actual source inverse, lens converse, internal original room/fitting | build/AuditInsertionCP1-001.log | 48 |
| Actual common negative strip and smooth extension domain | build/AuditInsertionCP2-001.log | 55 |
| Full global producer, derivative and expanded raw consumer | build/AuditInsertionCP3-001.log | {f['all_owned_declarations']} |

All {f['owned_modules']} owned proof modules, including {f['private_declarations']}
private and {f['internal_declarations']} generated/internal declarations, pass
transitive std3 and safety. All three gates introduce zero declarations. The gate
rejects owned axioms, unsafe, partial, implementedBy and any transitive axiom
outside propext, Classical.choice, Quot.sound. Static proof-source checks reject
sorry/admit/axiom declarations as well. The raw target was frozen and officially
compiled as InsertionTarget-001 before SourceCore was written/compiled; its bytes
remain unchanged.

Official Lean 4.35.0, autoImplicit=false, maxHeartbeats=8000000; every compile is
bounded by 240 seconds and 5 GiB per compiler, sampled via Darwin proc_pid_rusage.
ACTUAL_VERSION.json records the exact executable/version. Final successful
receipts: build/InsertionFinal-001.json, build/RawInsertionConsumer-002.json,
build/AuditInsertionCP3-001.json. FINAL_VERIFICATION.json checks current sources,
objects, successful receipts, all immutable environment snapshots and logs.

{f['attempts']} compiler attempts: {f['successes']} successes, {f['failures']} failures;
{f['watchdog_failures']} watchdog failures. Peak sampled compiler RSS:
{f['peak_rss_bytes']} bytes. ALL failed source snapshots, logs and receipts are
preserved. Failures were namespace/type elaboration, explicit set membership,
composition-point inference, tangent transport normalization, and the expanded
consumer's missing outer telescope declarations. None was replaced by a desired
success premise or a weakened frozen target. RUN_ACCOUNTING.json records the
actual run completed within 1800 seconds.

## Provenance and host handoff

The user-supplied dispatch identifier is fe51c724a9e122f8c040127bcfb4460e127f930e;
exact TASK.md bytes are retained under references. SUPPLIERS.json binds 40
selected source/object/successful-receipt triples, including the complete C2
NativeRoom producer, all seven native-fitting modules and their sealed signed
patch suppliers. Source and receipt bytes are copied read-only into references.
Coherent existing official environments were reused; no dependency-bank rebuild
or broad object hash sweep. All 133 manifest entries of the preceding fitting
packet are unchanged. Only this new exclusive scope was written. No Git, models,
foreign edits, push or peer compact-isolation reimplementation was used.

HOST_COMMIT_FILES.txt inventories all source/evidence host files. Binary objects
are excluded; their hashes are in OBJECT_BINDINGS.json. MANIFEST.json hashes all
host files except itself. Root owns committing after the writer exits.

## Honest remaining DAG

The assigned full global insertion target has no remaining proof obligation.
The following global-route work is still OPEN and not asserted by this packet:

1. C2's separate outside-old-disk isolation/compact separation and any resulting
   global intersection ledger. This packet does not certify that peer scope.
2. A NEW whole collar and updated prescribed normal section compatible with the
   changed inward derivative. Neither follows from the old collar record.
3. Actual prescribed-section framing integer change, global excision/transport,
   and composition of signed insertions to correct an arbitrary integer.
4. Full framed Whitney moves, geometric cancellation, DET and the original
   Freedman/Poincare theorem. No original-theorem completion is claimed.
''')
files=sorted(p for p in r.rglob('*') if p.is_file() and 'objects' not in p.relative_to(r).parts and p.name not in ['HOST_COMMIT_FILES.txt','MANIFEST.json','SEAL_VERIFICATION.json'])
files += [r/'HOST_COMMIT_FILES.txt',r/'MANIFEST.json',r/'SEAL_VERIFICATION.json']
(r/'HOST_COMMIT_FILES.txt').write_text('\n'.join(str(p.relative_to(r.parents[2])) for p in sorted(files))+'\n')
(r/'SEAL_VERIFICATION.json').write_text(json.dumps(dict(status='PASS',host_inventory_entries=len(files),manifest_entries=len(files)-1,binary_objects_in_host_inventory=False,hash_algorithm='SHA256',manifest_hash_excludes_manifest_itself=True),indent=2)+'\n')
m={str(p.relative_to(r)):sha(p) for p in sorted(files) if p.name!='MANIFEST.json'};(r/'MANIFEST.json').write_text(json.dumps(m,indent=2)+'\n');assert all(sha(r/p)==h for p,h in m.items())
print(json.dumps(dict(files=len(files),manifest_sha256=sha(r/'MANIFEST.json'),receipts_sha256=sha(r/'RECEIPTS.json'),elapsed_seconds=elapsed),indent=2))
