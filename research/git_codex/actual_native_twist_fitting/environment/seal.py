#!/usr/bin/env python3
import pathlib,json,hashlib,datetime
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
f=json.loads((r/'FINAL_VERIFICATION.json').read_text())
start=datetime.datetime.fromisoformat('2026-10-22T13:22:38+00:00');end=datetime.datetime.now(datetime.timezone.utc);elapsed=(end-start).total_seconds();assert elapsed<1800
(r/'RUN_ACCOUNTING.json').write_text(json.dumps(dict(started_at=start.isoformat(),sealed_at=end.isoformat(),elapsed_seconds=elapsed,budget_seconds=1800,bounded_timeout=False,per_compiler_timeout_seconds=240,per_compiler_rss_limit_bytes=5368709120,watchdog='Darwin proc_pid_rusage resident_size sampled every 0.25 seconds; fail closed',attempts=f['attempts'],successes=f['successes'],failures=f['failures'],watchdog_failures=f['watchdog_failures'],peak_rss_bytes=f['peak_rss_bytes'],git_used=False,models_dispatched=False,foreign_writes=False,source_scope='research/git_codex/actual_native_twist_fitting',NativeRoom_input_remains_explicit=True,original_theorem_complete=False),indent=2)+'\n')
(r/'REPORT.md').write_text('''# Actual native fitting of both boundary-twist signs

The assigned room-input contract is proved. The explicit intermediate
`room : NativeRoom A E W F N B` remains an input, as permitted by the root task.
For every genuine open U containing room.chart center, the theorem PRODUCES one
positive epsilon and one open V containing the complete closed rectangle. No
fitting scale, containment, successful patch, desired index, or replacement
collar is a caller input. The NativeRoom producer is not supplied by this packet.

## Exact outputs

`fullNativeTwistFittingTarget_holds` and the literal expanded
`actual_native_twist_fitting_raw_consumer` return at the SAME tau selected
internally from the sealed positive target:

* Actual affine equivalence A(x) = [1/2+epsilon*(x0-tau), epsilon*x1,
  epsilon*x2, epsilon*x3], with a constructed inverse. Coordinate-sheet
  preservation is proved from epsilon>0.
* Both actual maps room.chart ∘ A ∘ completePatch and
  room.chart ∘ A ∘ (T ∘ completePatch), and the actual scaled straight baseline.
  All three scaled maps send V into room.chart.source; all rectangle images lie
  in U. Both native patches are smooth on V and injective on the complete
  rectangle [0,1] × [0,2].
* The baseline equals ORIGINAL B.beta(planeCoordinates.symm(lowerRibbonSource
  (epsilon*v,1/2+epsilon*(u-tau)))) throughout V. Thus the vertical-side/top germ
  equalities on V are explicitly to the original beta, not a replacement collar.
  Bottom points use exactly the same time formula.
* Every old rectangle baseline parameter lies in the strict original room box,
  interior B.K, actual lower-middle ribbon image, and actual lens; v>0 gives
  interior lens. Full original normal parameters z in NormalBall r and their
  sigma/quarter-turn-normal formulas are retained for both signs on all V.
* Exactly v=0 or (u=tau,v=1/2) meets the SAME original normalSlice sheet.
  The extra images are literally normalSlice O T a
  (room.sphere.chart(1/2,+epsilon/2)) for completePatch and the corresponding
  -epsilon/2 point for the positive mirror. They are off the original central
  curve restricted to the SAME sphere-room domain. The proof uses actual
  sphere-chart injectivity and epsilon/2 nonzero, not a global disk-disjointness
  assumption.

The old negative sheet laws use this same tau: the unique flatTime crossing
supplied by C2 is identified with the positive target's tau using its actual
flatTime value. A separate unrelated crossing parameter is not selected.
The retained positiveNormalAt/positiveCircleAt outputs concern the sealed SOURCE
patch; they do not assert an index change for the prescribed native sigma.

## Constructive proof route

`AffineCore.lean` bounds the compact union of the two actual patch images and
baseline image after subtracting [tau,0,0,0]. From a genuine open coordinate
neighborhood H of center it chooses epsilon=d/(2*(abs(M)+1))>0. It then defines V
as the intersection of the three actual affine preimages of H, so V is open and
contains the entire rectangle. `NativeFit.lean` takes H to be the intersection
of the chart source, chart preimage of U, and the room's actual strict box.
The room's baseline/source_side/source_interior fields then give actual source
facts, rather than a generic bound in isolation.

`NativeLaws.lean` consumes that fitting using the actual room chart, full patch
injectivity, coordinate sheet equivalence and actual crossing values.
`OriginalGermCore.lean` restricts V to the strict original baseline parameter box,
proves the original-beta formula throughout V, and supplies all outputs jointly.
Both the initial target and stronger original-germ target were frozen and
compiled before their respective Core proofs. The stronger target only adds
original-beta-on-V conclusions; the first frozen target is unchanged and also
proved as nativeTwistFittingTarget_holds.

## Actual official checkpoints and receipts

| Checkpoint | Gate log | All-owned declarations |
| --- | --- | ---: |
| CP1: actual affine/native compact fitting | build/AuditFittingCP1-001.log | 40 |
| CP2: actual original baseline, sheet, extra-point laws | build/AuditFittingCP2-001.log | 58 |
| CP3: produced full fitting plus expanded raw consumer | build/AuditFittingCP3-001.log | 63 |

All seven proof modules, including 0 private and 22 generated/internal
constants, pass transitive std3/safety. All three gate modules introduce zero
constants. The gate rejects unsafe/partial/implementedBy/owned axioms and any
transitive axiom beyond propext, Classical.choice, Quot.sound. Static source
checks also reject sorry/admit/axiom declarations.

Official Lean 4.35.0 is recorded in environment/ACTUAL_VERSION.json. Every
compile uses autoImplicit=false, maxHeartbeats=8000000, a 240-second watchdog,
and per-compiler 5-GiB RSS limit sampled with Darwin proc_pid_rusage. Final
successful receipts are OriginalGermCore-001.json,
RawNativeFittingConsumer-002.json, and AuditFittingCP3-001.json under build/.
FINAL_VERIFICATION.json binds all current proof sources/objects/receipts and
checks both freezes, supplier bytes, logs and immutable compiler environments.

15 attempts: 10 successes, 5 failures; zero watchdog failures. Peak compiler
RSS 4,432,347,136 bytes. All failed source snapshots, logs and receipts are
preserved. Failures were affine/vector elaboration and norm-bound syntax,
open-set elaboration (two attempts), crossing-value rewrite normalization, and
a copied documentation comment in raw consumer syntax. No failure was replaced
by a successful geometry or containment premise. RUN_ACCOUNTING.json records
the actual bounded run, completed within 1800 seconds.

## Provenance and preservation

Root task dispatch 9843d986debd690dd1cc8f60640d972b1b7cba8a is the user-supplied
contract identifier; its exact task bytes are retained in references/TASK.md.
SUPPLIERS.json pins 27 selected source/object/successful-receipt triples,
including the frozen NativeTwistRoomTarget type, source-side/baseline suppliers,
all six sealed positive modules and the C2/C1 negative/naturality inputs.
Exact source and receipt bytes are copied under references. The existing native
and positive official environments were reused; no dependency rebuild or broad
object-bank hash sweep. All 111 entries of the preceding positive packet's
manifest remain byte-for-byte unchanged, verified in PRESERVATION.json.
Only the new exclusive actual_native_twist_fitting scope was written. No Git,
new models, foreign edits, push or producer reimplementation occurred.

## Honest remaining DAG

No proof obligation remains in the assigned fitting theorem with its permitted
explicit NativeRoom input. These obligations remain outside this packet:

1. Remove NativeRoom from the final original-data consumer using C2's genuine
   original NativeRoom producer, when it is proved. This packet does not certify
   that producer as complete.
2. Prove compact separation from the rest of the original disk and other sheets;
   exclusion here is only from the original central curve on this sphere room.
3. Paste the local candidate into the original whole disk/collar with actual
   relative smoothness, immersion, embeddedness and protected-set preservation.
4. Transfer local source-patch indices to the prescribed native normal section,
   establish actual signed framing change/excision, and compose twists to correct
   an arbitrary prescribed integer. No prescribed-sigma index-change theorem is
   claimed here.
5. Whole original Whitney framing correction, geometric cancellation, DET and
   the original Freedman/Poincare theorem remain open.

HOST_COMMIT_FILES.txt is the exact source/evidence host inventory. It excludes
binary objects, whose hashes remain in OBJECT_BINDINGS.json. MANIFEST.json hashes
all host files except itself. The leader owns committing after this writer exits;
no ordinary review wait is requested.
''')
files=sorted(p for p in r.rglob('*') if p.is_file() and 'objects' not in p.relative_to(r).parts and p.name not in ['HOST_COMMIT_FILES.txt','MANIFEST.json','SEAL_VERIFICATION.json'])
files += [r/'HOST_COMMIT_FILES.txt',r/'MANIFEST.json',r/'SEAL_VERIFICATION.json']
(r/'HOST_COMMIT_FILES.txt').write_text('\n'.join(str(p.relative_to(r.parents[2])) for p in sorted(files))+'\n')
(r/'SEAL_VERIFICATION.json').write_text(json.dumps(dict(status='PASS',host_inventory_entries=len(files),manifest_entries=len(files)-1,binary_objects_in_host_inventory=False,hash_algorithm='SHA256',manifest_hash_excludes_manifest_itself=True),indent=2)+'\n')
m={str(p.relative_to(r)):sha(p) for p in sorted(files) if p.name!='MANIFEST.json'};(r/'MANIFEST.json').write_text(json.dumps(m,indent=2)+'\n');assert all(sha(r/p)==h for p,h in m.items())
print(json.dumps(dict(files=len(files),manifest_sha256=sha(r/'MANIFEST.json'),receipts_sha256=sha(r/'RECEIPTS.json'),report_sha256=sha(r/'REPORT.md'),elapsed_seconds=elapsed),indent=2))
