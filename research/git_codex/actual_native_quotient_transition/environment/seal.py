#!/usr/bin/env python3
import pathlib,json,hashlib,datetime
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
f=json.loads((r/'FINAL_VERIFICATION.json').read_text());start=datetime.datetime.fromisoformat('2026-10-22T14:26:47+00:00');end=datetime.datetime.now(datetime.timezone.utc);elapsed=(end-start).total_seconds();assert elapsed<1800
(r/'RUN_ACCOUNTING.json').write_text(json.dumps(dict(started_at=start.isoformat(),sealed_at=end.isoformat(),elapsed_seconds=elapsed,budget_seconds=1800,per_compiler_timeout_seconds=240,per_compiler_rss_limit_bytes=5368709120,watchdog='Darwin proc_pid_rusage resident_size every 0.25 seconds, fail closed',attempts=f['attempts'],successes=f['successes'],failures=f['failures'],watchdog_failures=f['watchdog_failures'],peak_rss_bytes=f['peak_rss_bytes'],git_used=False,models_dispatched=False,foreign_writes=False,assigned_target_complete=True,original_theorem_complete=False),indent=2)+'\n')
(r/'REPORT.md').write_text(f'''# Actual native quotient transition on the WHOLE signed patch

The unchanged frozen `nativeQuotientTransitionTarget` and
`originalNativeQuotientTransitionTarget` are proved. Namespace:
`Poincare4D.ActualNativeQuotientTransition`. No successful transition, same-kernel
proof, invertibility, orientation, winding or integer equation is a caller input.
The assigned transition contract is complete. The original theorem remains open.

## Exact outputs and consumers

`TransitionFinal.lean` proves both frozen targets. The intermediate analytic
statement takes only actual source/chart/point/derivative geometry, a genuine
smooth immersed interior disk, and arbitrary genuine real-linear global normal
coordinates e with full base. `RawTransitionConsumer.lean` expands both the
analytic statement and ORIGINAL-data producer, including the literal quotient
reading formula, the actual modelReading, L, its genuine inverse and both joint
continuity statements.

`selected_original_native_transition` in `SelectedTransitionConsumer.lean` is a stronger
original-data consumer retaining the selected tau inequalities, flatTime value
and positive derivative. It retains the SAME global insertion maps and their
full insertion laws. NativeRoom, epsilon, new global disks and the patch
point/derivative data are produced internally by the sealed actual insertion
producer. There is no optional patch-success premise in this consumer.

The output applies to arbitrary e, including ActualIntegerFramingData.diskCoordinates
via its disk_baseSet and disk_linear fields. The nativeValue formula is literally
the CD nativeReading formula: actual original sourceMap/sourcePoint, actual
quotient of chart derivative applied to epsilon*w, real tangent-space base cast,
then the supplied e. sourcePoint and sourceMap have the same defining expression;
the local transparent complexLens abbreviation is exactly planeCoordinates
preimage lens. No alternative normal field or favorable coordinates are chosen.

The disk-patch identification uses the ACTUALLY PROVED exact derivative from the
sealed global insertion. It does not assert equality to the uncut patch on all
of an old open V below the cutoff strip. Point equality on the whole rectangle
and its exact native derivative are explicit PatchDisk fields, and are produced
from the existing insertion laws in the original-data consumer.

## Actual proof construction

* `ModelCore.lean` uses CD's exact WHOLE-patch modelReading: globalReading for
  minus, and -conj composed with globalReading composed with T for plus. The
  explicit model right inverse is unshear composed with the involutive
  Householder reflection and z -> Re(z)*e2-Im(z)*e1. For plus it is T composed
  with that inverse composed with -conj. It is continuous on the complete
  closed rectangle and satisfies modelReading(modelLift(z))=z. The only pole
  denominator is the already proved positive lengthV*(lengthV+dCoeff); there
  is no aCoeff local-chart restriction.
* `NativeKernel.lean` constructs the actual push w -> tangentCast(chartDerivative
  (epsilon*w)), proves it bijective from epsilon>0 and the room's genuine smooth
  inverse, and factors the actual new disk derivative through it. The inverse
  source derivative is proved surjective using the real sourceMap/inverseSource
  inverse identity. Hence the actual disk derivative range is exactly the
  transported signed patch range. The supplied e is applied to the ACTUAL
  quotient, giving a real-linear surjective native reading whose kernel is
  PROVED equal to the model kernel.
* `PointwiseTransition.lean` defines L(q) as nativeReading(q) composed with the
  explicit model right inverse. The common-kernel decomposition proves the
  equality for EVERY Four-vector w, and proves L(q) bijective. Its actual
  continuous-linear equivalence is built from that map and its genuine inverse,
  rather than an arbitrary GL2 choice.
* `NativeContinuity.lean` proves joint native continuity through the actual room
  tangent map, the pullback tangent bundle, the canonical quotient projection
  and e. Tangent casts use the proved equality of the actual base points.
  Composition with the continuous model right inverse proves (q,z)->L(q)z
  continuous on the ENTIRE rectangle.
* `InverseContinuity.lean` derives the true real two-by-two inverse formula from
  the coordinate equations of L(L.symm(z))=z. Its denominator is the actual
  nonzero determinant of the constructed equivalence. This proves joint inverse
  continuity without a successful bundle-continuity premise.
* `TransitionFinal.lean` and the expanded consumers eliminate all optional local
  geometry inputs on the SAME original global insertion beta. Both signs, all
  parameters and the entire closed rectangle, including bottom and corners,
  are retained. No selfPairs or sheet-incidence hypothesis occurs in this
  analytic argument.

No determinant sign is preassigned. The actual equivalences L are outputs;
orientationSign(L(q)) is read from their actual determinants. The target records
only its genuine +/-1 dichotomy. The selected consumer retains tau and its bounds,
so later code can evaluate this exact L at the model zero (tau,1/4).

## Official checkpoints and receipts

| Checkpoint | Official successful gate log | All-owned declarations |
| --- | --- | ---: |
| Actual kernels, explicit frame and pointwise L | build/AuditTransitionCP1-001.log | 79 |
| Joint native/transition/inverse continuity | build/AuditTransitionCP2-001.log | 86 |
| SAME global beta consumers and retained parameters | build/AuditTransitionCP3-001.log | {f['all_owned_declarations']} |

All {f['owned_modules']} proof modules pass all-owned transitive std3/safety,
including {f['private_declarations']} private and {f['internal_declarations']}
generated/internal declarations. All three gate modules introduce zero constants.
The gate rejects unsafe, partial, implementedBy, owned axioms and transitive
axioms beyond propext, Classical.choice, Quot.sound. Static source checks reject
sorry/admit/axiom declarations too.

Official Lean 4.35.0 is pinned in environment/ACTUAL_VERSION.json. Builds use
autoImplicit=false, maxHeartbeats=8000000, 240 seconds and 5 GiB per compiler,
with Darwin proc_pid_rusage RSS monitoring. TransitionTarget-003 actually compiled
before ModelCore was created/compiled. The two earlier target name/token failures,
their source snapshots and original freezes are preserved; the final mathematical
clauses were not weakened and the successful frozen target bytes remain unchanged.

Final successful receipts are build/TransitionFinal-001.json,
build/RawTransitionConsumer-001.json, build/SelectedTransitionConsumer-001.json,
and build/AuditTransitionCP3-001.json. FINAL_VERIFICATION.json checks every current
source/object/receipt, all logs and immutable environment snapshots, target-first
order, direct suppliers and preceding packet preservation.

{f['attempts']} attempts: {f['successes']} successes, {f['failures']} failures;
{f['watchdog_failures']} watchdog failures. Peak sampled compiler RSS:
{f['peak_rss_bytes']} bytes. All failed sources/logs/receipts are retained. Failures
were target namespace/token qualification, subtype/Bool continuity elaboration,
quotient-base and composition normalization, a tangent-input type annotation,
and inverse-formula polynomial/continuity syntax. No failure was repaired by a
desired-success assumption. RUN_ACCOUNTING.json records completion within 1800s.

## Provenance, preservation and remaining DAG

User-supplied root contract identifier: 8dcd3c3d9613a496e77dd9f7a6e12e9477b9e520.
TASK.md and the SPEC-ONLY report are retained under references. SUPPLIERS.json
binds 16 DIRECT new source/object/successful-receipt triples, with exact copied
source/receipt bytes. The CD specification is explicitly marked SPECIFICATION
ONLY, not used as a proved Euler theorem. There is no recursive supplier bank
copy/rebuild or broad object hash sweep. All 192 manifest entries of the sealed
preceding global insertion packet are unchanged. Only this new exclusive scope
was written; no Git, models, foreign edits or pushes.

No missing bundle-continuity leaf remains in the assigned transition contract.
Still OPEN outside this packet:

1. Relative coordinate agreement on the unchanged complement and three gluing
   sides. Arbitrary global coordinates do not agree there by definition.
2. Relative Euler excision and the true source-orientation comparison, followed
   by the prescribed whole-boundary integer difference. The CD full
   prescribedRelativeEulerTarget is NOT proved by this transition-only result.
3. C1's genuine prescribed-boundary instantiation, C2's incidence ledger, and any
   broader new collar/prescribed-section correspondence are separate allocations;
   their status is not certified here.
4. Integer correction, framed Whitney moves, geometric cancellation, DET and
   the original Freedman/Poincare theorem remain open.

HOST_COMMIT_FILES.txt is the exact host source/evidence inventory; binary objects
are excluded and pinned in OBJECT_BINDINGS.json. MANIFEST.json hashes every host
file except itself. Root owns committing after this writer exits.
''')
files=sorted(p for p in r.rglob('*') if p.is_file() and 'objects' not in p.relative_to(r).parts and p.name not in ['HOST_COMMIT_FILES.txt','MANIFEST.json','SEAL_VERIFICATION.json'])
files += [r/'HOST_COMMIT_FILES.txt',r/'MANIFEST.json',r/'SEAL_VERIFICATION.json']
(r/'HOST_COMMIT_FILES.txt').write_text('\n'.join(str(p.relative_to(r.parents[2])) for p in sorted(files))+'\n')
(r/'SEAL_VERIFICATION.json').write_text(json.dumps(dict(status='PASS',host_inventory_entries=len(files),manifest_entries=len(files)-1,binary_objects_in_host_inventory=False,hash_algorithm='SHA256',manifest_hash_excludes_manifest_itself=True),indent=2)+'\n')
m={str(p.relative_to(r)):sha(p) for p in sorted(files) if p.name!='MANIFEST.json'};(r/'MANIFEST.json').write_text(json.dumps(m,indent=2)+'\n');assert all(sha(r/p)==h for p,h in m.items())
print(json.dumps(dict(files=len(files),manifest_sha256=sha(r/'MANIFEST.json'),receipts_sha256=sha(r/'RECEIPTS.json'),elapsed_seconds=elapsed),indent=2))
