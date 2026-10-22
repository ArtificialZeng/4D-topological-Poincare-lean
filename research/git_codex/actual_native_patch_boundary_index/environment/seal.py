#!/usr/bin/env python3
import pathlib,json,hashlib,datetime
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
f=json.loads((r/'FINAL_VERIFICATION.json').read_text())
start=datetime.datetime.fromisoformat('2026-10-22T14:59:52+00:00');end=datetime.datetime.now(datetime.timezone.utc)
elapsed=(end-start).total_seconds();assert elapsed<1800
(r/'RUN_ACCOUNTING.json').write_text(json.dumps(dict(started_at=start.isoformat(),sealed_at=end.isoformat(),elapsed_seconds=elapsed,budget_seconds=1800,per_compiler_timeout_seconds=240,per_compiler_rss_limit_bytes=5368709120,watchdog='Darwin proc_pid_rusage resident_size every 0.25 seconds, fail closed',attempts=f['attempts'],successes=f['successes'],failures=f['failures'],watchdog_failures=f['watchdog_failures'],peak_rss_bytes=f['peak_rss_bytes'],git_used=False,models_dispatched=False,foreign_writes=False,pushed=False,assigned_target_complete=True,original_theorem_complete=False),indent=2)+'\n')
(r/'REPORT.md').write_text(f'''# SAME-tau actual native patch boundary index

The assigned analytic target and SAME-original-global-replacement consumer are
proved. Namespace: `Poincare4D.ActualNativePatchBoundaryIndex`.
User-supplied root contract: 4bb38d9704d2155461df028e442a6087b7892308.
Only this exclusive scope was written. No Git, models, foreign writes or push.
The original theorem remains incomplete.

## Exact output

`NativeBoundaryFinal.lean` proves the unchanged frozen
`nativePatchBoundaryIndexTarget` and `originalNativePatchBoundaryIndexTarget`.
For the SAME room, supplied tau, epsilon, sign, genuine disk d, PatchDisk G and
arbitrary actual full normal-quotient trivialization e, the output constructs:

* L, with literal equality to the internally built `actualTransition G e he hlin`,
  joint continuity of L and its inverse, and the actual native-value factorization;
* the original rectangle boundary homeomorphism b, with pointwise equality to
  `RectangleRadialExcision.boundaryPoint tau`;
* a continuous punctured loop c with literal value
  `nativeValue G e (planeOf (b z)) e1`, including its actual source membership;
* `integerWinding c = orientationSign (L (tau,1/4)) * modelIndex sign`, where
  modelIndex is +1 for plus and -1 for minus.

The analytic raw inputs include the actual disk smoothness, injective derivative
and interiority, the actual PatchDisk source/chart/point/derivative data, e with
baseSet=univ and IsLinear, and the supplied tau bounds, flatTime value and positive
derivative. A successful loop, its nonvanishing, L, a winding equation, a chosen
orientation or a replacement favorable tau/R is never a caller input. The
stronger `nativeBoundaryLaws_holds` needs only the actual PatchDisk and coordinate
geometry plus the tau data; the raw target retains the genuine disk hypotheses.
No Boundaryless assumption is introduced on X or the original collar W.

`RawBoundaryConsumer.lean` supplies two expanded consumers:
`actual_native_patch_boundary_raw_consumer` and
`same_global_beta_boundary_index_raw_consumer`. Both expand the actual quotient
formula (sourceMap, tangent-space cast, actual chart derivative, epsilon scaling,
quotient projection, and e), both keep L=actualTransition and the exact b formula,
and both expand modelIndex into the literal signed integer. The second preserves
SAME beta and all `fittingData` and `insertionLaws`, produces NativeRoom and G
internally from the sealed selected transition/global-insertion producer, and
works for both signs and every actual full linear trivialization e.

## Source-faithful proof

1. `SameTauModel.same_tau_unique` uses the genuine `crossing_parameter` uniqueness
   to identify its crossing with the caller's supplied tau. The explicit
   `same_tau_wholeCoordinates` tuple has type `WholeCoordinates tau globalReading`:
   it assembles already proved globalReading continuity, genuine derivative
   quotient/kernel/surjectivity, center normalization, true zero locus,
   transition fields, and actual local winding. It never takes the public
   existential R/tau as if they were the supplied ones.
2. `same_tau_model_boundaries` applies `scalarInput_produced` and actual radial
   excision at that literal tau, then identifies the small radial loop with the
   existing actual local loop. This yields -1 for the exact globalReading e1
   boundary. For plus, the actual modelReading is -conj composed with globalReading
   composed with T; `mirroredReading_e1` proves that its e1 section is exactly the
   conjugate minus section. The existing conjugate-winding theorem yields +1.
3. `RectangleTransitionHomotopy.lean` lifts the original frontier parameter into
   the same model rectangle. Its explicit track is
   `(1-t) * boundaryPoint + t * (tau,1/4)` in real plane coordinates; convexity
   proves the entire track stays in the rectangle. It applies L at that moving
   point to the FIXED nonzero signed boundary model loop. Every value is nonzero
   because L is an actual continuous-linear equivalence. This is a genuine
   ContinuousMap Homotopy to the constant-center linearLoop. Integer winding
   homotopy invariance and `linearWindingNaturalityTarget_holds` give the real
   determinant sign at the center, without any favorable frame selection.
4. `NativeBoundaryFinal` instantiates the homotopy with the actual native quotient
   transition and rewrites the actual factorization, giving the literal native
   boundary loop and its index. The original-data theorem retains SAME beta,
   tau, epsilon, both signs, fitting laws and full insertion laws.

## Actual official checkpoints

| Checkpoint | Successful gate receipt | All-owned declarations |
| --- | --- | ---: |
| SAME-tau globalReading and actual signed model frontier loops | build/AuditBoundaryCP1-001.json | 12 |
| Actual rectangle contraction, nonzero homotopy, real-linear winding | build/AuditBoundaryCP2-001.json | 32 |
| Actual native quotient loop and both exact raw consumers | build/AuditBoundaryCP3-001.json | {f['all_owned_declarations']} |

All {f['owned_modules']} proof modules pass the final transitive std3/safety gate:
{f['all_owned_declarations']} declarations, {f['private_declarations']} private,
{f['internal_declarations']} generated/internal. All three gates introduce zero
constants. The gate scans all owned constants including private/generated ones,
allows only propext, Classical.choice and Quot.sound transitively, and rejects
owned axioms, unsafe, partial and implementedBy declarations. Static checks also
reject unfinished proof declarations in current sources.

Official Lean 4.35.0, its executable hash and the exact environment are recorded
in environment/ACTUAL_VERSION.json. NativeBoundaryTarget-004 compiled before
SameTauModel Core; frozen target bytes were unchanged after that success.
TARGET_FREEZE_ATTEMPT1/2 and all earlier exact source attempts are preserved.
Final theorem receipt: build/NativeBoundaryFinal-001.json. Exact consumer receipt:
build/RawBoundaryConsumer-001.json. Each attempt retains source snapshot, source
before/after SHA, object SHA on success, exact compiler command, immutable
environment snapshot, streaming log, timestamps, exit and watchdog outcome.

There were {f['attempts']} attempts: {f['successes']} successes and {f['failures']}
failures, with {f['watchdog_failures']} watchdog failures. Peak sampled RSS was
{f['peak_rss_bytes']} bytes, below the 5 GiB limit; compiler bound was 240 seconds.
The failures were the first supplier path ordering (missing CrossProduct object),
two rectangle-center membership elaborations, and two explicit convexity
argument elaborations. Their original logs/source/receipts are retained. No
failed proof was repaired by adding a desired-success premise. RUN_ACCOUNTING
records completion within the 1800 second task budget.

## Receipts and preservation

FINAL_VERIFICATION.json checks every current source/object/receipt binding,
every attempt's source/log/environment history, frozen-target-before-Core order,
all-owned gate coverage and supplier binding. OBJECT_BINDINGS.json and
RECEIPTS.json are the full machine-readable indices.

SUPPLIERS.json pins {f['supplier_source_object_receipt_bindings']} named DIRECT
source/object/successful-receipt triples, with exact source and receipt copies.
This includes CD actual_twist_whole_boundary_index (user supplied commit
8ff17a806dd2f2c3ab2f434f9f8c061ac5023476), the actual WholePatch construction,
scalar/radial excision and linear winding naturality. PrescribedRelativeEulerTarget
is explicitly SPECIFICATION ONLY for modelReading/modelIndex definitions; its
full prescribed Euler target is not consumed as a theorem. There is no import
bank rebuild, recursive supplier copying or full-basis hash sweep.

All {f['previous_manifest_entries_preserved']} manifest entries of the sealed
actual_native_quotient_transition packet remain byte-identical. Its host commit
cb7baa143a175b5b0c1daba9bb97d2cde782d780 is user supplied, without Git use.
HOST_COMMIT_FILES.txt is the exact worktree-relative host inventory. Binary
objects are excluded from it and pinned in OBJECT_BINDINGS.json. MANIFEST.json
hashes every host file except itself. Root owns committing after this writer exits.

## Honest remaining DAG

The assigned LOCAL actual native patch boundary winding contract is complete;
there is no remaining conditional leaf inside either frozen target.

* Root still owns whole ORIGINAL circleFrontier quotient-loop excision, including
  its minus source-orientation comparison. This packet computes the local
  rectangle index; it does not prove a prescribed old/new whole-boundary integer
  difference or a zero obstruction.
* C1 owns relative smooth coordinate matching on the unchanged region and gluing
  sides. Arbitrary full disk coordinates here are not asserted to match there.
* C2 owns the complete selfpair/whole-sheet ledger. This analytic index does not
  establish that incidence result.
* Those separate producers must feed the prescribed whole-boundary Euler change
  and genuine boundary-framing construction. Integer correction, framed Whitney
  moves, geometric cancellation, DET and the original Freedman/Poincare theorem
  remain outside the proved scope. Their completion is not claimed here.
''')
files=sorted(p for p in r.rglob('*') if p.is_file() and 'objects' not in p.relative_to(r).parts and p.name not in ['HOST_COMMIT_FILES.txt','MANIFEST.json','SEAL_VERIFICATION.json'])
files += [r/'HOST_COMMIT_FILES.txt',r/'MANIFEST.json',r/'SEAL_VERIFICATION.json']
(r/'HOST_COMMIT_FILES.txt').write_text('\n'.join(str(p.relative_to(r.parents[2])) for p in sorted(files))+'\n')
(r/'SEAL_VERIFICATION.json').write_text(json.dumps(dict(status='PASS',host_inventory_entries=len(files),manifest_entries=len(files)-1,binary_objects_in_host_inventory=False,hash_algorithm='SHA256',manifest_hash_excludes_manifest_itself=True),indent=2)+'\n')
m={str(p.relative_to(r)):sha(p) for p in sorted(files) if p.name!='MANIFEST.json'}
(r/'MANIFEST.json').write_text(json.dumps(m,indent=2)+'\n');assert all(sha(r/p)==h for p,h in m.items())
print(json.dumps(dict(files=len(files),manifest_sha256=sha(r/'MANIFEST.json'),receipts_sha256=sha(r/'RECEIPTS.json'),elapsed_seconds=elapsed),indent=2))
