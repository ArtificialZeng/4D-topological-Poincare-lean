#!/usr/bin/env python3
import datetime,json,re
from pathlib import Path
r=Path(__file__).resolve().parent.parent
receipt=json.loads((r/'build/AuditNativeSigned-001.json').read_text());assert receipt['exit_code']==0
log=(r/'build/AuditNativeSigned-001.log').read_text();rows=re.findall(r'^AUDIT\t[^\n]+$',log,re.M)
count=int(re.search(r'^COUNT\t(\d+)$',log,re.M)[1]);private=sum(x.split('\t')[2]=='true' for x in rows);generated=sum(x.split('\t')[3]=='true' for x in rows)
js=[json.loads(p.read_text()) for p in (r/'build').glob('*.json')];success=sum(x['exit_code']==0 for x in js);failed=len(js)-success;peak=max(x['peak_rss_bytes'] for x in js)
text='''# Actual native signed integer crossings

Both unchanged frozen native targets are PROVED. Both complete raw consumers
and an additional consumer spelling out the literal original source/sphere
parameters are PROVED. Official Lean 4.35.0: ALL{count} std3/safety PASS across
nine current modules, zero warnings in every current successful build.
There is no remaining mathematical leaf in the assigned contracts.

Human contract: `fb2aac53dfc26bc2e7a70f3e059af7e5ed42b41f`.
Exclusive scope: `research/git_codex/actual_integer_native_signed_crossings/`.
The accepted specification is `e3f45a1aee91545ce906b6b57186a2310af17dc8`;
the reused C2 unoriented predecessor is `75828bf146e30335cbc7e2ab1e931bf0b96ba00a`.
These identifiers come from the task/user, not a Git invocation. No Git, model
or subagent, foreign writes, predecessor rewrites, UI, push, account/API/billing
changes or dependency-bank rebuild occurred. The coordinator owns host commit.
No new author commit SHA or unassigned successor is claimed.

## Exact frozen target and actual native proof

`source/IntegerSignedCrossingTarget.lean` is byte-identical to the accepted spec,
SHA256 `79fb5fb306278fb1ffe1ce7979eee4b1d9abd2e3a786fabc5988f1d2296a27c1`.
Target-001 passed with zero warnings before `TARGET_FREEZE.json` and before ANY
new proof attempt. The raw Target was never edited.

All new theorem constants are in `Poincare4D.ActualIntegerSignedCrossing`.

1. `NativeNormalJet.lean`: `room_normal_value` reads the ORIGINAL T normal
   coordinate using `NativeRoom.formula` and the genuine
   `ambientNormal_wholeTube`. The equality holds on the actual OPEN chart source.
   `room_normal_jet` differentiates this actual equality at x with x₂=x₃=0.
   Smoothness of the existing normal field and its quarter turn is proved/used;
   terms differentiating the field vanish because both normal coordinates vanish.
   The derivative is literally v₂*n(x₀)+v₃*J(n(x₀)). Ambient normal smoothness
   comes from actual chart target membership in O. No global ambient orientation
   or successful sign is assumed.
2. `NativeAddedFirstJet.lean`: `native_added_coordinates` proves the original
   inserted value is the SAME native chart point [time τ ε q, ε/2,0,0] at every
   added source q. `native_added_first_jet` consumes the actual multi-plateau
   derivative, actual source/inverse-source derivatives, the preceding native
   projection derivative and the existing integer patch derivative. The full
   original source derivative is retained, not replaced by its range. For every
   w, it proves the EXACT frozen normal-jet formula, including both epsilon
   factors and the clock derivative, on the actual multiReplacement map.
3. `SignedDeterminantAlgebra.lean`: `source_derivative_coordinates` ACTUALLY calls
   DS-212's `actualSourceOrientationTarget_holds` for the ORIGINAL oldSource.
   Composition with the true planeCoordinates/sourceMap identity expresses it in
   the original complex source. `source_normal_det` proves that applying any
   real-linear normal reading to both source-derivative columns multiplies its
   (1,I) determinant by ε²*edgeScale(time τ ε q). The proof does not discard the
   source orientation, choose a favorable new coordinate system, or assume an
   orientation-change sign. It is the literal derivative in DS-212, not a renamed
   derivative of a copied map.
4. `NativeSignedCrossingCore.lean`: `native_added_det` combines the actual normal
   jet and the actual source determinant, cancelling the genuine positive
   epsilon square. The resulting native determinant is exactly

       (-π*m*h'(q.1)/(2*edgeScale(time τ ε q))) * normalDet n (J n).

   `native_added_sign` derives positivity of h' from actual added-source
   membership, positivity of edgeScale from the original ribbon source, and
   positivity of normalDet n (J n) from the original field's nonvanishing.
   Integer sign cases then give EXACTLY `-sign(m)`. The raw
   `nativeSignedIntegerSheetCrossingTarget_holds` also reuses the real original
   unoriented crossing producer, proves injectivity of the actual source/sphere
   pair using sourceHomeomorph, and proves actual tube membership, original
   meeting, and ambientNormal=a. SAME room, Ui, τ, ε, η, m, V, D, Vg and β are
   retained. The target adds no sign, orientability, successful transversality,
   coordinate-compatibility or cancellation premise.
5. `NativeSignedLedgerFinal.lean`: `nativeSignedIntegerLedgerTarget_holds` proves
   the actual finite sum is `-card(addedSource m)*sign(m)` and proves any two NEW
   crossings at this fixed m have coefficients that are NOT opposite. The
   additional `zero_frequency_added_ledger_empty` genuinely applies the existing
   `added_source_zero` and proves the actual zero-frequency finset is empty.
   The zero branch is not replaced by an artificial nonzero-m hypothesis.
6. `NativeSignedConsumers.lean` repeats BOTH COMPLETE frozen raw telescopes and
   conclusions, checked byte-for-byte by the handoff verifier. A third theorem,
   `literal_original_native_signed_crossing_consumer`, expands actualAddedPair
   into `(sourceMap τ ε q, room.sphere.chart(time τ ε q, ε/2))` and spells out the
   literal original normalSlice meeting and original β(sourceMap) tube membership.
   These consumers use actual proved producers, not assumed success outputs.

## Actual checkpoints and kernel/safety receipts

`CHECKPOINT1.json`: actual native normal jet plus DS-212 source-orientation
transport, `build/AuditNativeSignedCP1-001.json`, ALL16. All five successful
checkpoint objects are copied and hash-bound in `checkpoint1_objects/`.
The signed Core was started only AFTER this gate passed, without a review wait.

`CHECKPOINT2.json`: both native signed raw targets and all original consumers,
`build/AuditNativeSigned-001.json`, ALL{count}. The audit includes all declarations
by MODULE ORIGIN with export filtering disabled, in every owned module and
namespace; {private} private and {generated} generated/internal declarations occur.
Both gate modules add zero constants. Recursive axiom collection permits ONLY
propext, Classical.choice and Quot.sound. It rejects sorryAx, owned axioms,
unsafe, partial and implementedBy. The gate also verifies real proof-body edges
to DS-212, the actual native plateau/model derivatives and unoriented crossing
supplier, plus module origins and the exact consumer edges.

{attempts} actual builds: {success} successful and {failed} failed, no watchdog kills.
Peak live RSS: {peak:,} bytes. All current source/object/log/receipt bindings are
in the final receipt; every failed source snapshot and log remains in build/.
The failures concern the actual derivative/instance elaboration, obsolete
simp lemma names, a premature dependent compile before its parent object,
complex extensionality, a hidden native determinant definition, sign-lemma
namespace qualification, and redundant tactics after solved goals. None was
repaired by weakening the Target or introducing a desired sign premise.
The archived early source-generation scripts are under
`provenance/attempt_generators/`; current source/*.lean and the bounded build
wrapper are the authoritative reproduction inputs.

Every attempt used the official Release Lean 4.35.0 compiler, 8,000,000
heartbeats, a 240-second watchdog, and live RSS cap of 5 GiB, with immutable
source/environment snapshots and raw streaming logs. `BUILD_ACCOUNTING.json`
records every attempt. `provenance/DIRECT_SUPPLIERS.json` pins twelve necessary
true APIs to actual source/object/successful receipt/log bytes and LEAN_PATH
resolution. One legacy upstream receipt (ActualPairedNormalProjection) records
its successful source hash but lacks a historical object hash; its currently
resolved actual object is pinned explicitly here, and this limitation is marked
in the receipt rather than inventing historical evidence. The owned official
kernel builds and recursive standard-axiom audit use that exact current object.
Existing upstream warnings (SourceCore, ActualPairedNormalProjection and
RibbonSourceCoordinates) are preserved and distinguished from the ZERO warnings
in all current OWNED successful builds. No upstream source was edited/rebuilt.

`environment/verify_delivery.py` verifies the exact frozen Target, full raw and
literal consumers, chronological Target/CP1/dependency ordering, every attempt,
current objects and compiler identity, CP1 snapshots, named supplier resolution,
all-owned gate coverage, and the exact scoped host file list. Immutable seals
refuse changed handoffs. `RECEIPT.json`, `MANIFEST.json`, and
`HOST_COMMIT_FILES.json` are the final source-bound coordinator handoff; local
object binaries are excluded from host files and hash-bound separately.

## Honest remaining DAG

Both local frozen contracts are complete. The result is the original disk
versus original sphere coefficient in the GIVEN ordered tube coorientation and
original complex source orientation. It is not merely a model Jacobian theorem.
It does not identify this coefficient with an independently chosen global
ambient/sphere orientation convention. Such an identification needs the actual
orientation comparison, not a new sign premise or a quotient-frame Euler sign.

No cardinality `|m|` theorem or sum `-m` is claimed. The finite added family is
same-sign at fixed nonzero m; it does NOT supply an opposite-sign cancellation
involution or algebraic DET hypotheses. Mixed old/new algebra, π₁/group-ring
labels, algebraic dual-sphere/tower operations, new Whitney disks, embedded
framed Whitney disks, DET, 2–3 cancellation/product/Casson consequences and the
original four-dimensional topological Poincare theorem remain separate
unproved downstream obligations here. No smoothing work was duplicated.
'''.format(count=count,private=private,generated=generated,attempts=len(js),success=success,failed=failed,peak=peak)
(r/'REPORT.md').write_text(text)
remaining=dict(local_contract='COMPLETE',both_frozen_targets_proved=True,missing_local_inputs=[],coefficient='-sign(m) at every actual added original source/sphere pair',finite_sum='-card(addedSource m) * sign(m)',cancellation_pair_claim=False,downstream=['cardinality |m| and resulting sum -m (outside task)','comparison with independently selected ambient/sphere orientation convention','pi1/group-ring labelled ledger and mixed old/new algebra','algebraic dual-sphere/tower operations and new Whitney disks','embedded framed Whitney disks, DET, 2-3 cancellation/product/Casson and original Poincare theorem'],full_theorem_claim=False)
(r/'REMAINING_DAG.json').write_text(json.dumps(remaining,indent=2)+'\n')
(r/'provenance/DELIVERY_TIME.json').write_text(json.dumps(dict(prepared_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),all_real_builds_finished=True,checkpoint1_passed_before_signed_core=True),indent=2)+'\n')
print('Report prepared from actual ALL'+str(count)+' log and '+str(len(js))+' preserved attempts')
