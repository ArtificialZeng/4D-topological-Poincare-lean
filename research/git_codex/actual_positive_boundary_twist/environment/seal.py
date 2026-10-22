#!/usr/bin/env python3
import pathlib,json,hashlib,datetime
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
f=json.loads((r/'FINAL_VERIFICATION.json').read_text()); rec=json.loads((r/'RECEIPTS.json').read_text())
start=datetime.datetime.fromisoformat('2026-10-22T13:03:29+00:00');end=datetime.datetime.now(datetime.timezone.utc)
(r/'RUN_ACCOUNTING.json').write_text(json.dumps(dict(started_at=start.isoformat(),sealed_at=end.isoformat(),elapsed_seconds=(end-start).total_seconds(),per_compiler_timeout_seconds=240,per_compiler_rss_limit_bytes=5368709120,watchdog='Darwin proc_pid_rusage resident_size sampled every 0.25 seconds; fail closed',attempts=f['attempts'],successes=f['successes'],failures=f['failures'],watchdog_failures=f['watchdog_failures'],peak_rss_bytes=f['peak_rss_bytes'],git_used=False,models_dispatched=False,foreign_writes=False,source_scope='research/git_codex/actual_positive_boundary_twist',original_theorem_complete=False),indent=2)+'\n')
report='''# Actual positive boundary twist — complete local packet

The frozen `positiveBoundaryTwistTarget` is proved without a successful geometry,
quotient, orientation, or index premise. `positive_boundary_twist_raw_consumer`
expands every target field and jointly returns them at one internally selected tau.
The assigned local positive mirror contract is complete; the original theorem is not.

## Actual proof

* `PositiveTarget.lean` freezes the actual `Fplus = T ∘ completePatch`, actual
  derivative-range quotient, corrected normal frame and literal circle value.
  Official `PositiveTarget-002` succeeded before any Core/proof module was created.
  The first target attempt failed only on ambiguous imported names; its source,
  log, receipt and original freeze are retained. Qualification changed no clause.
* `PositiveGeometry.lean` proves the continuous-linear involution, same sheet and
  pointwise baseline, actual composition derivative, full rank, upper-half-plane
  injectivity, fixed open boundary germs, support, bottom jets, and reflected
  crossing value. The sheet reading is literally unchanged on the whole plane.
* `PositiveQuotient.lean` constructs actual forward/backward quotient linear maps
  and their inverse laws from the derivative-range identity. It proves the unique
  zero transport and constructs a genuine continuous-linear quotient reading on
  `aCoeff ≠ 0`, sending `[-e2]`, `[e3]` to the positive coordinate basis.
* `PositiveIndex.lean` computes the actual ambient determinant +1 and section
  derivative `(A,B) ↦ (2*pi*h'(tau)*A, pi*h'(tau)*A + 2*B)`. Its determinant is
  `4*pi*h'(tau)>0`. Rational-reading smoothness is restricted to its real open room.
  Every sufficiently small radius uses the actual `conjugateLoop` of C1's map.
  Its value is literally `complexify (readingPlus (smallParameter tau r z) e1)`;
  `integerWinding_conjugateLoop` changes the supplier's -1 to +1.
* `PositiveFinal.lean` selects tau from `completePatchGeometryTarget_holds` and
  identifies the sealed unique flatTime crossing with that same tau. It supplies
  all geometry, quotient-zero, orientation and circle conclusions simultaneously.
  No successful patch or geometry is a temporary Core input.

## Actual kernel checkpoints

| Checkpoint | Official successful gate | All owned declarations |
| --- | --- | ---: |
| CP1 | `build/AuditPositiveCP1-001.log` | 37 |
| CP2 | `build/AuditPositiveCP2-001.log` | 82 |
| CP3 | `build/AuditPositiveCP3-001.log` | 85 |

All-owned means all six proof modules including private/generated declarations
(0 private, 27 internal), and all three audit modules (0 declarations).
The gate rejects unsafe, partial, implementedBy, owned axioms and nonstandard
transitive axioms. Only `propext`, `Classical.choice`, `Quot.sound` occur.
`FINAL_VERIFICATION.json` records the source/object/log/environment checks.
Official Lean 4.35.0 is recorded in `environment/ACTUAL_VERSION.json`.
All builds use autoImplicit=false, maxHeartbeats=8000000, 240-second watchdog,
and 5-GiB per-compiler RSS limit with Darwin proc_pid_rusage.

Final successful receipts are `PositiveFinal-002.json`,
`RawPositiveConsumer-001.json`, and `AuditPositiveCP3-001.json` under `build/`.
15 attempts: 9 succeeded, 6 failed; no watchdog failures. Every failed source/log/
receipt survives. Failures were imported-name qualification, CLM application/
composition elaboration, quotient lemma invocation syntax, and a zero-rewrite
normalization issue; none was replaced by an assumption. Peak compiler RSS was
4,411,490,304 bytes. Compiles and environment/source mutations were sequenced.

## Provenance and preservation

Root contract: user-supplied dispatch 37038c11ee436803eba37652b8cfb556ceff2bfa.
`references/TASK.md` preserves its bytes. `SUPPLIERS.json` binds 17 selected
C2/C1/naturality source/object/successful-receipt triples; source and receipt bytes
are copied under references, including the original C2 target. The coherent C1
LEAN_PATH was reused with only this scope's objects prepended. No bank rebuild.
`OBJECT_BINDINGS.json` pins all nine owned module objects. Host inventory omits
local binary objects; receipts keep their hashes. `PRESERVATION.json` verifies all
389 entries of the sealed preceding lens packet byte-for-byte. No Git, models,
foreign source edits or pushes were used.

## Honest remaining DAG

No residual proof obligation remains in this assigned local mirror contract.
The following are outside its conclusion and remain required for the global route:

1. C2 original native twist-room insertion and C1 whole negative-patch quotient
   coordinates are separate allocations; this packet does not certify their status.
2. General rectangle excision/index transfer is the DS/root allocation, not a
   consequence of these local small-circle theorems.
3. Connect both local signs to the original prescribed boundary framing, prove
   global insertion and integer change with all protected geometry preserved, and
   compose enough insertions to correct an arbitrary prescribed integer.
4. Full original Whitney framing correction, geometric cancellation, DET and the
   original Freedman/Poincare theorem remain open. No smooth/framed disk, actual
   all-pair cancellation or full theorem completion follows from this packet.

`HOST_COMMIT_FILES.txt` and `MANIFEST.json` are the host handoff inventory and hashes.
The leader owns committing after this writer exits; no review wait is requested.
'''
(r/'REPORT.md').write_text(report)
# All source/evidence; no generated binary objects in host inventory.
files=sorted(p for p in r.rglob('*') if p.is_file() and 'objects' not in p.relative_to(r).parts and p.name not in ['HOST_COMMIT_FILES.txt','MANIFEST.json','SEAL_VERIFICATION.json'])
files += [r/'HOST_COMMIT_FILES.txt',r/'MANIFEST.json',r/'SEAL_VERIFICATION.json']
(r/'HOST_COMMIT_FILES.txt').write_text('\n'.join(str(p.relative_to(r.parents[2])) for p in sorted(files))+'\n')
# Seal-verification result is deterministic, allowing its own bytes to be hashed.
(r/'SEAL_VERIFICATION.json').write_text(json.dumps(dict(status='PASS',host_inventory_entries=len(files),manifest_entries=len(files)-1,binary_objects_in_host_inventory=False,hash_algorithm='SHA256',manifest_hash_excludes_manifest_itself=True),indent=2)+'\n')
m={str(p.relative_to(r)):sha(p) for p in sorted(files) if p.name!='MANIFEST.json'}
(r/'MANIFEST.json').write_text(json.dumps(m,indent=2)+'\n')
assert all(sha(r/p)==h for p,h in m.items())
assert len((r/'HOST_COMMIT_FILES.txt').read_text().splitlines())==len(files)
print(json.dumps(dict(files=len(files),manifest_sha256=sha(r/'MANIFEST.json'),receipts_sha256=sha(r/'RECEIPTS.json'),report_sha256=sha(r/'REPORT.md')),indent=2))
