#!/usr/bin/env python3
"""Record an honest, source-bound complete local checkpoint; coordinator commits."""
import datetime,hashlib,json,pathlib
root=pathlib.Path(__file__).resolve().parent.parent
worktree=root.parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
write=lambda p,d:p.write_text(json.dumps(d,indent=2)+'\n')
ref=lambda p:{'path':str(p),'sha256':sha(p)}
v=read(root/'build/verification.json');assert v['status']=='PASS'
failures=[pathlib.Path(p) for p in v['failure_receipts']]
checks=[root/'CHECKPOINT00.json',root/'CHECKPOINT01.json',root/'CHECKPOINT02.json']
cp={'status':'RAW_SAME_RICH_FINAL_GEOMETRY_ALL_OWNED_STD3_SAFETY_PASS','recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'owned_receipts':v['current_successful_receipts'],'verification':ref(root/'build/verification.json'),'remaining_gap_for_frozen_target':None,'temporary_core_hypotheses':[],'remaining_DAG':v['remaining_DAG'],'commit_sha':None,'no_git_used':True}
write(root/'CHECKPOINT03.json',cp);checks.append(root/'CHECKPOINT03.json')
rec=v['current_successful_receipts']
report=f'''# SAME rich collar → boundary-clean generic disk

The frozen ORIGINAL A/D-only target is proved. Official Lean 4.35.0 Release
compiled all {v['owned_module_count']} owned modules. The all-owned gate checked
**{v['owned_declaration_count']} declarations**, including {v['private_declaration_count']} private
and {v['internal_detail_declaration_count']} generated/internal declarations, with only
`propext`, `Classical.choice`, and `Quot.sound`; no axioms, unsafe, partial,
implementedBy, or sorryAx dependencies passed the gate.

Task contract: user-reported root `4be76998a`. Predecessor: user/task-reported
host `6e0503002`, untouched. No Git commands, models, push, dependency rebuild,
new object overlay, or writes outside the assigned new scope were used.
No local author commit is claimed; the coordinator commits this packet.

## Exact raw result

`SameRichTarget.sameRichCollarGenericDiskTarget` takes only the ORIGINAL
TubeArcData A, original continuous closed disk D, and D's literal old-circle
boundary equation (plus ambient/tube type data). It outputs one rich E/W,
original source homeomorphism and BoundaryComparison, inserted filling F and
open whole-frontier agreement N, and an actual ProtectedGenericDisk of
**that W.collar**, F, and N. No successful collar, immersion, genericity,
protected-injectivity, no-triple, normal extension, or framing input is added.

The record exposes the actual native smooth beta, rank two/injective native
derivative and target interiority on the literal planeCoordinates inverse image
of lens, self-transversality, absence of triples, finite self-pairs/images and
involution, whole-frontier-versus-WHOLE-source injectivity, a finite actual
isolated double-point packet P with both representative centers in SOURCE
interior, and the SAME compact K with frontier lens inside interior K. The
final beta equals W.collar on the OPEN set interior K, not only on the boundary.
The genuine homotopy starts at the inserted original-source filling F and ends
at beta, and is fixed on interior K. The original continuous D is used by the
insertion supplier; the reported relative homotopy is specifically F → beta.

## Actual proof and same-choice discipline

`SameRichMain` calls `originalOpenEdgeGeometryTarget_holds` ONCE, then calls
`wholeCollarInsertionTarget_holds` with its specific W.collar and original D.
It passes exactly that C/F/N to `fixed_collar_generic_core`.

`SameRichCore` calls the genuine parameterized `actualGenericDiskFinal A C F N`,
then `protected_collar_no_triple_step`, then `protected_boundary_clean_step`.
The last supplier itself invokes genuine `protected_boundary_preparation` and
finite protected-curve avoidance. The SAME C/K is fixed in both replacements.
`append_protected_replacement` concatenates the genuine relative homotopies
twice. The finite isolated packet is rebuilt for the FINAL beta using
`finite_isolated_double_point_packet`; centers are interior because the final
beta is whole-boundary-clean. None of the old ORIGINAL wrappers that choose
a different existential collar is used by Main or Core.

## Native geometry delivered to the final beta

`SameRichGeometry` and `SameRichConsumers` retain all four W whole-map
identities and all six open-edge identities via the actual E/W record. They
export ten `SameBetaOn` comparisons on interior K intersected with the
respective original open patch. Each includes value equality and actual
native derivative AND range comparisons in BOTH Plane and complex source
models, using planeCoordinates and explicit tangentSpaceCast target transport.

`same_beta_native_range` proves the complex beta range equals the native
collar range transported to beta's equal basepoint. Coordinate surjectivity is
proved explicitly. `same_beta_boundary_geometry` delivers, for every
0<t<1, BOTH actual sheet-intersection lines, both quotient-image dimensions,
and the nonzero upper quarter-turn quotient normal class for mfderiv of
beta ITSELF. It does not claim a globally continuous lower representative,
whole-boundary framing, or zero obstruction.

`exact_original_raw_target` consumes the unchanged frozen raw Prop.
`expanded_original_same_beta_consumer` gives its literal ORIGINAL A/D-only
signature, strengthened by the final beta geometry and all ten native patch
comparisons. `actual_interior_packet_consumer` and
`no_three_preimages_consumer` expose the actual packet and pointwise absence
of triples.

## Checkpoints and receipts

- Target freeze: `{pathlib.Path(rec['SameRichTarget']['receipt']).name}`; compiled
  and frozen BEFORE all proof sources/builds. TARGET_FREEZE.json and CP00 bind it.
- Actual fixed-C core: `{pathlib.Path(rec['SameRichCore']['receipt']).name}` / CP01.
- Exact original raw theorem: `{pathlib.Path(rec['SameRichMain']['receipt']).name}` / CP02.
- Final native geometry: `{pathlib.Path(rec['SameRichGeometry']['receipt']).name}`.
- Exact and expanded consumers: `{pathlib.Path(rec['SameRichConsumers']['receipt']).name}`.
- All-owned/private/generated gate: `{pathlib.Path(rec['AuditSameRich']['receipt']).name}` / CP03.
- `build/verification.json`: source/object/log/snapshot hashes, frozen chronology,
  official435 binary SHA/version, all {v['compiler_attempts_checked']} attempts, supplier pins,
  same-choice assembly checks and exact consumer coverage.
- `environment/supplier_bindings.json`: {v['supplier_count']} named source/selected-object
  pins, all with actual source-matching success receipts; no historical hash invented.
- `ARTIFACTS.json`: exact coordinator commit paths, including failures and source
  snapshots. Compiled object hashes are bound separately; objects are not requested for commit.
- `build/PACKET_CHECK.json`: final source-bound manifest verification.

All {len(failures)} failed compiler attempts remain immutable with logs and source snapshots:
'''
for p in failures:report+=f'- `build/{p.name}`.\n'
report+='''
Target001 exposed incomplete dependency-cache ordering; the prior environment
bytes are preserved and a pre-existing verified cache was selected. Target002
needed the actual geometry namespace. Relative001 duplicated a local Plane
abbreviation. Geometry001 exposed a patch-openness name and genuine coordinate/
quotient type mismatches; Geometry002 required dependent quotient transport
through explicit equal range parameters. Those defects were fixed and the
current sources recompiled; no failed attempt is presented as success.

## Honest remaining DAG

No missing hypothesis or proof gap remains for this frozen local target.
This produces a smooth GENERIC immersed disk with protected original boundary
geometry. Remaining mathematical work includes prescribed relative Whitney
framing/obstruction vanishing, framed locally flat embedded Whitney disks and
actual DET hypotheses, Whitney moves/geometric 2/3 cancellation, proper infinite
assembly and the SAME-W product, then the unconditional original
Freedman/Poincare endpoint. No canonical sigma, zero obstruction, embedded or
framed disk, DET, product, or full original theorem is claimed here.
'''
(root/'REPORT.md').write_text(report)
base={'task':'CX-CODEX1-SAME-RICH-COLLAR-GENERIC-DISK','contract_user_reported':'4be76998a','status':'COMPLETE_LOCAL_RAW_TARGET','commit_sha':None,'no_git_used':True,'coordinator_commit_pending':True,'target_freeze':ref(root/'TARGET_FREEZE.json'),'verification':ref(root/'build/verification.json'),'report':ref(root/'REPORT.md'),'checkpoints':[ref(p) for p in checks],'owned_receipts':rec,'owned_sources':[ref(p) for p in sorted((root/'source').glob('*.lean'))],'named_original_apis':[s['source'] for s in read(root/'environment/supplier_bindings.json')['suppliers']],'supplier_bindings':ref(root/'environment/supplier_bindings.json'),'failed_compiler_receipts':[ref(p) for p in failures],'metadata_failure_receipts':[ref(pathlib.Path(p)) for p in v['metadata_failure_receipts']],'remaining_gap_for_frozen_target':None,'temporary_core_hypotheses':[],'remaining_DAG':v['remaining_DAG'],'raw_supplier':'Poincare4D.SameRichCollarGenericDisk.sameRichCollarGenericDiskTarget_holds','expanded_supplier':'Poincare4D.SameRichCollarGenericDisk.expanded_original_same_beta_consumer'}
write(root/'PROVENANCE.json',base)
write(root/'HANDOFF_FINAL.json',dict(base,provenance=ref(root/'PROVENANCE.json')))
excluded={root/'ARTIFACTS.json',root/'build/PACKET_CHECK.json'}
files=sorted(p for p in root.rglob('*') if p.is_file() and p not in excluded and 'objects' not in p.relative_to(root).parts and '__pycache__' not in p.parts)
write(root/'ARTIFACTS.json',{'scope':str(root),'commit_sha':None,'no_git_used':True,'files':[{'path':str(p.relative_to(worktree)),'sha256':sha(p)} for p in files],'commit_paths':sorted(str(p.relative_to(worktree)) for p in files+list(excluded)),'objects_not_requested_for_commit':[ref(p) for p in sorted((root/'objects').glob('*.olean'))]})
print('Recorded report, CP03, provenance, handoff, manifest:',len(files),'files')
