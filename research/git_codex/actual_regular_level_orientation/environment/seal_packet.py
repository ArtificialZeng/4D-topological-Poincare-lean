#!/usr/bin/env python3
"""Validate actual bounded receipts and freeze this exclusive author packet."""
import datetime,hashlib,json,pathlib,re
root=pathlib.Path(__file__).resolve().parent.parent
H=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(pathlib.Path(p).read_text())
now=datetime.datetime.now(datetime.timezone.utc).isoformat()
freeze=load(root/'TARGET_FREEZE.json')
assert H(root/'source/RegularLevelOrientationTarget.lean')==freeze['sha256']
modules=['RegularLevelOrientationTarget','RegularLevelOrientationCapped','RegularLevelOrientationNormal','RegularLevelOrientationMain','RegularLevelOrientationConsumers','RegularLevelOrientationOriginal','RegularLevelOrientationAudit']
latest={};attempts=[]
for p in root.glob('build/*.json'):
    d=load(p)
    if 'command' not in d or 'module' not in d:continue
    d['receipt_path']=str(p);attempts.append(d)
    assert H(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256']
    assert H(d['log_path'])==d['log_sha256']
    assert d['source_sha256']==d['source_sha256_after']
    assert d['timeout_seconds']==240
    assert d['rss_bound_bytes']==6*1024**3
    assert d['rss_bound_verified']
    assert not d['live_rss_cap_enforced']
for module in modules:
    source=root/'source'/(module+'.lean')
    matches=[d for d in attempts if d['module']==module and d['exit_code']==0 and d['source_sha256']==H(source)]
    assert matches,module
    d=max(matches,key=lambda x:x['finished_at'])
    assert H(d['olean_path'])==d['olean_sha256']
    latest[module]=d
log=pathlib.Path(latest['RegularLevelOrientationAudit']['log_path']).read_text()
assert 'REGULAR_LEVEL_ORIENTATION_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS' in log
assert 'REGULAR_LEVEL_ORIENTATION_LITERAL_RAW_AND_ORIGINAL_CONSUMERS_PASS' in log
assert 'actual_original_orientation_from_realization' in log
count=int(re.search(r'^COUNT\t(\d+)$',log,re.M).group(1))
reused=int(re.search(r'^REUSED_COUNT\t(\d+)$',log,re.M).group(1))
owned_rows=[l.split('\t') for l in log.splitlines() if l.startswith('AUDIT\t')]
private=sum(x[3]=='true' for x in owned_rows)
internal=sum(x[4]=='true' for x in owned_rows)
failures=[{'module':d['module'],'exit_code':d['exit_code'],'receipt':d['receipt_path'],'source_snapshot':d['source_snapshot']} for d in attempts if d['exit_code']!=0]
for pin in load(root/'environment/SOURCE_PIN_CHECK.json'):assert pin['matches_task_pin']
prov=load(root/'PROVENANCE.json')
prov.update({'sealed_at':now,'task_closed_frozen_targets':True,'accepted_owned_declarations':count,'accepted_reference_declarations':reused,'actual_original_endpoint':'Poincare4D.ActualRegularLevelOrientation.actual_original_orientation_from_realization','source_freeze_unchanged':True,'final_audit_receipt':latest['RegularLevelOrientationAudit']['receipt_path'],'preserved_compile_failure_count':len(failures)})
task=pathlib.Path(prov['task_path']);prov['task_file_sha256']=H(task)
(root/'PROVENANCE.json').write_text(json.dumps(prov,indent=2)+'\n')
for stage,module in [('Original-endpoint','RegularLevelOrientationOriginal'),('Final-std3-safety','RegularLevelOrientationAudit')]:
    d=latest[module]
    (root/'build'/('CHECKPOINT_'+stage.replace('-','_')+'.json')).write_text(json.dumps({'stage':stage,'receipt':d['receipt_path'],'source_sha256':d['source_sha256'],'olean_sha256':d['olean_sha256'],'exit_code':0},indent=2)+'\n')
summary={'status':'PASS','sealed_at':now,'frozen_targets_proved':True,'owned_modules':modules,'owned_declarations':count,'owned_private_declarations':private,'owned_internal_generated_declarations':internal,'reference_modules_audited':15,'reference_declarations':reused,'allowed_axioms':['propext','Classical.choice','Quot.sound'],'latest_source_matched_successes':{m:{k:d[k] for k in ['receipt_path','source_sha256','olean_path','olean_sha256']} for m,d in latest.items()},'compiler_attempt_count':len(attempts),'compiler_failure_count':len(failures),'preserved_compiler_failures':failures,'metadata_failure_records':['build/PROVENANCE_CHECK_ATTEMPT_001.json','build/PROVENANCE_CHECK_ATTEMPT_002.json','build/PROVENANCE_CHECK_ATTEMPT_003.json'],'metadata_final_check':'build/PROVENANCE_CHECK_004.json','maximum_observed_compiler_peak_rss_bytes':max(d['peak_rss_bytes'] for d in attempts),'timeout_seconds_per_build':240,'live_rss_cap_enforced':False,'only_assigned_scope_written':True,'git_or_push_used':False,'models_dispatched':False,'mathematical_gap_in_frozen_OW_OX_targets':None,'outside_task_open':['same-G sign consumer integration','finite standard signed plumbing pair and outer-boundary matching','Whitney framing zero and disk embedding theorem','geometric cancellation','proper product recognition','full topological Poincare endpoint']}
(root/'build/PACKET_CHECK.json').write_text(json.dumps(summary,indent=2)+'\n')
report=f'''The frozen O-W and O-X targets are proved on the same native capped cylinder and the same existing `actualFullLevelSmoothChartedSpace`. This is an author proof packet, with host commit left to the coordinator. No Git, push, new model, or foreign write was used.

The task file corrects launch pin `8368bad` to reported contract `fa7d8c5f63c1bcf59383d0b8b5cd540409d689a8`. Both exact raw targets were frozen and compiled before proof sources were written. `TARGET_FREEZE.json` records the unchanged target hash and Target-003 success receipt. O-X explicitly installs the existing `actualFullLevel_isManifold` theorem to elaborate `ManifoldOrientation`; this adds no hypothesis or atlas.

- O-W: orient the genuine interval through its actual derivative, form the product with explicit oP, then restrict to literal `cappedOpen U`. Receipt: `build/RegularLevelOrientationCapped-001.json`.
- O-N: specialize `exists_actual_native_regular_slab_field` to a=b=c and literal end restrictions. Its genuine smooth bundle field yields ν(w)(a)=(-a)•V(w.val), bundle continuity and the canonical real tangent equation dg(νa)=a. Receipt: `build/RegularLevelOrientationNormal-001.json`.
- O-X: dg reads the first component of the split map; actual inclusion injectivity reads the second. The proved dimension equality 1+4=5 gives bijectivity. `ambientSplitSmoothOrientation` and the existing smooth/manifold-orientation conversion produce the exact target. Receipt: `build/RegularLevelOrientationMain-001.json`.
- Exact consumers: expanded raw inputs; the simply-connected-P orientation producer; `OriginalMorseData` with compactness discharged by D.sublevels; and the same `OriginalRealization`. Receipt: `build/RegularLevelOrientationConsumers-002.json`.
- Strong actual endpoint: `actual_original_orientation_from_realization` derives P's simple connectivity from the supplied bottom retraction/deformation and the realization's known simple connectivity. It then invokes the actual orientation producer. Receipt: `build/RegularLevelOrientationOriginal-002.json`. No extra simply-connected-P or simply-connected-level instance is an input to this endpoint.

The final all-owned gate passed: {count} declarations from {len(modules)} owned modules ({private} private, {internal} internal/generated), plus {reused} declarations from all 15 locally compiled reference modules. It checks every declaration by owning module, including private/generated declarations, standard-three-axiom dependencies, new axioms, unsafe, partial, and implementedBy. Receipt and full output: `build/RegularLevelOrientationAudit-002.json` and `.log`. Exact raw and original consumers are asserted present, and their axioms printed. Machine summary: `build/PACKET_CHECK.json`.

All 17 task source pins match. `environment/FIRST_RESOLUTION_SUPPLIERS.json` records exact first-resolved named supplier objects, source hashes, and success receipts. CappedBoundary resolves through a one-import compatibility reexport to the canonical formal source; that defining source has the identical non-import body to the task-pinned legacy source. The alias build receipt, canonical source/object, and current hashes are recorded separately, without equating distinct object bytes. The original realization's first-resolved source is byte-identical to the task's named peer source.

Only the 15 missing modules in the named orientation suppliers' import closure were compiled from unchanged reference source. All other imports were reused. Lean's namespace lookup required a local union of read-only inherited DG object symlinks; `environment/prepare_reference_overlay.py` reconstructs it. The manifest excludes these inherited links rather than hashing the whole dependency bank.

Official compiler: {prov['compiler_version']}. Every compiler attempt used the 240-second wrapper and 8,000,000 heartbeat option. Peak RSS was checked after exit against 6 GiB; the largest observed compiler peak was {summary['maximum_observed_compiler_peak_rss_bytes']} bytes. A live RSS cap is unavailable in this sandbox and is not claimed. The gate has a local 600,000-heartbeat limit within the wrapper maximum.

All {len(attempts)} actual compiler attempts and their source snapshots/logs/receipts remain, including {len(failures)} failures (two raw-target elaboration failures, an end-restriction rewrite failure, and a missing scoped-notation failure). The last failure's Lean elaboration recovery emitted a sorry warning in an exit-1 build; accepted sources and audited objects contain no sorry dependency. Three administrative provenance-check failures are also retained, followed by successful exact alias resolution in `build/PROVENANCE_CHECK_004.json`.

There is no remaining proof gap in the frozen O-W/O-X contract. The original endpoint honestly takes the already selected smooth realization and a true original three-stratum regular value. It does not newly construct original smoothing, a Morse realization, or a regular-value sequence. Generic hsub-free orientability is not claimed. Same-G sign-consumer integration belongs to its separate owner; finite standard pair/outer-boundary matching, Whitney framing zero, DET, cancellation, proper product recognition and the full topological Poincare theorem remain open outside this task. No other author's source was edited.

Seal time: {now}. See `ARTIFACTS.json` for all regular owned files and hashes; the manifest itself and inherited symlinks are excluded from its self-hash list.
'''
(root/'REPORT.md').write_text(report)
files=[]
for p in sorted(root.rglob('*')):
    if not p.is_file() or p.is_symlink() or p.name=='ARTIFACTS.json':continue
    files.append({'path':str(p.relative_to(root)),'bytes':p.stat().st_size,'sha256':H(p)})
manifest={'scope':str(root),'generated_at':now,'status':'AUTHOR_PROVED_KERNEL_AND_STD3_SAFETY_PASS','host_commit':'Coordinator-owned; no Git used','files':files,'exclusions':['ARTIFACTS.json (self)','read-only inherited DG symlink union (recipe and first-resolution named records included)']}
(root/'ARTIFACTS.json').write_text(json.dumps(manifest,indent=2)+'\n')
for entry in files:assert H(root/entry['path'])==entry['sha256']
print(json.dumps({'status':'PASS','manifest_files':len(files),'manifest_sha256':H(root/'ARTIFACTS.json'),'owned':count,'reference':reused,'compiler_attempts':len(attempts),'preserved_compile_failures':len(failures),'latest_audit':latest['RegularLevelOrientationAudit']['receipt_path']},indent=2))
