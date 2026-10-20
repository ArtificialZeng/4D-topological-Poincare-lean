from pathlib import Path
import datetime,hashlib,json
p=Path(__file__).resolve().parent;root=p.parents[2]
sha=lambda q:hashlib.sha256(q.read_bytes()).hexdigest()
maths=['SmoothTubeRestriction','ActualMovedBeltCriticalTube','OriginalMovedBeltCriticalTube']
final={'SmoothTubeRestriction':'003','ActualMovedBeltCriticalTube':'002','OriginalMovedBeltCriticalTube':'001','Audit':'001'}
envhash=sha(p/'environment.json');records=[]
for n,k in final.items():
 q=p/'build'/f'{n}-{k}.json';r=json.loads(q.read_text());s=p/(n+'.lean');log=q.with_suffix('.log');o=p/'objects'/(n+'.olean')
 assert r['exit_code']==0 and r['source_stable']
 assert r['source_sha256']==r['source_sha256_after']==sha(s)
 assert r['environment_sha256']==envhash and r['log_sha256']==sha(log)
 assert r['cwd']==str(p) and r['started_utc']<=r['completed_utc']
 records.append(dict(module=n,source_sha256=sha(s),raw_receipt_path=str(q),raw_receipt_sha256=sha(q),raw_receipt=r,log_path=str(log),log_sha256=sha(log),object_path=str(o),object_sha256=sha(o)))
alog=(p/'build/Audit-001.log').read_text();counts={}
for l in alog.splitlines():
 a=l.split('\t')
 if a[0]=='MODULE':counts[a[1]]=int(a[2])
assert counts=={'SmoothTubeRestriction':33,'ActualMovedBeltCriticalTube':17,'OriginalMovedBeltCriticalTube':1}
assert '\nCOUNT\t51\n' in '\n'+alog
sources=['TASK.md']+[n+'.lean' for n in maths]+['Audit.lean','environment.json','compile.py','freeze.py','REPORT.md','HANDOFF.md','build/toolchain-version.json']
hashes={n:sha(p/n) for n in sources}
(p/'SOURCE_MANIFEST.json').write_text(json.dumps(hashes,indent=2)+'\n')
deps=['research/git_codex/actual_moved_belt_critical_framing/ActualMovedBeltCriticalFraming.lean','research/git_codex/actual_moved_belt_critical_framing/OriginalMovedBeltCriticalFraming.lean','research/git_codex/actual_moved_belt_critical_framing/MovedBeltSourceFrame.lean','research/git_codex/actual_normal_tube_obstacle_avoidance/UniformNormalNeighborhood.lean','research/git_codex/actual_normal_tube_obstacle_avoidance/NormalProductRestriction.lean','research/git_codex/actual_framed_sphere_transport/DiffeomorphismTubeTransport.lean','research/git_codex/actual_framed_sphere_transport/ActualBandBeltTube.lean','research/git_codex/actual_tube_parallel_ambient_isotopy/ActualBandAmbientBelt.lean','research/parallel_codex/common_level_next_20261020/ActualNextAttachingTubeClearance.lean','research/parallel_codex/actual_critical_belt_barrier_20261020/OriginalChartBallBarrier.lean','research/git_codex/actual_critical_smooth_complement_transport/CanonicalComplementDiffeomorph.lean']
v=dict(task='CX-ACTUAL-MOVED-BELT-CRITICAL-TUBE',status='AUTHOR_COMPILED_ALL_OWNED_AUDITED',scope=str(p),frozen_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),mathematical_modules=maths,sources_and_tools=hashes,source_manifest_sha256=sha(p/'SOURCE_MANIFEST.json'),final_build_records=records,all_owned_audit=dict(counts=counts,total=51,allowed_transitive_axioms=['propext','Classical.choice','Quot.sound'],rejects=['owned axioms','unsafe','partial','implementedBy']),dependency_proof_shas=dict(framing26='be03179ea1448e8ed6732e4d740f1adcfadf77cc',open_normal_frames='89b14aa095df4d5b3c1f277132b69959faee7148',original_selected_canonical='e2225da72c370f4e23dc57af8d4fa1f51a583d47'),direct_dependency_source_hashes={n:sha(root/n) for n in deps},timestamp_note='Actual subprocess start and completion UTC are recorded directly by compile.py in every raw receipt; no filesystem-time inference used.',toolchain=json.loads((p/'build/toolchain-version.json').read_text()),remaining_mathematics=['Identify SAME retained frame vectors with normal derivatives of produced Tout using actual chain rules and zero-section basepoint equality.','Supply valid original prior-band/earlier-belt configurations for intended groups; not manufactured here.','Disk framing/global Whitney/moves/DET/cancellation/product and original theorem.'],original_theorem_complete=False,independent_semantic_review='not claimed',scope_controls=dict(git_or_index_operations=False,old_source_edits=False,unchanged_reference_rebuilds=False))
(p/'verification.json').write_text(json.dumps(v,indent=2)+'\n')
files=sources+['SOURCE_MANIFEST.json','verification.json','READY_FOR_COMMIT.json']+[str(q.relative_to(p)) for q in sorted((p/'build').glob('*')) if q.suffix in {'.json','.log'} and str(q.relative_to(p)) not in sources]
ready=dict(v);ready['ready_for_root_commit']=True;ready['files']=[str((p/n).relative_to(root)) for n in files];ready['excluded_from_host_manifest']=['.gitignore','objects/'];ready['next_step']='Use actual outgoing full tube in two-tube transverse local geometry; separately prove precise frame-normal-derivative coherence if required.'
(p/'READY_FOR_COMMIT.json').write_text(json.dumps(ready,indent=2)+'\n')
print(json.dumps(dict(frozen_owned=51,ready_sha256=sha(p/'READY_FOR_COMMIT.json'),report_sha256=sha(p/'REPORT.md'),manifest_sha256=sha(p/'SOURCE_MANIFEST.json')),indent=2))
