from pathlib import Path
import datetime, hashlib, json

p = Path(__file__).resolve().parent
root = p.parents[2]
def sha(q): return hashlib.sha256(q.read_bytes()).hexdigest()
def utc(t): return datetime.datetime.fromtimestamp(t, datetime.timezone.utc).isoformat()
maths = ['MovedBeltSourceFrame','ActualMovedBeltCriticalFraming','OriginalMovedBeltCriticalFraming']
records = []
env_hash = sha(p/'environment.json')
for n in maths + ['Audit']:
    q = sorted((p/'build').glob(n+'-*.json'))[-1]
    r = json.loads(q.read_text())
    s = p/(n+'.lean')
    log = q.with_suffix('.log')
    obj = p/'objects'/(n+'.olean')
    assert r['exit_code'] == 0 and r['source_stable']
    assert r['source_sha256'] == r['source_sha256_after'] == sha(s)
    records.append({'module':n,'source_sha256':sha(s),'source_stable':True,
      'raw_receipt_path':str(q),'raw_receipt_sha256':sha(q),'raw_receipt':r,
      'cwd':str(p),'environment_sha256':env_hash,'log_path':str(log),
      'log_sha256':sha(log),'object_path':str(obj),'object_sha256':sha(obj),
      'receipt_write_observed_at_utc':utc(q.stat().st_mtime),
      'timestamp_basis':'Filesystem mtime of original success receipt; raw receipt did not record process wall-clock completion.'})
audit_log = (p/'build/Audit-001.log').read_text()
counts = {}
for line in audit_log.splitlines():
    parts = line.split('\t')
    if parts[0] == 'MODULE': counts[parts[1]] = int(parts[2])
assert counts == {'MovedBeltSourceFrame':12,'ActualMovedBeltCriticalFraming':13,'OriginalMovedBeltCriticalFraming':1}
assert '\nCOUNT\t26\n' in '\n'+audit_log
sources = ['TASK.md','MovedBeltSourceFrame.lean','ActualMovedBeltCriticalFraming.lean',
 'OriginalMovedBeltCriticalFraming.lean','Audit.lean','environment.json','compile.py',
 'freeze.py','REPORT.md','HANDOFF.md','.gitignore','build/toolchain-version.json']
source_hashes = {n:sha(p/n) for n in sources}
(p/'SOURCE_MANIFEST.json').write_text(json.dumps(source_hashes,indent=2)+'\n')
dep_paths = [
 'research/git_codex/open_subset_normal_frames/OpenNormalFrameTransport.lean',
 'research/git_codex/open_subset_normal_frames/PartialNormalFrameTransport.lean',
 'research/git_codex/actual_framed_sphere_transport/DiffeomorphismNormalTransport.lean',
 'research/git_codex/actual_framed_sphere_transport/ActualBandBeltFraming.lean',
 'research/git_codex/actual_tube_parallel_ambient_isotopy/ActualBandAmbientBelt.lean',
 'research/parallel_codex/common_level_next_20261020/ActualNextAttachingTubeClearance.lean',
 'research/parallel_codex/actual_critical_belt_barrier_20261020/ActualNextBeltBarrier.lean',
 'research/parallel_codex/actual_critical_barrier_flow_20261020/OriginalProtectedCriticalFlow.lean',
 'research/git_codex/actual_critical_smooth_complement_transport/CanonicalComplementDiffeomorph.lean',
 'research/git_codex/original_selected_critical_complement_diffeomorph/OriginalSelectedComplementDiffeomorph.lean']
verification = {'task':'CX-ACTUAL-MOVED-BELT-CRITICAL-FRAMING',
 'status':'AUTHOR_COMPILED_ALL_OWNED_AUDITED','scope':str(p),
 'frozen_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'mathematical_modules':maths,'sources_and_tools':source_hashes,
 'source_manifest_sha256':sha(p/'SOURCE_MANIFEST.json'),'final_build_records':records,
 'all_owned_audit':{'counts':counts,'total':26,'allowed_transitive_axioms':['propext','Classical.choice','Quot.sound'],
 'rejects':['owned axioms','unsafe','partial','implementedBy']},
 'dependency_proof_shas':{'open_frame_transport':'89b14aa095df4d5b3c1f277132b69959faee7148',
 'original_selected_canonical':'e2225da72c370f4e23dc57af8d4fa1f51a583d47',
 'canonical_complement':'eef31876c8204c39204d396caccd78f85bd39253',
 'actual_inverse':'5c25a7650665dcf9d8843dd4e5e979a74ca405d4',
 'same_chart_local_complement':'90dd70f66a796989c05ac6e8ce291b9befe79d04'},
 'direct_dependency_source_hashes':{str(root/n):sha(root/n) for n in dep_paths},
 'timestamp_note':'No process completion UTC was recorded by minimal compile.py; original receipt filesystem timestamps are separately labeled, not invented process timestamps.',
 'toolchain':json.loads((p/'build/toolchain-version.json').read_text()),
 'remaining_mathematics':['Whole thick tube/handle attachment compatibility and critical ordering/adjacency suppliers.','Whitney disk framing extension, Whitney move, DET/cancellation/product and original theorem.'],
 'original_theorem_complete':False,
 'scope_controls':{'git_or_index_operations':False,'old_source_edits':False,'unchanged_reference_rebuilds':False}}
(p/'verification.json').write_text(json.dumps(verification,indent=2)+'\n')
files = [n for n in sources if n != '.gitignore']+['SOURCE_MANIFEST.json','verification.json','READY_FOR_COMMIT.json']
for r in records:
    files += [str(Path(r['raw_receipt_path']).relative_to(p)),str(Path(r['log_path']).relative_to(p))]
ready = dict(verification)
ready['ready_for_root_commit'] = True
ready['files'] = [str((p/n).relative_to(root)) for n in files]
ready['next_step'] = 'Independent semantic review of actual SAME-sphere normal framing in canonical upper level; no disk framing/cancellation claim.'
(p/'READY_FOR_COMMIT.json').write_text(json.dumps(ready,indent=2)+'\n')
print('FROZEN',sum(counts.values()),sha(p/'READY_FOR_COMMIT.json'))
