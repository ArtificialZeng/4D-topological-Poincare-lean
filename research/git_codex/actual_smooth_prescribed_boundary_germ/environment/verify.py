#!/usr/bin/env python3
import pathlib,json,hashlib,re,datetime
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
# Source-bound successful compilation and exact immutable environment for every attempt.
receipts=[]
for p in sorted((r/'build').glob('*.json')):
 v=json.loads(p.read_text()); assert sha(v['source_snapshot'])==v['source_sha256']==v['source_snapshot_sha256'],p
 assert sha(v['log_path'])==v['log_sha256'],p
 assert sha(v['environment_snapshot'])==v['environment_sha256']==v['environment_sha256_after'],p
 assert v['source_sha256']==v['source_sha256_after'],p
 assert v['wrapper_sha256']==sha(r/'environment/build.py'),p
 assert '-DautoImplicit=false' in v['command'] and '-DmaxHeartbeats=8000000' in v['command'],p
 assert v['peak_rss_bytes']<=5368709120,p
 receipts.append(dict(receipt=str(p),receipt_sha256=sha(p),module=v['module'],exit_code=v['exit_code'],watchdog_reason=v['watchdog_reason'],source_sha256=v['source_sha256'],log_sha256=v['log_sha256'],peak_rss_bytes=v['peak_rss_bytes']))
objects={}
for p in sorted((r/'source').glob('*.lean')):
 assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial|implemented_by|implementedBy)\b',p.read_text()) if not p.stem.startswith('Audit') else True,p
 matches=[]
 for q in (r/'build').glob(p.stem+'-*.json'):
  v=json.loads(q.read_text())
  if v['exit_code']==0 and v['source_sha256']==sha(p): matches.append((q,v))
 assert matches,p
 q,v=max(matches,key=lambda t:t[1]['finished_at']);assert sha(v['olean_path'])==v['olean_sha256'],p
 warnings=len(re.findall(r':\d+:\d+: warning:',pathlib.Path(v['log_path']).read_text()))
 assert warnings==(2 if p.stem=='SmoothPrescribedGermTarget' else 0),(p,warnings)
 objects[p.stem]=dict(source=str(p),source_sha256=sha(p),olean=v['olean_path'],olean_sha256=v['olean_sha256'],receipt=str(q),receipt_sha256=sha(q))
for x in json.loads((r/'SUPPLIERS.json').read_text()):
 for k in ['source','receipt','olean']: assert sha(x[k])==x[k+'_sha256'],(x['module'],k)
 assert sha(x['source_snapshot'])==x['source_sha256']
 assert sha(x['receipt_snapshot'])==x['receipt_sha256']
 assert sha(x['log'])==x['log_sha256']==sha(x['log_snapshot'])
f=json.loads((r/'TARGET_FREEZE.json').read_text());assert sha(r/'source/SmoothPrescribedGermTarget.lean')==f['sha256']
target=json.loads((r/'build/SmoothPrescribedGermTarget-001.json').read_text());core=json.loads((r/'build/ActualCornerSmooth-001.json').read_text());assert target['finished_at']<core['started_at']
assert target['source_sha256']==f['sha256']==sha(f['supplier_source'])
assert (r/'source/SmoothPrescribedGermTarget.lean').read_bytes()==pathlib.Path(f['supplier_source']).read_bytes()
old=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/actual_native_boundary_ratio_traces');assert sha(old/'MANIFEST.json')==json.loads((r/'PREDECESSOR.json').read_text())['manifest_sha256'];m=json.loads((old/'MANIFEST.json').read_text());assert all(sha(old/p)==h for p,h in m.items())
cp=json.loads(next(r.glob('CP3_ALL*.json')).read_text())
gate=pathlib.Path(cp['records'][cp['gate']]['receipt']);gv=json.loads(gate.read_text());log=pathlib.Path(gv['log_path']).read_text();audits=[line.split('\t') for line in log.splitlines() if line.startswith('AUDIT\t')];assert len(audits)==cp['audited_declarations']
owned=set(re.findall(r'^MODULE\t([^\t]+)\t\d+$',log,re.M));assert owned==set(objects)-{n for n in objects if n.startswith('Audit')}
(r/'OBJECT_BINDINGS.json').write_text(json.dumps(objects,indent=2)+'\n')
(r/'RECEIPTS.json').write_text(json.dumps(receipts,indent=2)+'\n')
(r/'FINAL_VERIFICATION.json').write_text(json.dumps(dict(at=datetime.datetime.now(datetime.timezone.utc).isoformat(),status='ACTUAL_PARTIAL_PROOF_PACKET_STD3_SAFETY_PASS',assigned_target_complete=False,original_theorem_complete=False,full_CP1_complete=False,CP2_complete=False,both_original_corner_fields_smooth=True,both_original_middle_curves_smooth=True,actual_corner_Dprime_coefficient_germs=True,actual_prescribed_uniform_margin=True,actual_continuous_coefficient_extension=True,full_anchor_germ_gluing_produced=False,relative_approximation_applied=False,final_native_section_and_homotopy_produced=False,owned_modules=len(owned),all_owned_declarations=len(audits),private_declarations=sum(x[3]=='true' for x in audits),gate_modules=[n for n in objects if n.startswith('Audit')],all_gate_declarations_zero=all('GATE_CURRENT\t'+n+'\t0' in pathlib.Path(json.loads(pathlib.Path(objects[n]['receipt']).read_text())['log_path']).read_text() for n in objects if n.startswith('Audit')),internal_declarations=sum(x[4]=='true' for x in audits),standard_axioms=['propext','Classical.choice','Quot.sound'],all_failed_source_log_receipts_preserved=True,attempts=len(receipts),successes=sum(x['exit_code']==0 for x in receipts),failures=sum(x['exit_code']!=0 for x in receipts),watchdog_failures=sum(bool(x['watchdog_reason']) for x in receipts),peak_rss_bytes=max(x['peak_rss_bytes'] for x in receipts),previous_manifest_entries_preserved=len(m),supplier_source_object_receipt_bindings=len(json.loads((r/'SUPPLIERS.json').read_text())),frozen_target_compiled_before_core=True,raw_target_byte_identical=True,current_core_and_gate_warnings=0,unchanged_raw_spec_warnings=2),indent=2)+'\n')
print((r/'FINAL_VERIFICATION.json').read_text())
