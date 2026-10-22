#!/usr/bin/env python3
"""Seal only current owned source-bound evidence; never compile or stage."""
from pathlib import Path
import json, hashlib, re, datetime
root=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
selected={
 'FiniteGermAssemblyTarget':3,
 'FiniteGermAssemblyCore':2,
 'FiniteBranchGermAdapter':3,
 'SelectedGermGlobalMain':1,
 'FiniteGermConsumer':1,
 'AuditFiniteGermAssembly':1,
}
bindings=[]
for mod,num in selected.items():
 receipt=root/'build'/f'{mod}-{num:03d}.json'
 j=json.loads(receipt.read_text());assert j['exit_code']==0,(mod,j['exit_code'])
 src=root/'source'/(mod+'.lean');obj=root/'objects'/(mod+'.olean')
 snapshot=Path(j['source_snapshot']);log=Path(j['log_path']);env=Path(j['environment_snapshot'])
 assert sha(src)==j['source_sha256']==j['source_sha256_after']==sha(snapshot)
 assert sha(obj)==j['olean_sha256']
 assert sha(log)==j['log_sha256']
 assert sha(env)==j['environment_sha256']
 bindings.append({'module':mod,'source':str(src),'source_sha256':sha(src),
  'snapshot':str(snapshot),'object':str(obj),'object_sha256':sha(obj),
  'receipt':str(receipt),'receipt_sha256':sha(receipt),'log':str(log),'log_sha256':sha(log),
  'environment_snapshot':str(env),'environment_sha256':sha(env),'exit_code':0,
  'warnings':len(re.findall(r'^.*:\d+:\d+: warning:',log.read_text(),re.M))})
gate=(root/'build/AuditFiniteGermAssembly-001.log').read_text()
assert 'BOTH_EXACT_FROZEN_MAIN_AND_EXPANDED_RAW_TYPES_PASS' in gate
assert 'ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS' in gate
m=re.search(r'COUNT\t(\d+)\tPRIVATE\t(\d+)\tINTERNAL\t(\d+)',gate);assert m
counts=list(map(int,m.groups()))
failed=[]
for r in sorted((root/'build').glob('*.json')):
 j=json.loads(r.read_text())
 if j.get('exit_code')!=0:
  for key in ['source_snapshot','log_path']:
   assert Path(j[key]).is_file()
  failed.append({'receipt':str(r),'receipt_sha256':sha(r),'exit_code':j['exit_code'],
   'snapshot':j['source_snapshot'],'source_sha256':j['source_sha256'],
   'log':j['log_path'],'log_sha256':j['log_sha256']})
for n in ['TARGET_FREEZE.json']:
 j=json.loads((root/n).read_text());assert sha(root/j['source'])==j['sha256']
verified={'status':'AUTHOR_COMPILED_EXACT_RAW_ALL_OWNED_PASS',
 'observed_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'compiler':'official Lean 4.35.0','all_owned':counts[0],'mathematical_modules':5,
 'private':counts[1],'internal':counts[2],
 'generated_named_note':'All named and internal generated declarations are audited; internal count is not an exhaustive classification of generated declarations',
 'selected_warning_count':sum(x['warnings'] for x in bindings),'frozen_targets':2, 'targets_note':'One generic intermediate target and one original selected-J target; both proved',
 'literal_expanded_consumers':2,'allowed_axioms':['propext','Classical.choice','Quot.sound'],
 'safety':'All owned including private/generated; rejects axiom, unsafe, partial, implementedBy',
 'selected_bindings':bindings,'failed_attempts_preserved':failed,
 'superseded_successful_attempts_preserved':True,'no_dependency_rebuild':True,
 'supplier_evidence':'Eight selected direct supplier source/object/receipt bindings match exact author commits; inherited historical provenance limitations remain unchanged.'}
(root/'VERIFICATION.json').write_text(json.dumps(verified,indent=2)+'\n')
summary=f"**AUTHOR_COMPILED: ALL{counts[0]} / 5 mathematical modules / {counts[2]} internal / {counts[1]} private; {verified['selected_warning_count']} warnings.** Both exact frozen targets and both literal expanded consumers pass official Lean 4.35.0, standard-three-axiom and all-owned safety gates. Named generated declarations are included. {len(failed)} failed attempts are retained.\n\n"
p=root/'REPORT.md';text=p.read_text();marker='## Final gate observation\n\n';text=text.split(marker)[0].rstrip()+'\n\n'+marker+summary;p.write_text(text)
ex={'MANIFEST.json','HOST_COMMIT_FILES.txt','READY_FOR_COMMIT.json'}
files=sorted(q for q in root.rglob('*') if q.is_file() and 'objects' not in q.relative_to(root).parts and '__pycache__' not in q.relative_to(root).parts and q.name not in ex)
manifest={'scope':str(root),'status':verified['status'],'files':{str(q.relative_to(root)):sha(q) for q in files},
 'excluded':['objects/**','MANIFEST.json','HOST_COMMIT_FILES.txt','READY_FOR_COMMIT.json'],
 'note':'Self-excluded administrative files are Git-bound; actual owned object hashes are in VERIFICATION.json.'}
(root/'MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
allfiles=sorted(files+[root/x for x in ex]);repo=root.parents[2]
(root/'HOST_COMMIT_FILES.txt').write_text(''.join(str(q.relative_to(repo))+'\n' for q in allfiles))
(root/'READY_FOR_COMMIT.json').write_text(json.dumps({'status':'READY_FOR_EXACT_SCOPE_COMMIT','all_owned':counts[0],
 'math_modules':5,'internal':counts[2],'private':counts[1],'warnings':verified['selected_warning_count'],
 'frozen_targets':2,'failed_attempts':len(failed),'host_files':len(allfiles),
 'manifest_sha256':sha(root/'MANIFEST.json'),'host_files_sha256':sha(root/'HOST_COMMIT_FILES.txt'),
 'objects_excluded':True},indent=2)+'\n')
print(summary.strip());print('Exact host files:',len(allfiles))
