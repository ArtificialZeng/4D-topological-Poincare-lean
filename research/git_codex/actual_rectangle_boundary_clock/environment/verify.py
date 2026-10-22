#!/usr/bin/env python3
from pathlib import Path
import hashlib,json,re,datetime
p=Path(__file__).resolve().parent.parent
h=lambda q:hashlib.sha256(q.read_bytes()).hexdigest()
accepted={'ClockTarget':2,'ClockCore':3,'ClockWinding':2,'ClockConsumer':1,'ClockAudit':1}
rows=[]
for mod,n in accepted.items():
 r=p/'build'/f'{mod}-{n:03}.json';d=json.loads(r.read_text());s=p/'source'/f'{mod}.lean';o=p/'objects'/f'{mod}.olean';log=Path(d['log_path']);sn=Path(d['source_snapshot']);e=Path(d['environment'])
 assert d['exit_code']==0 and d['watchdog_reason'] is None
 assert h(s)==d['source_sha256']==d['source_sha256_after']==h(sn)==d['source_snapshot_sha256']
 assert h(o)==d['olean_sha256'] and h(log)==d['log_sha256']
 assert h(e)==d['environment_sha256']==d['environment_sha256_after']
 assert 'warning:' not in log.read_text() and 'error:' not in log.read_text()
 rows.append({'module':mod,'source':str(s),'source_sha256':h(s),'object':str(o),'object_sha256':h(o),'receipt':str(r),'receipt_sha256':h(r)})
g=(p/'build/ClockAudit-001.log').read_text()
assert 'EXACT_FROZEN_MAIN_AND_EXPANDED_TYPES_PASS' in g
assert 'UNIQUE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS' in g
m=re.search(r'COUNT\t(\d+)\tPRIVATE\t(\d+)\tINTERNAL\t(\d+)',g);assert m
freeze=json.loads((p/'TARGET_FREEZE.json').read_text());assert h(p/'source/ClockTarget.lean')==freeze['sha256']
fail=[str(x.relative_to(p)) for x in sorted((p/'build').glob('*.json')) if json.loads(x.read_text())['exit_code']!=0]
d={'status':'AUTHOR_COMPILED_EXACT_RECTANGLE_CLOCK_AND_DEGREE_PASS','checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'all_owned':int(m[1]),'private':int(m[2]),'internal_generated':int(m[3]),'modules':rows,'selected_warnings':0,'all_owned_standard_axioms_only':True,'exact_frozen_and_expanded_types':True,'remaining_formal_input':None,'original_freedman_theorem_complete':False,'failure_receipts_preserved':fail,'source_changed_after_accepted_build':False}
(p/'FINAL_VERIFICATION.json').write_text(json.dumps(d,indent=2)+'\n')
files=sorted(x for x in p.rglob('*') if x.is_file() and 'objects' not in x.relative_to(p).parts and '__pycache__' not in x.relative_to(p).parts and x.name not in ['MANIFEST.json','HOST_COMMIT_FILES.txt'])
(p/'MANIFEST.json').write_text(json.dumps({'files':[{'path':str(x.relative_to(p)),'sha256':h(x)} for x in files]},indent=2)+'\n')
files=sorted(files+[p/'MANIFEST.json',p/'HOST_COMMIT_FILES.txt']);cd=p.parents[2]
(p/'HOST_COMMIT_FILES.txt').write_text('\n'.join(str(x.relative_to(cd)) for x in files)+'\n')
print(json.dumps({'ALL':d['all_owned'],'private':d['private'],'generated':d['internal_generated'],'files':len(files),'failures':fail}))
