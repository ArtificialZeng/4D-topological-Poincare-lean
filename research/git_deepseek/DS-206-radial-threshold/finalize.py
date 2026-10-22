from pathlib import Path
import hashlib,json,re
from datetime import datetime,timezone
p=Path(__file__).resolve().parent
root=p.parents[2]
sha=lambda x:hashlib.sha256(x.read_bytes()).hexdigest()
mods=['RadialThresholdTarget','RadialThreshold','RadialThresholdConsumers','AuditRadialThreshold']
f=json.loads((p/'TARGET_FREEZE.json').read_text())
assert sha(p/f['source'])==f['sha256'], 'Frozen raw target changed'
rs=[]
for m in mods:
 candidates=[(x,json.loads(x.read_text())) for x in sorted((p/'build').glob(m+'-*.json'))]
 candidates=[(x,r) for x,r in candidates if r['exit_code']==0 and r['source_sha256']==sha(p/(m+'.lean')) and r['source_stable']]
 assert candidates,m+' lacks successful current compile'
 path,r=candidates[-1]
 for name,key in [('log_path','log_sha256'),('olean_path','olean_sha256'),('source_snapshot','source_snapshot_sha256')]: assert sha(Path(r[name]))==r[key]
 assert r['environment_sha256']==sha(p/'environment.json')
 assert not re.search(r"declaration uses ['\"]sorry['\"]|\bsorryAx\b",Path(r['log_path']).read_text())
 rs.append((path,r))
audit=Path(rs[-1][1]['log_path']).read_text()
assert 'UNIQUE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS' in audit
count=int(re.search(r'^COUNT\t([0-9]+)$',audit,re.M).group(1))
v={'task':'DS-206-RADIAL-THRESHOLD-HOMEOMORPH','status':'AUTHOR_COMPILED_STD3_SAFETY','theorem':'Poincare4D.RadialThreshold.radialThresholdTarget_holds','all_owned':count,'formal_original_poincare_complete':False,'human_semantic_review':'NOT_REVIEWED','successful_receipts':[str(x.relative_to(p)) for x,r in rs],'compiled_source_sha256':{m+'.lean':sha(p/(m+'.lean')) for m in mods},'finished_at':datetime.now(timezone.utc).isoformat(),'attribution':'Codex froze target/build harness; DeepSeek proves main and expanded consumer; no duplicate mathematical credit'}
(p/'FINAL_VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
# Exact bounded handoff; scratch/objects are deliberately local, not submitted.
files=sorted(x for x in p.rglob('*') if x.is_file() and not any(y in ('objects','scratch','__pycache__') for y in x.relative_to(p).parts) and x.name!='READY_FOR_COMMIT.json')
assert len(files)+1<=64,(len(files),'reduce administrative manifest without deleting attempts')
manifest={'source_files':{str((p/(m+'.lean')).relative_to(root)):sha(p/(m+'.lean')) for m in mods},'files':[str(x.relative_to(root)) for x in files]+[str((p/'READY_FOR_COMMIT.json').relative_to(root))],'build':rs[-1][1],'next_step':'Root consumes thresholdHomeomorph in separate exact two-radius original signed plumbing comparison; final theorem and Casson standardness remain incomplete.'}
(p/'READY_FOR_COMMIT.json').write_text(json.dumps(manifest,indent=2)+'\n')
print('READY',len(files)+1,'files ALL',count)
