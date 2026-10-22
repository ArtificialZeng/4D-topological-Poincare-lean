#!/usr/bin/env python3
"""Make the exact text/source host handoff inventory; compiled objects stay local."""
from pathlib import Path
import datetime,hashlib,json
root=Path(__file__).resolve().parent.parent
repo=root.parents[2]
verify=json.loads((root/'FINAL_VERIFICATION.json').read_text())
assert verify['status']=='PASS' and verify['all_owned_declarations']==134
for pin in verify['modules']:
 assert hashlib.sha256(Path(pin['source']).read_bytes()).hexdigest()==pin['source_sha256']
 assert hashlib.sha256(Path(pin['object']).read_bytes()).hexdigest()==pin['object_sha256']
assert len(list((root/'source').glob('*.lean')))==14
run_path=root/'RUN_ACCOUNTING.json';run=json.loads(run_path.read_text())
finish=datetime.datetime.now(datetime.timezone.utc)
run['run_finished_utc']=finish.isoformat()
run['elapsed_seconds']=(finish-datetime.datetime.fromisoformat(run['run_start_utc'])).total_seconds()
assert run['elapsed_seconds']<run['budget_seconds']
run_path.write_text(json.dumps(run,indent=2)+'\n')
paths={p.relative_to(root) for p in root.rglob('*') if p.is_file() and p.relative_to(root).parts[0]!='objects'}
paths|={Path('MANIFEST.sha256'),Path('HOST_COMMIT_FILES.txt')}
assert not any('.olean' in str(p) or p.parts[0]=='objects' for p in paths)
(root/'HOST_COMMIT_FILES.txt').write_text(''.join(str((root/p).relative_to(repo))+'\n' for p in sorted(paths)))
entries=[]
for p in sorted(paths-{Path('MANIFEST.sha256')}):
 entries.append(hashlib.sha256((root/p).read_bytes()).hexdigest()+'  '+str(p)+'\n')
(root/'MANIFEST.sha256').write_text(''.join(entries))
for line in (root/'MANIFEST.sha256').read_text().splitlines():
 digest,p=line.split('  ',1)
 assert hashlib.sha256((root/p).read_bytes()).hexdigest()==digest
assert set((root/'HOST_COMMIT_FILES.txt').read_text().splitlines())=={str((root/p).relative_to(repo)) for p in paths}
print('HANDOFF_MANIFEST_PASS',len(paths),'host files; objects local only; elapsed_seconds',round(run['elapsed_seconds'],2))
