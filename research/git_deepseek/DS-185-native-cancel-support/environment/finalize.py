from pathlib import Path
import json,hashlib
root=Path(__file__).resolve().parent.parent
worktree=root.parents[2]
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
records=[]
for module in ['NativeCancelSupport','NativeCancelSupportTarget','Audit']:
    paths=sorted((root/'build').glob(module+'-*.json'))
    assert paths, 'Missing actual compile receipt: '+module
    receipt=json.loads(paths[-1].read_text())
    source=root/'source'/(module+'.lean')
    assert receipt['exit_code']==0
    assert receipt['source_sha256']==receipt['source_sha256_after']==hashof(source)
    log=Path(receipt['log_path']);assert log.is_absolute() and log.is_relative_to(root)
    assert receipt['log_sha256']==hashof(log) and 'sorry' not in log.read_text().lower()
    records.append((paths[-1],receipt,source,log))
assert (root/'REPORT.md').is_file()
assert set((root/'source').glob('*.lean'))==set(x[2] for x in records), 'List every real compiled source explicitly'
manifest=root/'READY_FOR_COMMIT.json'
assert not manifest.exists(), 'Preserve existing handoff rather than overwrite'
files=[root/'TASK.md',root/'REPORT.md',root/'environment/build.py',root/'environment/environment.json',Path(__file__).resolve()]
for path,receipt,source,log in records:files += [path,source,log]
files += [manifest]
data={'task':'DS-185-NATIVE-CANCEL-SUPPORT','mathematical_author':'DeepSeek (new actual cancellation support annuli and closed conical geometry; reuses DS184 buffers and Codex chart interior)',
      'files':[str(x.relative_to(worktree)) for x in files],
      'source_files':{str(x[2].relative_to(worktree)):hashof(x[2]) for x in records},
      'build':records[0][1], 'audit':records[-1][1],
      'next_step':'Supply exact actual conical support regions and straddling annuli to native cancel field; no cancellation or original theorem claim.'}
manifest.write_text(json.dumps(data,indent=2)+chr(10))
print('Actual main/audit source-bound host manifest ready: '+str(manifest))
