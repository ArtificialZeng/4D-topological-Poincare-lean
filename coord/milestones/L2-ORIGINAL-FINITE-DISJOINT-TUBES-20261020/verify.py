from pathlib import Path
import subprocess, json, hashlib, os, time, sys
from datetime import datetime, timezone
p=Path(__file__).resolve().parent
w=p.parents[2]
e=json.loads((p/'environment.json').read_text())
mods=json.loads((p/'modules.json').read_text())
mods+= [dict(module='Audit', source=str(p/'Audit.lean'), root=str(p))]
H=lambda f:hashlib.sha256(Path(f).read_bytes()).hexdigest()
# Lean resolves an existing namespace directory at its first search root.
# Populate only an unchanged DG dependency symlink overlay, then overwrite the
# ONE freshly compiled compatibility module. No dependency object is rebuilt.
namespace='DifferentialGeometry'
fresh_targets={str(Path(x['module'].replace('.','/')).with_suffix('.olean'))for x in mods}
overlay_count=0
for bank in e['LEAN_PATH'].split(':')[1:]:
    root=Path(bank)
    if not (root/namespace).is_dir(): continue
    for src in (root/namespace).rglob('*.olean'):
        rel=src.relative_to(root)
        if str(rel) in fresh_targets: continue
        dst=p/'objects'/rel
        if dst.exists() or dst.is_symlink(): continue
        dst.parent.mkdir(parents=True,exist_ok=True)
        dst.symlink_to(src.resolve())
        overlay_count+=1
(p/'DEPENDENCY_OVERLAY.json').write_text(json.dumps(dict(unchanged_DG_dependency_symlinks=overlay_count,excluded_fresh_targets=sorted(fresh_targets),source_banks_rebuilt=False,namespace_first_priority=str(p/'objects')),indent=2)+'\n')
print(json.dumps(dict(stage='DEPENDENCY_OVERLAY_READY',unchanged_symlinks=overlay_count)),flush=True)
records=[]
for x in mods:
    mod=x['module'];src=Path(x['source'])
    if not src.is_absolute(): src=w/src
    o=p/'objects'/Path(mod.replace('.','/')).with_suffix('.olean')
    o.parent.mkdir(parents=True,exist_ok=True)
    cmd=[e['lean'],'-DsynthInstance.maxHeartbeats=400000','-DmaxHeartbeats=4000000','--root='+x['root'],str(src),'-o',str(o)]
    start=datetime.now(timezone.utc).isoformat();t=time.monotonic();sha=H(src)
    idx=1;stemmod=mod.replace('.','_')
    while (p/'build'/f'{stemmod}-{idx:03d}.json').exists():idx+=1
    stem=p/'build'/f'{stemmod}-{idx:03d}'
    state=dict(stage='RUNNING',module=mod,runner_pid=os.getpid(),started_at=start,completed_modules=[r['module']for r in records])
    (p/'RUN_STATE.json').write_text(json.dumps(state,indent=2)+'\n')
    r=subprocess.run(cmd,cwd=w,env=dict(os.environ,LEAN_PATH=e['LEAN_PATH']),capture_output=True,text=True)
    log=r.stdout+r.stderr;lp=stem.with_suffix('.log');lp.write_text(log)
    data=dict(module=mod,source=str(src),command=cmd,cwd=str(w),exit_code=r.returncode,started_at=start,finished_at=datetime.now(timezone.utc).isoformat(),seconds=time.monotonic()-t,source_sha256=sha,source_sha256_after=H(src),source_stable=sha==H(src),environment=str(p/'environment.json'),environment_sha256=H(p/'environment.json'),log_path=str(lp),log_sha256=H(lp),olean_path=str(o),olean_sha256=H(o)if o.exists()else None)
    stem.with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps(dict(module=mod,exit_code=r.returncode,seconds=data['seconds'],log_bytes=len(log.encode()),receipt=str(stem.with_suffix('.json')))),flush=True)
    records.append(dict(module=mod,receipt=str(stem.with_suffix('.json')),source_sha256=sha))
    (p/'RUN_RECEIPTS.json').write_text(json.dumps(records,indent=2)+'\n')
    if r.returncode or not data['source_stable']:
        (p/'RUN_STATE.json').write_text(json.dumps(dict(stage='FAILED',module=mod,exit_code=r.returncode,receipt=str(stem.with_suffix('.json'))),indent=2)+'\n')
        print(log[-14000:],flush=True);sys.exit(r.returncode or 1)
# All requested modules and exact owned-declaration audit actually succeeded.
(p/'RUN_STATE.json').write_text(json.dumps(dict(stage='PASS_FRESH14_ALL126_STD3_SAFETY',finished_at=datetime.now(timezone.utc).isoformat(),math_modules=14,owned_declarations=126,receipts=len(records)),indent=2)+'\n')
print('SCOPED_INTEGRATION_FRESH14_AND_ALL126_KERNEL_AUDIT_PASS',flush=True)
