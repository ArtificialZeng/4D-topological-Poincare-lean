#!/usr/bin/env python3
"""Read-only evidence checks; create VERIFICATION.json once, without repairing anything."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, re, subprocess
root = Path(__file__).resolve().parent
if root.name == 'probe':
    root = root.parents[1]
prefix = 'OriginalAccumulatedSphereQtMatchedWindow'
modules = tuple(prefix + n for n in ('Target','Literal','Ambient','Transport','Core','Main','AuditOwned','AuditContract','AuditConsumption','Audit'))
hashof = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(Path(p).read_text())
config = root / 'environment/environment.json'
driver = root / 'environment/build.py'
env = read(config)
initial = read(root / 'dev/probe/initial_manifest.json')
for relative, expected in initial.items():
    assert hashof(root / relative) == expected, ('initial file changed',relative)
assert env['watchdog']['timeout_seconds'] == 240
assert env['watchdog']['rss_limit_bytes'] == 8589934592
paths = tuple(map(Path, env['LEAN_PATH'].split(':')))
assert len(paths) == 1738
lib = Path(env['lean']).parent.parent / 'lib/lean'
def first_object(module):
    package = module.split('.')[0]
    parent = next(p for p in (*paths,lib) if (p/package).is_dir() or (p/(package+'.olean')).is_file())
    obj = parent / (module.replace('.','/')+'.olean')
    assert obj.is_file(),obj
    return obj


aliases={}
for mod in ('SmoothInverse',*env['explicit_module_aliases'],'NativeProtectedPerturbationCompat'):
    obj=first_object(mod)
    record=dict(object=str(obj),sha256=hashof(obj))
    if mod in env['explicit_module_aliases']:
        pin=env['explicit_module_aliases'][mod]
        assert hashof(obj)==pin['sha256'],('explicit alias mismatch',mod)
        original=Path(pin['original_object'])
        if original.exists(): assert hashof(original)==pin['sha256']
        record.update(configured_original=str(original),original_exists=original.exists())
    aliases[mod]=record
assert hashof(env['parent_environment']['path'])==env['parent_environment']['sha256']

def bind_receipt(row):
    assert row['source_sha256'] == row['source_sha256_after'] == row['source_snapshot_sha256'] == hashof(row['source_snapshot'])
    assert row['log_sha256'] == hashof(row['log_path'])
    assert row['environment_sha256'] == row['environment_sha256_after'] == hashof(row['environment_snapshot'])

def bind_success(row,src,obj):
    assert row['exit_code'] == row['raw_exit_code'] == 0
    assert not row['watchdog_reason'] and not row['timed_out']
    assert row['source_sha256'] == hashof(src)
    assert row['olean_sha256'] == hashof(obj) and Path(row['olean_path']) == obj
    assert not re.search(r'\bwarning:|\berror:|sorryAx',Path(row['log_path']).read_text())

attempts=[]; accepted={}; failures={m:0 for m in modules}
for rp in sorted((root/'build').glob('*.json')):
    row=read(rp); mod=row['module']; assert mod in modules
    bind_receipt(row)
    src=root/'source'/(mod+'.lean'); obj=root/'objects'/(mod+'.olean')
    assert row['command'] == [env['lean'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(root/'source'),str(src),'-o',str(obj)]
    assert row['cwd']==str(root) and row['wrapper_sha256']==hashof(driver)
    assert row['environment_sha256']==hashof(config)
    rec=dict(receipt=str(rp),sha256=hashof(rp),**row)
    attempts.append(rec)
    if row['exit_code'] != 0:
        failures[mod]+=1
    elif row['source_sha256']==hashof(src):
        bind_success(row,src,obj)
        assert first_object(mod)==obj
        accepted[mod]=rec
assert set(accepted)==set(modules)
assert all(n<3 for n in failures.values())
probes=[]; probe_failures={}
for rp in sorted((root/'dev/probe').glob('*-*.json')):
    row=read(rp); bind_receipt(row)
    probes.append(dict(receipt=str(rp),sha256=hashof(rp),**row))
    if row['exit_code']!=0: probe_failures[row['module']]=probe_failures.get(row['module'],0)+1
assert all(n<15 for n in probe_failures.values())
for mod in modules[4:]:
    assert any(r['module']==mod and r['exit_code']==0 and r['source_sha256']==hashof(root/'source'/(mod+'.lean')) and r['finished_at'] <= accepted[mod]['started_at'] for r in probes), ('no prior passing probe',mod)
review=read(root/'RAW_REVIEW.json');assert review['status']=='PASS'
for row in review['checks']:
    assert row['source_sha256']==hashof(root/'source'/(row['module']+'.lean'))
    assert row['receipt_sha256']==accepted[row['module']]['sha256']
    assert row['object_sha256']==hashof(root/'objects'/(row['module']+'.olean'))
repo=root.parents[2]
for name in ('Target','Literal'):
    p=root/'source'/(prefix+name+'.lean')
    assert subprocess.check_output(['git','-C',str(repo),'show','38b9cd22b:'+str(p.relative_to(repo))])==p.read_bytes()
log='\n'.join(Path(accepted[m]['log_path']).read_text() for m in modules[6:])
assert 'AUDIT_AGGREGATE_PASS OWNED_CLOSURE CONTRACT SINGLE_CALLS_ORIGINS' in log
match=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3',log)
assert match
counts=dict(zip(('owned','private','generated','closure','suppliers','exact_targets','literals'),map(int,match.groups())))
assert counts['suppliers']==7 and counts['exact_targets']==2 and counts['literals']==1
calls=re.findall(r'^SINGLE_CALL (\S+) (\S+) (\d+) AUX_CLOSURE (\d+)$',log,re.M)
assert len(calls)==7 and all(c[2]=='1' for c in calls)
providers=re.findall(r'^PROVIDER (\S+) (\S+)$',log,re.M)
assert len(providers)==7
bindings=[]
supplier_source_pin='30e51f7e2a75e817610b80fb0c75a573c40b0d66'
integration=repo.parent/'integration'
for mod,name in providers:
    obj=first_object(mod); scope=obj.parent.parent;src=scope/'source'/(mod+'.lean')
    assert src.is_file(),('supplier source missing',src)
    source_commit=None
    if scope!=root:
        source_repo=next(p for p in src.parents if (p/'.git').exists())
        assert subprocess.check_output(['git','-C',str(integration),'show',supplier_source_pin+':'+str(src.relative_to(source_repo))])==src.read_bytes()
        source_commit=supplier_source_pin
    candidates=[]
    for rp in sorted((scope/'build').glob(mod+'-*.json')):
        rr=read(rp)
        if rr.get('exit_code')==0 and rr.get('source_sha256')==hashof(src) and rr.get('olean_sha256')==hashof(obj):
            bind_receipt(rr);bind_success(rr,src,obj);candidates.append((rp,rr))
    assert candidates,('no source-bound receipt',mod)
    rp,rr=candidates[-1]
    bindings.append(dict(module=mod,name=name,source_commit=source_commit,source=str(src),source_sha256=hashof(src),object=str(obj),object_sha256=hashof(obj),receipt=str(rp),receipt_sha256=hashof(rp),environment_sha256=rr['environment_sha256']))
literal=(root/'source'/(prefix+'Literal.lean')).read_text()
main=(root/'source'/(prefix+'Main.lean')).read_text()
body=literal.split('def originalAccumulatedSphereQtMatchedWindowFullLiteralTarget : Prop :=\n',1)[1].split('\ntheorem originalAccumulatedSphereQtMatchedWindow_full_literal_iff',1)[0].rstrip()
consumer=main.split('theorem exact_raw_original_accumulated_sphere_qt_matched_window :\n',1)[1].split(' := by\n  change originalAccumulatedSphereQtMatchedWindowFullLiteralTarget',1)[0].rstrip()
assert body==consumer
for module,suppliers in [('Core',['nativeAccumulatedSphereSafeArcTarget_holds','cumulative_protected_ambient_on_same_arc','originalRelativeLensGeometryTarget_holds','accumulated_terminal_transport_of_protected_detour','nativePipingAccumulatedSuppliedMatchTarget_holds'])]:
    src=(root/'source'/(prefix+module+'.lean')).read_text().split(' := by\n',1)[1]
    for supplier in suppliers:
        assert len(re.findall(r'\b'+re.escape(supplier)+r'\b',src))==1,supplier
out=dict(status='DONE_AUTHOR_COMPILED_SOURCE_BOUND_STD3',task='LEAD-CX-Q1',at=datetime.now(timezone.utc).isoformat(),counts=counts,
  accepted=[accepted[m] for m in modules],official_attempts=attempts,official_failed_builds_per_module=failures,
  official_compiler_calls=len(attempts),official_failed_attempts=sum(failures.values()),
  official_guard_hits=sum(bool(a['watchdog_reason']) for a in attempts),probe_guard_hits=sum(bool(a['watchdog_reason']) for a in probes),
  standard_axioms=['propext','Classical.choice','Quot.sound'],all_owned_and_closure_audited=True,
  probe_attempts=probes,failed_probes_per_module=probe_failures,
  environment=dict(path=str(config),sha256=hashof(config),lean=env['lean'],lean_path_entries=len(paths),watchdog=env['watchdog']),
  first_object_aliases=aliases,parent_environment=env['parent_environment'],
  initial_files_preserved=len(initial),initial_manifest_sha256=hashof(root/'dev/probe/initial_manifest.json'),raw_review=review,
  frozen_raw_commit='38b9cd22b',single_calls=calls,suppliers=bindings,
  same_arc_and_detour_and_window=True,independent_fresh_compile=False,independent_semantic_review='PENDING_LEAD',
  finite_iteration_proved=False,original_theorem_complete=False)
p=root/'VERIFICATION.json'
if p.exists():
    old=read(p);old.pop('at');check=dict(out);check.pop('at');assert old==check,'verification drift'
else:
    p.write_text(json.dumps(out,indent=2,ensure_ascii=False)+'\n')
print(json.dumps(dict(status='PASS',verification_sha256=hashof(p),counts=counts,official_builds=len(attempts),failed_builds=sum(failures.values()),probes=len(probes)),indent=2))
