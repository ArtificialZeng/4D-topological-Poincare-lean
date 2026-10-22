#!/usr/bin/env python3
"""Check author receipts and all-owned gate; never rebuild imported libraries."""
from pathlib import Path
import datetime, hashlib, json, re, shutil, subprocess, traceback
root = Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
now = lambda: datetime.datetime.now(datetime.timezone.utc).isoformat()

def copy_bound(src, dst):
    dst.parent.mkdir(parents=True, exist_ok=True)
    if dst.exists():
        assert sha(src) == sha(dst), f'Immutable destination differs: {dst}'
    else:
        shutil.copyfile(src, dst)
    return {'path': str(dst), 'sha256': sha(dst), 'size': dst.stat().st_size}

attempts = [int(p.stem.rsplit('-',1)[1]) for p in (root/'evidence').glob('verification-attempt-*.json')]
attempt = root/'evidence'/f'verification-attempt-{max(attempts,default=0)+1:03d}.json'
result = {'started_at': now(), 'scope': str(root)}
try:
    assert not (root/'MANIFEST.json').exists(), 'Manifest already sealed'
    cfg = json.loads((root/'environment/environment.json').read_text())
    version = subprocess.run([cfg['lean'],'--version'],text=True,capture_output=True,timeout=10)
    assert version.returncode == 0 and 'Lean (version 4.35.0,' in version.stdout
    assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version.stdout
    (root/'evidence/compiler-version.txt').write_text(version.stdout)
    result['compiler_version'] = version.stdout.strip()
    freeze = json.loads((root/'TARGET_FREEZE.json').read_text())
    target = Path(freeze['source'])
    if not target.is_absolute(): target = root/target
    assert sha(target) == freeze['source_sha256'], 'Raw frozen Target changed'
    history = []
    receipts = {}
    for p in sorted((root/'build').glob('*.json')):
        j = json.loads(p.read_text())
        assert sha(Path(j['source_snapshot'])) == j['source_snapshot_sha256'] == j['source_sha256'], p
        assert sha(Path(j['log_path'])) == j['log_sha256'], p
        assert sha(Path(j['environment_snapshot'])) == j['environment_sha256'], p
        assert sha(Path(j['wrapper_snapshot'])) == j['wrapper_sha256'], p
        c = json.loads(Path(j['environment_snapshot']).read_text())
        assert c['lean'] == cfg['lean'] == j['command'][0], p
        assert c['watchdog']['timeout_seconds'] == 240 and c['watchdog']['rss_limit_bytes'] == 5368709120, p
        stable = all(j[k] == j[k+'_after'] for k in ['source_sha256','environment_sha256','wrapper_sha256'])
        history.append({'receipt':str(p),'receipt_sha256':sha(p),'module':j['module'],
            'exit_code':j['exit_code'],'watchdog_reason':j['watchdog_reason'],
            'in_run_inputs_stable':stable,'eligible_for_acceptance':stable and j['exit_code']==0,
            'source_snapshot_sha256':j['source_sha256'],'log_sha256':j['log_sha256']})
        receipts[p] = j
    accepted = []
    for src in sorted((root/'source').glob('*.lean')):
        mod = src.stem
        choices = []
        for rp,r in receipts.items():
            if r['module']==mod and r['exit_code']==0 and r['source_sha256']==sha(src) and \
                all(r[k]==r[k+'_after'] for k in ['source_sha256','environment_sha256','wrapper_sha256']):
                choices.append((rp,r))
        assert choices, f'No passing stable current-source receipt: {src}'
        rp,r = max(choices,key=lambda x:int(x[0].stem.rsplit('-',1)[1]))
        assert sha(Path(r['olean_path'])) == r['olean_sha256'], rp
        assert not r['watchdog_reason'] and r['peak_rss_bytes'] <= cfg['watchdog']['rss_limit_bytes'], rp
        assert '-DmaxHeartbeats=8000000' in r['command'], rp
        dst = root/'evidence/accepted'/rp.stem
        immutable = {}
        for name,f in [('source',src),('receipt',rp),('log',Path(r['log_path'])),('object',Path(r['olean_path'])),
                ('environment',Path(r['environment_snapshot'])),('wrapper',Path(r['wrapper_snapshot']))]:
            immutable[name] = copy_bound(f,dst/f.name)
        accepted.append({'module':mod,'source':str(src),'source_sha256':sha(src),
            'receipt':str(rp),'receipt_sha256':sha(rp),'olean_sha256':r['olean_sha256'],
            'environment_sha256':r['environment_sha256'],'immutable':immutable})
    ag = next(a for a in accepted if a['module']=='AuditMatchedCollar')
    log = Path(receipts[Path(ag['receipt'])]['log_path']).read_text()
    modules = {m:int(n) for m,n in re.findall(r'^MODULE\t([^\t\n]+)\t(\d+)$',log,re.M)}
    expected = {a['module'] for a in accepted}-{'AuditMatchedCollar','Probe'}
    assert set(modules)==expected, (set(modules),expected)
    count = int(re.search(r'^COUNT\t(\d+)$',log,re.M).group(1))
    assert count == sum(modules.values())
    lines = [l for l in log.splitlines() if l.startswith('AUDIT\t')]
    assert len(lines)==count and not any('sorryAx' in l for l in lines)
    for target_name in ['actualMatchedCollarTarget_holds','actualMatchedFillingTarget_holds',
            'wholeWhitneyCollarTarget_holds','wholeWhitneyFillingTarget_holds','original_raw_whole_collar']:
        assert target_name+"' depends on axioms:" in log, target_name
    # Bind the pre-refactor complete checkpoint without changing it.
    checkpoint03 = json.loads((root/'CHECKPOINT03.json').read_text())
    cp3 = Path(checkpoint03['immutable_copy'])
    for a in checkpoint03['accepted']:
        assert sha(cp3/(a['module']+'.lean')) == a['source_sha256']
        assert sha(cp3/(a['module']+'.olean')) == a['olean_sha256']
    result.update(status='PASS_CURRENT_SOURCE_KERNEL_STD3_SAFETY_AND_RECEIPT_BINDINGS',finished_at=now(),
        selected_modules=len(accepted),mathematical_modules=len(modules),gate_count=count,
        private_declarations=sum('private=true' in l for l in lines),
        generated_internal_declarations=sum('internal=true' in l for l in lines),
        historical_attempts=len(history),failed_attempts=sum(h['exit_code']!=0 for h in history),
        unstable_input_attempts=sum(not h['in_run_inputs_stable'] for h in history),
        watchdog_failures=sum(bool(h['watchdog_reason']) for h in history),frozen_target_unchanged=True,
        retained_network_collar='PASS',retained_network_filling='PASS',
        generic_raw_collar='PASS',generic_raw_filling='PASS')
    attempt.write_text(json.dumps(result,indent=2)+'\n')
    (root/'VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
    checkpoint = {'task':'CX-CODEX3-ACTUAL-MATCHED-WHITNEY-COLLAR','checkpoint':'04_original_raw_whole_collar_and_filling',
        'status':'AUTHOR_VERIFIED','timestamp':now(),'compiler_version':result['compiler_version'],
        'frozen_target':{'path':str(root/'TARGET_FREEZE.json'),'sha256':sha(root/'TARGET_FREEZE.json')},
        'accepted':accepted,'gate':ag['receipt'],'gate_sha256':ag['receipt_sha256'],'gate_count':count,
        'owned_modules':modules,'attempt_history':history,
        'residual':['Global relative immersion/analytic smoothing is a separate supplier lane.',
            'Genericity, framed/embedded Whitney disk, Whitney moves and DET remain separate.',
            'Geometric cancellation, proper product and full topological Poincare remain open.']}
    (root/'CHECKPOINT04.json').write_text(json.dumps(checkpoint,indent=2)+'\n')
    files = []
    for p in sorted(root.rglob('*')):
        if p.is_file() and p.name!='MANIFEST.json':
            assert not p.is_symlink(),p
            files.append({'path':str(p.relative_to(root)),'sha256':sha(p),'size':p.stat().st_size})
    manifest={'scope':str(root),'timestamp':now(),'status':'AUTHOR_VERIFIED_ORIGINAL_RAW_WHOLE_COLLAR_AND_FILLING',
        'checkpoint':'CHECKPOINT04.json','gate':ag['receipt'],'files':files,'self_excluded':True}
    (root/'MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
    print(json.dumps({**result,'manifest_files':len(files),'manifest_sha256':sha(root/'MANIFEST.json')},indent=2))
except Exception:
    result.update(status='FAIL',finished_at=now(),error=traceback.format_exc())
    attempt.write_text(json.dumps(result,indent=2)+'\n')
    raise
