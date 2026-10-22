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
    freeze = json.loads((root/'FROZEN_TARGET.json').read_text())
    target = Path(freeze['source'])
    if not target.is_absolute(): target = root/target
    assert sha(target) == freeze['sha256'], 'Raw frozen Target changed'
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
    ag = next(a for a in accepted if a['module']=='AuditImmersionFrame')
    log = Path(receipts[Path(ag['receipt'])]['log_path']).read_text()
    modules = {m:int(n) for m,n in re.findall(r'^MODULE\t([^\t\n]+)\t(\d+)$',log,re.M)}
    expected = {a['module'] for a in accepted}-{'AuditImmersionFrame','Probe'}
    assert set(modules)==expected, (set(modules),expected)
    count = int(re.search(r'^COUNT\t(\d+)$',log,re.M).group(1))
    assert count == sum(modules.values())
    lines = [l for l in log.splitlines() if l.startswith('AUDIT\t')]
    assert len(lines)==count and not any('sorryAx' in l for l in lines)
    for target_name in ['immersionNormalFrameTarget_holds','frame_vectors_continuous','diskQuotientBasis_apply',
            'compact_immersion_normal_atlas','exact_original_immersed_disk_consumer',
            'original_whitney_filling_with_local_normal_atlas']:
        assert target_name+"' depends on axioms:" in log, target_name
    supplier_pins = json.loads((root/'SUPPLIER_PINS.json').read_text())
    for pin in supplier_pins['pins']:
        for k,h in [('source','source_sha256'),('olean','olean_sha256'),('receipt','receipt_sha256')]:
            assert sha(Path(pin[k])) == pin[h], pin
    # Check every owned import resolves to the accepted current object, in build order.
    accepted_map = {a['module']: a for a in accepted}
    for a in accepted:
        rp = receipts[Path(a['receipt'])]
        for dep in re.findall(r'^import (\w+)$',Path(a['source']).read_text(),re.M):
            if dep in accepted_map:
                dr = receipts[Path(accepted_map[dep]['receipt'])]
                assert dr['finished_at'] <= rp['started_at'], (dep,a['module'])
    result.update(status='PASS_CURRENT_SOURCE_KERNEL_STD3_SAFETY_AND_RECEIPT_BINDINGS',finished_at=now(),
        selected_modules=len(accepted),mathematical_modules=len(modules),gate_count=count,
        private_declarations=sum('private=true' in l for l in lines),
        generated_internal_declarations=sum('internal=true' in l for l in lines),
        historical_attempts=len(history),failed_attempts=sum(h['exit_code']!=0 for h in history),
        unstable_input_attempts=sum(not h['in_run_inputs_stable'] for h in history),
        watchdog_failures=sum(bool(h['watchdog_reason']) for h in history),frozen_target_unchanged=True,
        raw_native_immersion_frame='PASS',actual_continuous_tangent_sections='PASS',
        literal_normal_quotient_basis='PASS',compact_normal_atlas='PASS',
        original_continuous_generic_consumer='PASS',original_no_triple_whitney_consumer='PASS',
        warnings=sum(len(re.findall(r'warning:',Path(receipts[Path(a['receipt'])]['log_path']).read_text())) for a in accepted))
    attempt.write_text(json.dumps(result,indent=2)+'\n')
    (root/'VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
    # Preserve and verify the FIRST completed raw checkpoint; never rewrite it.
    cp1 = json.loads((root/'CHECKPOINT01.json').read_text())
    for a in cp1['accepted']:
        for bound in a['immutable'].values():
            assert sha(Path(bound['path'])) == bound['sha256']
        assert accepted_map[a['module']]['source_sha256'] == a['source_sha256']
        assert accepted_map[a['module']]['olean_sha256'] == a['olean_sha256']
    checkpoint = {'task':'CX-CODEX3-ACTUAL-IMMERSION-NORMAL-FRAME',
        'root_contract':'50da156f8d0d54896381a14e4a84c1243c8ab711',
        'checkpoint':'02_actual_finite_normal_atlas_and_original_whitney_consumer',
        'status':'AUTHOR_VERIFIED', 'timestamp':now(), 'compiler_version':result['compiler_version'],
        'frozen_target':{'path':str(root/'FROZEN_TARGET.json'),'sha256':sha(root/'FROZEN_TARGET.json')},
        'gate':ag['receipt'],'gate_sha256':ag['receipt_sha256'],'gate_count':count,
        'owned_modules':modules,'attempt_history':history,'accepted':accepted,
        'supplier_pins':{'path':str(root/'SUPPLIER_PINS.json'),'sha256':sha(root/'SUPPLIER_PINS.json')},
        'first_checkpoint':{'path':str(root/'CHECKPOINT01.json'),'sha256':sha(root/'CHECKPOINT01.json')},
        'residual':['No topology on a full normal quotient bundle or transition cocycle has been built here.',
            'Local frames need not agree on overlaps; no global normal frame is asserted.',
            'A prescribed Whitney boundary framing has not been extended; relative obstruction and boundary twists remain open.',
            'Embedded Whitney disks, Whitney moves, DET and full product/Poincare remain open.']}
    (root/'CHECKPOINT02.json').write_text(json.dumps(checkpoint,indent=2)+'\n')
    files = []
    for p in sorted(root.rglob('*')):
        if p.is_file() and p.name!='MANIFEST.json':
            assert not p.is_symlink(),p
            files.append({'path':str(p.relative_to(root)),'sha256':sha(p),'size':p.stat().st_size})
    manifest={'scope':str(root),'timestamp':now(),'status':'AUTHOR_VERIFIED_NATIVE_IMMERSION_NORMAL_FRAME_AND_ATLAS',
        'checkpoint':'CHECKPOINT02.json','gate':ag['receipt'],'files':files,'self_excluded':True}
    (root/'MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
    print(json.dumps({**result,'manifest_files':len(files),'manifest_sha256':sha(root/'MANIFEST.json')},indent=2))
except Exception:
    result.update(status='FAIL',finished_at=now(),error=traceback.format_exc())
    attempt.write_text(json.dumps(result,indent=2)+'\n')
    raise
