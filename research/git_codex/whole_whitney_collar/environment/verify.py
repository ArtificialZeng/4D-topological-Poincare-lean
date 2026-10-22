#!/usr/bin/env python3
"""Bind current author proofs without rebuilding any imported dependency."""
from pathlib import Path
import datetime, hashlib, json, re, shutil, subprocess, traceback

root = Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
now = lambda: datetime.datetime.now(datetime.timezone.utc).isoformat()

def immutable_copy(src, dst):
    dst.parent.mkdir(parents=True, exist_ok=True)
    if dst.exists():
        assert sha(src) == sha(dst), f'Immutable copy differs: {dst}'
    else:
        shutil.copyfile(src, dst)
    return {'path': str(dst), 'sha256': sha(dst), 'size': dst.stat().st_size}

attempts = [int(p.stem.rsplit('-', 1)[1]) for p in (root/'evidence').glob('verification-attempt-*.json')]
attempt = root/'evidence'/f'verification-attempt-{max(attempts,default=0)+1:03d}.json'
result = {'started_at': now(), 'scope': str(root)}
try:
    assert not (root/'MANIFEST.json').exists(), 'Final manifest already sealed'
    cfg = json.loads((root/'environment/environment.json').read_text())
    compiler = subprocess.run([cfg['lean'], '--version'], text=True, capture_output=True, timeout=10)
    assert compiler.returncode == 0, compiler.stderr
    assert 'Lean (version 4.35.0,' in compiler.stdout, compiler.stdout
    assert 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in compiler.stdout, compiler.stdout
    result['compiler_version'] = compiler.stdout.strip()
    (root/'evidence/compiler-version.txt').write_text(compiler.stdout)
    frozen = []
    for name in ['TARGET_FREEZE.json', 'RIBBON_TARGET_FREEZE.json', 'CORNER_TARGET_FREEZE.json']:
        f = root/name
        j = json.loads(f.read_text())
        s = Path(j['source'])
        if not s.is_absolute(): s = root/s
        assert sha(s) == j['source_sha256'], f'Frozen source changed: {s}'
        frozen.append({'freeze': str(f), 'freeze_sha256': sha(f), 'source': str(s), 'source_sha256': sha(s)})
    receipts = sorted((root/'build').glob('*.json'))
    history = []
    for p in receipts:
        j = json.loads(p.read_text())
        assert sha(Path(j['source_snapshot'])) == j['source_snapshot_sha256'] == j['source_sha256'], p
        assert sha(Path(j['log_path'])) == j['log_sha256'], p
        assert sha(Path(j['environment_snapshot'])) == j['environment_sha256'], p
        assert j['command'][0] == cfg['lean'], p
        if j.get('wrapper_snapshot'):
            assert sha(Path(j['wrapper_snapshot'])) == j['wrapper_sha256'], p
            assert j['wrapper_sha256_after'] == j['wrapper_sha256'], p
        history.append({'receipt': str(p), 'receipt_sha256': sha(p), 'module':j['module'],
            'exit_code': j['exit_code'], 'watchdog_reason': j['watchdog_reason'],
            'source_snapshot_sha256': j['source_snapshot_sha256'], 'log_sha256':j['log_sha256']})
    current = []
    source_modules = []
    for src in sorted((root/'source').glob('*.lean')):
        mod = src.stem
        source_modules.append(mod)
        matched = []
        for rp in (root/'build').glob(mod+'-*.json'):
            r = json.loads(rp.read_text())
            if r['exit_code']==0 and r['source_sha256']==sha(src):
                matched.append((rp,r))
        assert matched, f'No current-source passing receipt: {src}'
        rp,r = max(matched,key=lambda a:int(a[0].stem.rsplit('-',1)[1]))
        assert r['source_sha256'] == r['source_sha256_after'], rp
        assert r['environment_sha256'] == sha(root/'environment/environment.json') == r['environment_sha256_after'], rp
        assert r['olean_sha256'] == sha(Path(r['olean_path'])), rp
        assert not r['watchdog_reason'], rp
        assert r['peak_rss_bytes'] <= cfg['watchdog']['rss_limit_bytes'], rp
        assert '-DmaxHeartbeats=8000000' in r['command'], rp
        dst = root/'evidence/accepted'/rp.stem
        copies = {
            'source': immutable_copy(src,dst/src.name),
            'receipt': immutable_copy(rp,dst/rp.name),
            'log': immutable_copy(Path(r['log_path']),dst/Path(r['log_path']).name),
            'object': immutable_copy(Path(r['olean_path']),dst/Path(r['olean_path']).name)}
        current.append({'module': mod, 'source':str(src), 'source_sha256':sha(src),
            'receipt':str(rp), 'receipt_sha256':sha(rp), 'olean_path':r['olean_path'],
            'olean_sha256':r['olean_sha256'], 'immutable':copies})
    gate = root/'build/AuditWholeWhitneyCollar-002.json'
    glog = Path(json.loads(gate.read_text())['log_path']).read_text()
    modules = {m:int(n) for m,n in re.findall(r'^MODULE\t([^\t\n]+)\t(\d+)$',glog,re.M)}
    math_modules = set(source_modules)-{'Probe','AuditWholeWhitneyCollar'}
    assert set(modules)==math_modules, (set(modules),math_modules)
    count = int(re.search(r'^COUNT\t(\d+)$',glog,re.M).group(1))
    assert count == sum(modules.values()) == 278
    audit_lines = [l for l in glog.splitlines() if l.startswith('AUDIT\t')]
    assert len(audit_lines) == count
    assert not any('sorryAx' in l for l in audit_lines)
    result.update(status='PASS_CURRENT_SOURCE_RECEIPT_OBJECT_BINDINGS', finished_at=now(),
        selected_modules=len(current), mathematical_modules=len(modules), gate_count=count,
        private_declarations=sum('private=true' in l for l in audit_lines),
        generated_internal_declarations=sum('internal=true' in l for l in audit_lines),
        historical_attempts=len(history), failed_attempts=sum(h['exit_code']!=0 for h in history),
        watchdog_failures=sum(bool(h['watchdog_reason']) for h in history),
        frozen_targets_unchanged=True, full_collar_target='OPEN',full_filling_target='OPEN')
    attempt.write_text(json.dumps(result,indent=2)+'\n')
    (root/'VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
    cp = {'task':'CX-CODEX3-WHOLE-WHITNEY-COLLAR','checkpoint':'02_actual_overlap_normal_bridges_and_full_map_interpolation',
        'timestamp':now(),'status':'AUTHOR_COMPILED_PARTIAL_CORE_GEOMETRY',
        'compiler_version':result['compiler_version'], 'frozen_targets':frozen,
        'accepted':current,'gate':str(gate),'gate_sha256':sha(gate),'gate_count':count,
        'owned_mathematical_modules':modules,'attempt_history':history,
        'full_targets':{'wholeWhitneyCollarTarget':'OPEN','wholeWhitneyFillingTarget':'OPEN'},
        'proved_source_target':'sourceComparisonTarget',
        'remaining':['G0 weaker raw pair interface','G3b apply actual full-map interpolation at all four actual joins',
            'G4 edge rank, open compact uniform widths, overlap compatibility and one frontier-covering collar',
            'F2 collar insertion separately assigned to CLI4; actual whole collar upstream still absent'],
        'report':str(root/'REPORT.md'),'handoff':str(root/'HANDOFF.md'),'verification':str(root/'VERIFICATION.json')}
    (root/'CHECKPOINT02.json').write_text(json.dumps(cp,indent=2)+'\n')
    files = []
    for p in sorted(root.rglob('*')):
        if p.is_file() and p.name != 'MANIFEST.json':
            assert not p.is_symlink(), p
            files.append({'path':str(p.relative_to(root)),'sha256':sha(p),'size':p.stat().st_size})
    manifest = {'scope':str(root),'timestamp':now(),'status':'PARTIAL_CORE_GEOMETRY',
        'full_collar_proved':False,'full_collar_compatible_filling_proved':False,
        'checkpoint':'CHECKPOINT02.json','gate':'build/AuditWholeWhitneyCollar-002.json',
        'files':files,'self_excluded':True}
    (root/'MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
    print(json.dumps({**result,'manifest_files':len(files),'manifest_sha256':sha(root/'MANIFEST.json')},indent=2))
except Exception:
    result.update(status='FAIL',finished_at=now(),error=traceback.format_exc())
    attempt.write_text(json.dumps(result,indent=2)+'\n')
    raise
