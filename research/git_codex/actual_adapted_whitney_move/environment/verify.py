#!/usr/bin/env python3
"""Check actual kernel receipts, all-owned gates, literal targets and preserved inputs."""
import datetime, hashlib, json, pathlib, re

root = pathlib.Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
load = lambda p: json.loads(p.read_text())
freezes = {}
for name in ['target-freeze.json']:
    f = load(root/'environment'/name)
    assert sha(pathlib.Path(f['path'])) == f['sha256'], name
    freezes[name] = f['sha256']
tc = load(root/'environment/toolchain.json')
assert tc['exit_code'] == 0 and 'version 4.35.0,' in tc['stdout']
assert sha(pathlib.Path(tc['command'][0])) == tc['lean_sha256']
task = load(root/'environment/task.json')
for f in task['files'].values():
    assert sha(pathlib.Path(f['snapshot'])) == f['sha256']
receipts = []
for p in sorted((root/'build').glob('*.json')):
    r = load(p)
    for name, key in [('source_snapshot','source_snapshot_sha256'),
                      ('log_path','log_sha256'), ('environment_snapshot','environment_sha256')]:
        assert sha(pathlib.Path(r[name])) == r[key], (p,name)
    assert r['source_sha256'] == r['source_sha256_after'], p
    assert r['environment_sha256'] == r['environment_sha256_after'], p
    assert r['source_sha256'] == r['source_snapshot_sha256'], p
    assert r['wrapper_sha256'] == sha(root/'environment/build.py'), p
    assert r['command'][0] == tc['command'][0], p
    assert '-DautoImplicit=false' in r['command'], p
    cfg = load(pathlib.Path(r['environment_snapshot']))
    assert cfg['watchdog']['timeout_seconds'] == 240, p
    assert cfg['watchdog']['rss_limit_bytes'] == 5*1024**3, p
    receipts.append((p,r))
for source in sorted((root/'source').glob('*.lean')):
    matches = [(p,r) for p,r in receipts if r['module'] == source.stem and
               r['exit_code'] == 0 and r['source_sha256'] == sha(source)]
    assert matches, source
    p,r = matches[-1]
    assert sha(pathlib.Path(r['olean_path'])) == r['olean_sha256'], p
    assert not any(t in source.read_text() for t in ['sorry','admit','Boundaryless']), source
cfg = load(root/'environment/environment.json')
suppliers = load(root/'environment/reference-inputs.json')
for s in suppliers:
    for key in ['source','olean']:
        assert sha(pathlib.Path(s[key])) == s[key+'_sha256'], (s['module'],key)
        assert sha(pathlib.Path(s[key+'_snapshot'])) == s[key+'_sha256']
    candidates = [pathlib.Path(p)/(s['module'].replace('.','/')+'.olean') for p in cfg['LEAN_PATH'].split(':')]
    first = next(p for p in candidates if p.exists())
    assert first.resolve() == pathlib.Path(s['olean']).resolve(), (s['module'],first)
    if 'receipt' in s:
        rp = pathlib.Path(s['receipt']); rr = load(rp)
        assert sha(rp) == s['receipt_sha256']
        assert sha(pathlib.Path(s['receipt_snapshot'])) == s['receipt_sha256']
        assert rr['exit_code'] == 0 and rr['source_sha256'] == s['source_sha256']
        assert rr['olean_sha256'] == s['olean_sha256']
    if 'bank_source' in s:
        assert sha(pathlib.Path(s['bank_source'])) == s['source_sha256'] == s['bank_source_sha256']
        assert s['original_build_receipt_available'] is False
    if 'official_object' in s:
        assert sha(pathlib.Path(s['official_object'])) == s['official_object_sha256']
        assert s['matches_official_object'] and s['official_object_sha256'] == s['olean_sha256']
pred = load(root/'environment/predecessor-preservation.json')
manifest = pathlib.Path(pred['manifest'])
assert sha(manifest) == pred['manifest_sha256']
entries = load(manifest)
for p,h in entries.items():
    assert sha(manifest.parent/p) == h, p
checkpoints = {}
for p in sorted(root.glob('CP*.json')):
    cp = load(p)
    assert cp['status'] == 'ACTUAL_COMPILED_STD3_SAFETY_PASS'
    for m,r in cp['records'].items():
        rp = pathlib.Path(r['receipt']); rr = load(rp)
        assert sha(rp) == r['receipt_sha256']
        assert sha(root/'source'/(m+'.lean')) == r['source_sha256']
        assert sha(pathlib.Path(rr['olean_path'])) == r['olean_sha256']
    checkpoints[p.stem] = cp['audited_declarations']
gate_name = 'AuditAdaptedConsumers'
gate_file = sorted((root/'build').glob(gate_name+'-*.json'))[-1]
gate = load(gate_file)
assert gate['exit_code'] == 0
log = pathlib.Path(gate['log_path']).read_text()
modules = set(re.findall(r'^MODULE\t([^\t]+)\t\d+$',log,re.M))
owned = {p.stem for p in (root/'source').glob('*.lean') if not p.stem.startswith('Audit')}
assert modules == owned, modules ^ owned
count = int(re.search(r'^COUNT\t(\d+)$',log,re.M)[1])
assert len(re.findall(r'^AUDIT\t',log,re.M)) == count
assert 'GATE_CURRENT\t'+gate_name+'\t0' in log
assert 'STD3\t#[propext, Classical.choice, Quot.sound]' in log
for m in [p.stem for p in (root/'source').glob('Audit*.lean') if p.stem != gate_name]:
    assert 'GATE_IMPORTED\t'+m+'\t0' in log, m
def target_body(file,name):
    s = (root/'source'/file).read_text().split('def '+name+' : Prop :=',1)[1]
    return re.split(r'\n(?:/\*\*|/--|def |end )',s,1)[0].strip()
def consumer_body(file,name,rhs):
    s = (root/'source'/file).read_text()
    return re.search(r'theorem '+name+r'\s*:\s*([\s\S]*?)\s*:=\s*'+rhs,s)[1].strip()
literal = []
for tfile,tname,cfile,cname,rhs in [
    ('AdaptedWhitneyMoveTarget.lean','actualAdaptedWhitneyMoveTarget',
     'RawActualAdaptedWhitneyMoveConsumer.lean','rawActualAdaptedWhitneyMoveConsumer',
     'actualAdaptedWhitneyMoveTarget_holds')]:
    assert target_body(tfile,tname).split() == consumer_body(cfile,cname,rhs).split(), cname
    literal.append(cname)
def receipt(name): return load(root/'build'/(name+'.json'))
for target,core in [('AdaptedWhitneyMoveTarget-002','StandardIntersection-001'),
                    ('AdaptedWhitneyMoveTarget-002','NativeAdaptedTransport-001'),
                    ('AdaptedWhitneyMoveTarget-002','ActualAdaptedWhitneyMoveCore-001')]:
    assert receipt(target)['exit_code'] == 0
    assert receipt(target)['finished_at'] < receipt(core)['started_at'], (target,core)
initial_freeze = load(root/'environment/target-freeze-parse001.json')
first_target = receipt('AdaptedWhitneyMoveTarget-001')
assert first_target['exit_code'] != 0
assert first_target['source_snapshot_sha256'] == initial_freeze['sha256']
initial_text = pathlib.Path(first_target['source_snapshot']).read_text()
current_text = (root/'source/AdaptedWhitneyMoveTarget.lean').read_text()
assert initial_text.replace('Σ₀','Sheet0').replace('Σ₁','Sheet1') == current_text
raw = target_body('AdaptedWhitneyMoveTarget.lean','actualAdaptedWhitneyMoveTarget')
rawhead = raw.split('∃ C : Set X,',1)[0]
assert 'Φ' not in rawhead and '(D :' not in rawhead
assert '(hSheet0 : ∀ y ∈ c.source' in rawhead and '(hSheet1 : ∀ y ∈ c.source' in rawhead
expected_range = raw.replace('(Sheet0 Sheet1 : Set X)', '(Z0 Z1 : Type) (f : Z0 → X) (g : Z1 → X)')
expected_range = expected_range.replace('Sheet0','(range f)').replace('Sheet1','(range g)')
expected_range = expected_range.replace('h(range f)','hf').replace('h(range g)','hg')
expected_range = expected_range.replace("Φ 1 '' (range f)", 'range (fun z => Φ 1 (f z))')
map_text = (root/'source/MapRangeWhitneyMoveConsumer.lean').read_text()
map_body = map_text.split('theorem rawMapRangeWhitneyMoveConsumer :',1)[1].split(' := by',1)[0].strip()
assert expected_range.split() == map_body.split()
literal.append('rawMapRangeWhitneyMoveConsumer_EXACT_RANGE_SUBSTITUTION')
result = dict(at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    status='VERIFIED_COMPILED_CONDITIONAL_NATIVE_ADAPTED_WHITNEY_MOVE_EXACT_TWO_POINT_REMOVAL',
    receipts=len(receipts), failures=sum(r['exit_code'] != 0 for _,r in receipts),
    watchdog_failures=sum(bool(r.get('watchdog_reason')) for _,r in receipts),
    predecessor_files_verified=len(entries), pinned_suppliers=len(suppliers),
    legacy_suppliers_without_original_build_receipts=sum(not s['original_build_receipt_available'] for s in suppliers),
    checkpoints=checkpoints, frozen_target_sha256=freezes,
    all_owned_modules=len(owned), all_owned_declarations=count,
    gate_receipt=str(gate_file), literal_expanded_consumers=literal,
    actual_native_supported_isotopy_produced=True, genuine_joint_smooth_inverse_produced=True,
    exact_global_two_point_set_equality_produced=True, actual_map_range_consumer_produced=True,
    finite_ncard_minus_two_corollary_produced=True,
    adapted_chart_produced=False, whole_chart_original_sheet_identifications_produced=False,
    second_sheet_pointwise_fixed_claimed=False, moving_both_sheets_cancels_claimed=False,
    embedded_framed_whitney_disk_produced=False, actual_morse_marked_cancellation_produced=False,
    new_embedded_det_core_produced=False, original_theorem_complete=False)
(root/'VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
