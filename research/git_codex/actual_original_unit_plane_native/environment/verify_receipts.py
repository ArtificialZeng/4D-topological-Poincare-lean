#!/usr/bin/env python3
"""Bind existing author receipts, exact raw/literal bytes and actual first providers.
No Lean compiler, subprocess, Git, network or parent write.
"""
import datetime
import hashlib
import json
import pathlib
import re

r = pathlib.Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
read = lambda p: json.loads(pathlib.Path(p).read_text())
config_path = r / 'environment/verification_config.json'
cfg = read(config_path)
ep = r / 'environment/environment.json'
env = read(ep)
parent_path = pathlib.Path(cfg['parent_environment'])
parent = read(parent_path)
parent_copy = r / 'environment/parent_environment.json'
assert sha(ep) == cfg['environment_sha256'] and env['task_id'] == cfg['task']
assert sha(parent_copy) == sha(parent_path) == cfg['parent_environment_sha256']
assert env['parent_environment'] == {'path': str(parent_path), 'sha256': sha(parent_path)}
paths = [pathlib.Path(p) for p in env['LEAN_PATH'].split(':')]
parent_paths = [pathlib.Path(p) for p in parent['LEAN_PATH'].split(':')]
assert paths == [r / 'objects', r / 'source'] + parent_paths
assert env['explicit_after_parent_paths'] == [] and env['entire_parent_preserved']
assert env['absent_module_preflight']
assert env['lean'] == parent['lean'] and sha(env['lean']) == cfg['lean_binary_sha256']
assert env['watchdog'] == parent['watchdog']
assert env['watchdog']['timeout_seconds'] == 240 and env['watchdog']['rss_limit_bytes'] == 8589934592
assert env['explicit_module_aliases'] == parent['explicit_module_aliases']
assert env['compatibility_overlay_sha256'] == parent['compatibility_overlay_sha256']
driver = r / 'environment/build.py'
assert sha(driver) == cfg['driver_sha256'] == 'cc8227c4866850cc34fb638246c831ed4f67434ffff170114c96ed60c1aca557'
diagnostics = r / 'ADMIN_DIAGNOSTICS.md'
assert sha(diagnostics) == cfg['admin_diagnostics_sha256']

def first(module, ps=paths):
    relative = module.replace('.', '/') + '.olean'
    return next(p / relative for p in ps if (p / relative).is_file())

for alias, record in env['explicit_module_aliases'].items():
    assert sha(record['original_object']) == record['sha256'] == sha(first(alias))
    assert first(alias) == first(alias, parent_paths)

def historical_environment(receipt, d, accepted=False):
    snapshot = pathlib.Path(d['environment_snapshot'])
    assert sha(snapshot) == d['environment_sha256'] == d['environment_sha256_after'] == sha(ep)
    assert snapshot.read_bytes() == ep.read_bytes()
    return {'kind': 'EXACT_CURRENT_ENVIRONMENT', 'archive': str(snapshot),
            'archive_sha256': sha(snapshot), 'actual_diff_keys': [],
            'same_actual_LEAN_PATH_guards_aliases': True}

def bind(m,s,o,own=False):
 scope=s.parent.parent if s.parent.name=='source' else s.parent
 candidates=[]
 for rp in (scope/'build').glob(m+'-*.json'):
  d=read(rp)
  if d.get('exit_code')==0 and d.get('source_sha256')==sha(s) and d.get('source_sha256_after',sha(s))==sha(s):
   oh=d.get('olean_sha256') or d.get('object_sha256')
   if oh==sha(o):candidates.append((rp,d,True))
   elif oh is None and not own:candidates.append((rp,d,False))
 if not candidates:return None
 rp,d,exact=max(candidates,key=lambda a:(a[2],a[0].name))
 assert not d.get('watchdog_reason') and not d.get('timed_out')
 snap=pathlib.Path(d.get('source_snapshot',str(rp.with_suffix('.source.lean.txt'))));limits=[]
 if snap.is_file():assert sha(snap)==sha(s)==d.get('source_snapshot_sha256',sha(snap))
 else:limits.append('Historical receipt lacks retained source snapshot; current source matches recorded source digest only.')
 logp=pathlib.Path(d.get('log_path',str(rp.with_suffix('.log'))))
 if not logp.is_file() and rp.with_suffix('.txt').is_file():logp=rp.with_suffix('.txt')
 if not logp.is_file():logp=None
 if logp is None:limits.append('No retained historical compiler log; no warning-free historical claim.')
 elif d.get('log_sha256'):assert sha(logp)==d['log_sha256']
 else:limits.append('Retained adjacent historical log independently pinned; no historical receipt/log digest binding.')
 text=logp.read_text() if logp else '';assert not re.search(r'error:|sorryAx',text)
 warnings=text.count('warning:') if logp else None
 if 'source_sha256_after' not in d:limits.append('No historical post-build source digest; no fresh before/after rebuild claim.')
 if not exact:limits.append('No historical object digest: actual current first object pinned independently, no historical source/object equality claim.')
 if not d.get('wrapper_sha256'):limits.append('No exact historical compiler-driver hash.')
 elif not own:
  driver=scope/'environment/build.py'
  if not(driver.is_file() and sha(driver)==d['wrapper_sha256']):
   ds=d.get('wrapper_snapshot')
   if not(ds and pathlib.Path(ds).is_file() and sha(ds)==d['wrapper_sha256']):limits.append('Historical driver digest retained; matching current or immutable archived driver bytes unavailable.')
 if d.get('environment_snapshot'):assert sha(d['environment_snapshot'])==d['environment_sha256']
 else:limits.append('No immutable historical environment snapshot.')
 hist=None
 if own:
  assert exact and snap.is_file() and logp is not None and warnings==0 and d['raw_exit_code']==0
  assert d['source_sha256']==d['source_sha256_after']==d['source_snapshot_sha256']
  assert sha(d['olean_path'])==sha(o) and o==r/'objects'/(m+'.olean')
  assert d['wrapper_sha256']==sha(r/'environment/build.py')
  assert d['command']==[env['lean'], '-DautoImplicit=false', '-DmaxHeartbeats=8000000', '--root='+str(r/'source'), str(s), '-o', str(o)]
  assert d['cwd']==str(r) and d['module']==m
  assert d['peak_rss_bytes']<env['watchdog']['rss_limit_bytes']
  hist=historical_environment(rp,d,True)
 return {'module':m,'source':str(s),'source_sha256':sha(s),'first_object':str(o),'object_sha256':sha(o),'receipt':str(rp),'receipt_sha256':sha(rp),'source_snapshot':str(snap) if snap.is_file() else None,'source_snapshot_sha256':sha(snap) if snap.is_file() else None,'log':str(logp) if logp else None,'log_sha256':sha(logp) if logp else None,'environment_snapshot':d.get('environment_snapshot'),'historical_environment_sha256':d.get('environment_sha256'),'wrapper_sha256':d.get('wrapper_sha256'),'warnings':warnings,'exact_historical_source_object_digest':exact,'legacy_limits':limits,'owned_historical_environment':hist,'rebuilt_by_this_scope':own}
owned_names = cfg['owned_final_attempts']
assert {p.stem for p in (r / 'source').glob('*.lean')} == set(owned_names)
owned = []
for module, attempt in owned_names.items():
    source = r / 'source' / (module + '.lean')
    obj = first(module)
    assert obj == r / 'objects' / (module + '.olean')
    assert not any((p / source.name).is_file() or (p / obj.name).is_file() for p in parent_paths)
    accepted = bind(module, source, obj, True)
    assert accepted, ('no exact terminal zero-warning own receipt', module)
    assert pathlib.Path(accepted['receipt']).name == f'{module}-{attempt}.json'
    assert source.stat().st_size > 0
    owned.append(accepted)

gate = next(a for a in owned if a['module'] == cfg['gate'])
log = pathlib.Path(gate['log']).read_text()
g = re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3 #\[propext, Classical.choice, Quot.sound\]', log)
assert g, 'Missing exact actual terminal audit result'
assert [int(g[i]) for i in (5, 6, 7)] == [cfg[k] for k in ('expected_suppliers', 'expected_targets', 'expected_literals')]
uses = re.findall(r'^USES (.+)$', log, re.M)
assert len(set(uses)) == len(uses) == int(g[5])
assert cfg['boundary_marker'] in log and cfg['intrinsic_marker'] in log
assert len(re.findall(r'^SUPPLIED ', log, re.M)) == 2 and len(re.findall(r'^LITERAL ', log, re.M)) == 1

for module, raw in cfg['raws'].items():
    bound = next(a for a in owned if a['module'] == module)
    for k in ('source_sha256', 'object_sha256', 'receipt', 'receipt_sha256'):
        assert raw[k] == bound[k], ('Frozen exact raw differs', module, k)

def tokens(s):
    return re.sub(r'\s+', '', re.sub(r'/\-.*?\-/', '', s, flags=re.S))

def definition(s, name):
    rest = s.split('def ' + name, 1)[1]
    return re.split(r'\n(?:def |end Poincare4D\.)', rest, maxsplit=1)[0]

old_scope = parent_path.parent.parent
old = (old_scope / 'source/OriginalExpandedLedgerTarget.lean').read_text()
raw = (r / 'source/OriginalUnitPlaneNativeTarget.lean').read_text()
old_pair = definition(old, 'originalExpandedLedgerPairTarget')
new_pair = definition(raw, 'originalUnitPlaneWithLedgerTarget')
addition = ' ∧ OriginalUnitPlaneData T hT w g'
assert new_pair.strip().endswith(addition)
assert tokens(new_pair.strip()[:-len(addition)]) == tokens(old_pair), 'Exact complete old pair tail was changed'
literal_file = (r / 'source/OriginalUnitPlaneNativeLiteral.lean').read_text()
literal = literal_file.split('def originalUnitPlaneWithLedgerLiteralTarget : Prop :=', 1)[1].split(
    'theorem originalUnitPlaneWithLedger_contract_iff', 1)[0]
main = (r / 'source/OriginalUnitPlaneNativeMain.lean').read_text().split(
    'theorem actual_original_unit_plane_native_literal :', 1)[1].split(
    ':=\n  actual_original_unit_plane_native_with_ledger', 1)[0]
assert tokens(literal) == tokens(main), 'Public literal differs from frozen complete literal'
for name in ('OriginalImmersionWitness', 'OriginalExpandedLedgerReady',
             'NormalizedRealizedWithExpandedLedger', 'protectedExpandedSphereFamilyProperty',
             'fixedSelectedSphereProperty', 'selectedExpandedResidualProperty',
             'OriginalUnitPlaneData', 'selectedUnitPlaneNativeProperty'):
    assert not re.search(r'\b' + name + r'\b', literal), ('Wrapped property in complete literal', name)
assert tokens('originalUnitPlaneWithLedgerTarget ↔ originalUnitPlaneWithLedgerLiteralTarget := Iff.rfl') in tokens(literal_file)

pvp = old_scope / 'VERIFICATION.json'
assert sha(pvp) == cfg['parent_verification_sha256']
pv = read(pvp)
assert pv['environment_sha256'] == sha(parent_path)
assert pv['full_original_only_T_hT_w_producer_proved'] and not pv['original_theorem_complete']
contexts = []
pins = {}

def check_context(vp, role, verify_accepted):
    data = read(vp)
    for a in data.get('accepted', []):
        if verify_accepted:
            source = pathlib.Path(a['source'])
            obj = pathlib.Path(a.get('first_object', a.get('object', '')))
            receipt = pathlib.Path(a['receipt'])
            d = read(receipt)
            assert sha(source) == a['source_sha256'] == d['source_sha256']
            assert sha(obj) == a['object_sha256'] and obj == first(a['module'])
            assert sha(receipt) == a['receipt_sha256']
            if a.get('source_snapshot'):
                assert sha(a['source_snapshot']) == sha(source)
            if a.get('log'):
                assert sha(a['log']) == a['log_sha256']
        pins.setdefault(a['module'], []).append(a)
    for key in ('selected_providers', 'selected_provider_pins'):
        for a in data.get(key, []):
            pins.setdefault(a['module'], []).append(a)
    contexts.append({'role': role, 'verification': str(vp), 'sha256': sha(vp),
                     'status': data['status'], 'accepted_current_bytes_checked': verify_accepted,
                     'inherited_not_independent_rebuild': True})

check_context(pvp, 'whole immediate parent', True)
for context in pv['inherited_context_packets']:
    vp = pathlib.Path(context['verification'])
    assert sha(vp) == context['sha256']
    check_context(vp, 'existing parent context for actual selected provider resolution only', False)

# Actual inherited providers consumed by final producer closure, no extra census.
providers=[];libraries=[];primary=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435')
selected=sorted(set(re.findall(r'^PROVIDER (\S+) ',log,re.M))-set(owned_names))
for m in selected:
 o=first(m)
 if m.startswith(('Mathlib.','DifferentialGeometry.','Poincare4D.')):
  source_root=primary/('formal/.lake/packages/mathlib' if m.startswith('Mathlib.') else 'differential-geometry' if m.startswith('DifferentialGeometry.') else 'formal')
  s=source_root/(m.replace('.','/')+'.lean');assert s.is_file(),('missing actual primary library context source',m)
  libraries.append({'module':m,'current_primary_source':str(s),'source_sha256':sha(s),'actual_first_object':str(o),'object_sha256':sha(o),'limit':'Current primary source and inherited first object pinned independently. No fresh library compilation or historical source/object equivalence claimed.'});continue
 candidates=[]
 for a in pins.get(m,[]):
  q=a.get('source') or a.get('current_source')
  if q:candidates.append(pathlib.Path(q))
 scope=o.resolve().parent.parent;candidates += [scope/'source'/(m+'.lean'),scope/(m+'.lean')]
 row=None
 for s in dict.fromkeys(candidates):
  if s.is_file():
   row=bind(m,s,o)
   if row:break
 if row is None:
  for a in pins.get(m,[]):
   s=a.get('source') or a.get('current_source');oh=a.get('first_object')
   sh=a.get('source_sha256') or a.get('current_source_sha256')
   if s and oh and pathlib.Path(oh)==o and sha(s)==sh and sha(o)==a['object_sha256']:
    row={'module':m,'source':s,'source_sha256':sh,'first_object':str(o),'object_sha256':sha(o),'receipt':None,'warnings':None,'legacy_limits':['Inherited exact current source and first-object pin only; no matching historical source/object receipt and no fresh equivalence claim.',a.get('limit','Parent context boundary preserved.')],'rebuilt_by_this_scope':False};break
 assert row,('no genuine selected first-provider source/receipt/pin',m,str(o))
 row['provider_not_rebuilt_by_this_scope']=True;providers.append(row)
attempts = []
diagnostic_rows = []
for receipt in sorted((r / 'build').glob('*-*.json')):
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*-[0-9]{3,}\.json', receipt.name):
        continue
    d = read(receipt)
    snapshot = pathlib.Path(d['source_snapshot'])
    log_path = pathlib.Path(d['log_path'])
    assert sha(snapshot) == d['source_snapshot_sha256'] == d['source_sha256']
    assert sha(log_path) == d['log_sha256'] and d['wrapper_sha256'] == sha(driver)
    hist = historical_environment(receipt, d)
    current = any(a['receipt'] == str(receipt) for a in owned)
    diagnostic = receipt.name == cfg['diagnostic_name']
    if diagnostic:
        assert not current and d['exit_code'] == 0 and d['raw_exit_code'] == 0
        assert snapshot.stat().st_size == log_path.stat().st_size == 0
        assert d['olean_sha256'] != sha(d['olean_path'])
    row = {'receipt': str(receipt), 'sha256': sha(receipt), 'source_sha256': d['source_sha256'],
           'exit_code': d['exit_code'], 'watchdog_reason': d.get('watchdog_reason'),
           'warnings': log_path.read_text().count('warning:'),
           'source_changed_during_build': d['source_sha256'] != d['source_sha256_after'],
           'historical_environment': hist, 'accepted_current': current, 'diagnostic_nonproof': diagnostic}
    if diagnostic:
        diagnostic_rows.append(row)
    attempts.append(row)

assert len(diagnostic_rows) == 1
for module in owned_names:
    code = (r / 'source' / (module + '.lean')).read_text()
    code = re.sub(r'/\-.*?\-/', '', code, flags=re.S)
    code = re.sub(r'--[^\n]*', '', code)
    code = re.sub(r'#print axioms[^\n]*', '', code)
    code = re.sub(r'"[^"]*"', '', code)
    assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b', code)

v = {
    'status': 'AUTHOR_COMPILED_SOURCE_BOUND_STD3_ORIGINAL_UNIT_PLANE_NATIVE_WITH_COMPLETE_EXPANDED_LEDGER',
    'task': cfg['task'],
    'at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'accepted': owned,
    'owned': int(g[1]), 'private': int(g[2]), 'generated': int(g[3]), 'actual_closure': int(g[4]),
    'suppliers': uses, 'exact_targets': int(g[6]), 'full_literals': int(g[7]),
    'standard_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
    'selected_providers': providers, 'selected_library_context_pins': libraries,
    'inherited_context_packets': contexts,
    'parent_environment': str(parent_path),
    'parent_environment_sha256': sha(parent_path),
    'parent_environment_snapshot': str(parent_copy),
    'parent_verification_sha256': sha(pvp),
    'environment_sha256': sha(ep),
    'own_two_plus_entire_parent_only': True, 'authorized_after_paths': [],
    'aliases_unchanged': True, 'watchdog': env['watchdog'], 'max_heartbeats': 8000000,
    'driver_sha256': sha(driver), 'lean_binary_sha256': sha(env['lean']),
    'raw_freeze_commit_root_reported': cfg['raw_freeze_commit_root_reported'],
    'raw_source_commit_root_reported': cfg['raw_source_commit_root_reported'],
    'raw_final_bindings': cfg['raws'],
    'current_source_inverse_checks': {
        'computed_from_current_sources': True,
        'complete_original_expanded_ledger_pair_body_recovered_after_removing_one_new_unit_data_conjunct': True,
        'complete_public_recursive_literal_equals_frozen_literal': True,
        'kernel_Iff_rfl_existing_literal_receipt': cfg['raws']['OriginalUnitPlaneNativeLiteral']['receipt'],
    },
    'admin_diagnostics_sha256': sha(diagnostics),
    'diagnostic_nonproof_attempts': diagnostic_rows,
    'attempts_preserved': attempts,
    'official_compiler_calls': len(attempts),
    'failed_attempts': sum(a['exit_code'] != 0 for a in attempts),
    'guard_hits': sum(bool(a['watchdog_reason']) for a in attempts),
    'historical_warnings': sum(a['warnings'] for a in attempts),
    'full_original_unit_plane_native_with_complete_expanded_ledger_proved': True,
    'whole_library_rebuilt': False, 'independent_review_claimed': False,
    'global_signs_or_prescribed_Whitney_zero_asserted': False,
    'original_theorem_complete': False,
    'Git_operations': False, 'network_or_new_models': False,
    'binder_sha256': sha(__file__), 'verification_config_sha256': sha(config_path),
}
(r / 'VERIFICATION.json').write_text(json.dumps(v, indent=2) + '\n')
print('PASS ACTUAL OWNED SOURCE OBJECT OFFICIAL RECEIPTS SNAPSHOTS RAW LITERAL PROVIDERS PARENT ALIASES')
print('FINAL', len(owned), 'CALLS', v['official_compiler_calls'], 'FAILED', v['failed_attempts'],
      'GUARDS', v['guard_hits'], 'DIAGNOSTIC_NONPROOF', len(diagnostic_rows))
print('VERIFICATION', sha(r / 'VERIFICATION.json'))
