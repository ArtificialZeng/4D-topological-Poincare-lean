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
baseline_path = r / 'environment/BASELINE.json'
baseline = read(baseline_path)
assert sha(baseline_path) == cfg['baseline_sha256'] and baseline['task'] == cfg['task']
ep = r / 'environment/environment.json'
env = read(ep)
parent_path = pathlib.Path(baseline['parent_environment'])
parent = read(parent_path)
parent_copy = r / 'environment/parent_environment.json'
assert sha(ep) == baseline['environment_sha256'] and env['task_id'] == cfg['task']
assert sha(parent_copy) == sha(parent_path) == baseline['parent_environment_sha256']
assert env['parent_environment'] == {'path': str(parent_path), 'sha256': sha(parent_path)}
paths = [pathlib.Path(p) for p in env['LEAN_PATH'].split(':')]
parent_paths = [pathlib.Path(p) for p in parent['LEAN_PATH'].split(':')]
suffix = [pathlib.Path(p) for p in baseline['exact_suffix_paths']]
assert len(suffix) == len(set(suffix)) == 4 and not set(suffix).intersection(parent_paths)
assert paths == [r / 'objects', r / 'source'] + parent_paths + suffix
assert env['explicit_after_parent_paths'] == baseline['exact_suffix_paths']
assert env['entire_parent_preserved'] and env['absent_module_preflight']
assert env['lean'] == parent['lean'] and sha(env['lean']) == baseline['lean_binary_sha256']
assert env['watchdog'] == parent['watchdog']
assert env['watchdog']['timeout_seconds'] == 240 and env['watchdog']['rss_limit_bytes'] == 8589934592
assert env['explicit_module_aliases'] == parent['explicit_module_aliases']
assert env['compatibility_overlay_sha256'] == parent['compatibility_overlay_sha256']
driver = r / 'environment/build.py'
assert sha(driver) == baseline['driver_sha256'] == 'cc8227c4866850cc34fb638246c831ed4f67434ffff170114c96ed60c1aca557'

def first_or_none(module, ps=paths, extension='.olean'):
    relative = module.replace('.', '/') + extension
    return next((p / relative for p in ps if (p / relative).is_file()), None)

def first(module, ps=paths):
    resolved = first_or_none(module, ps)
    assert resolved, ('missing actual first object', module)
    return resolved

for alias, record in env['explicit_module_aliases'].items():
    assert sha(record['original_object']) == record['sha256'] == sha(first(alias))
    assert first(alias) == first(alias, parent_paths)

preflight_path = r / 'environment/SUFFIX_PREFLIGHT.json'
assert sha(preflight_path) == baseline['suffix_preflight_sha256']
preflight = read(preflight_path)
assert preflight['after'] == baseline['exact_suffix_paths']
assert preflight['parent_sha256'] == sha(parent_path)
suffix_objects = {o.stem:o for d in suffix[::2] for o in d.glob('*.olean')}
suffix_sources = {s.stem:s for d in suffix[1::2] for s in d.glob('*.lean')}
assert len(suffix_objects) == 11
assert suffix_objects.keys() == suffix_sources.keys() == {a['module'] for a in preflight['absent_modules']}
for row in preflight['absent_modules']:
    module = row['module']
    obj = suffix_objects[module]
    src = suffix_sources[module]
    assert not row['old_object_matches']
    assert not first_or_none(module, parent_paths)
    assert not first_or_none(module, parent_paths, '.lean')
    assert first(module) == obj and sha(obj) == row['new_object_sha256']
    assert first_or_none(module, paths, '.lean') == src and sha(src) == row['new_source_sha256']

shared_imports = {}
for context in baseline['suffix_contexts']:
    donor_env_path = pathlib.Path(context['environment'])
    assert sha(donor_env_path) == context['environment_sha256']
    donor_env = read(donor_env_path)
    donor_paths = [pathlib.Path(p) for p in donor_env['LEAN_PATH'].split(':')]
    scope = pathlib.Path(context['scope'])
    assert donor_paths[:2] == [scope / 'objects', scope / 'source']
    assert donor_env['explicit_module_aliases'] == env['explicit_module_aliases']
    assert donor_env['lean'] == env['lean'] and donor_env['watchdog'] == env['watchdog']
    assert donor_env['compatibility_overlay_sha256'] == env['compatibility_overlay_sha256']
    local_sources = {p.stem:p for p in (scope / 'source').glob('*.lean')}
    for module, p in local_sources.items():
        assert first(module, donor_paths) == first(module)
        assert first_or_none(module, donor_paths, '.lean') == p
    imports = {i for p in local_sources.values()
               for i in re.findall(r'^import ([A-Za-z0-9_.]+)', p.read_text(), re.M)}
    for module in sorted(imports - set(local_sources)):
        actual = first_or_none(module)
        assert actual == first_or_none(module, parent_paths) == first_or_none(module, donor_paths), (
            'shared direct import changed first provider', scope.name, module)
        shared_imports[module] = str(actual) if actual else None

def historical_environment(receipt, d, accepted=False):
    snapshot = pathlib.Path(d['environment_snapshot'])
    assert sha(snapshot) == d['environment_sha256'] == d['environment_sha256_after'] == sha(ep)
    assert snapshot.read_bytes() == ep.read_bytes()
    return {'kind': 'EXACT_CURRENT_ENVIRONMENT', 'archive': str(snapshot),
            'archive_sha256': sha(snapshot), 'actual_diff_keys': [],
            'same_actual_LEAN_PATH_guards_aliases': True}

def count_warnings(text):
    return len(re.findall(r'^(?:.*:\d+:\d+:\s*)?warning:', text, re.M))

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
 warnings=count_warnings(text) if logp else None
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
owned_names = cfg['owned']
assert {p.stem for p in (r / 'source').glob('*.lean')} == set(owned_names)
owned = []
for module in owned_names:
    source = r / 'source' / (module + '.lean')
    obj = first(module)
    assert obj == r / 'objects' / (module + '.olean') and source.stat().st_size > 0
    assert not any((p / source.name).is_file() or (p / obj.name).is_file() for p in paths[2:])
    accepted = bind(module, source, obj, True)
    assert accepted, ('no exact terminal zero-warning own receipt', module)
    owned.append(accepted)

gate = next(a for a in owned if a['module'] == cfg['gate'])
log = pathlib.Path(gate['log']).read_text()
g = re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) SUPPLIERS (\d+) EXACT_TARGETS (\d+) LITERALS (\d+) STD3 #\[propext, Classical.choice, Quot.sound\]', log)
assert g, 'Missing exact actual terminal audit result'
assert [int(g[i]) for i in (6, 7)] == [cfg['expected_targets'], cfg['expected_literals']]
uses = re.findall(r'^USES (.+)$', log, re.M)
assert len(set(uses)) == len(uses) == int(g[5]) == 16
assert 'SAME_ORIGINAL_F_G_FULL_WITNESS_OLD_READY_NORMALIZATION_CAP_MASK_E_PROFILE_Q_AND_UNIT_DATA_RETAINED' in log
assert 'SAME_ORIGINAL_ORIENTATION_MU_BEFORE_PROFILES_SIGMAUNIT_BEFORE_ALL_SMALL_PARAMETERS_AND_POSITIVE_FRAMES_NO_NEW_CENTER_SUCCESS_INPUT_NO_WHITNEY_ZERO_OR_FULL_THEOREM' in log
provider_pairs = {(n.rsplit('.', 1)[-1], m) for m, n in
                  re.findall(r'^PROVIDER (\S+) (\S+)$', log, re.M)}
assert set(cfg['required_actual_providers'].items()).issubset(provider_pairs)
assert len(re.findall(r'^SUPPLIED ', log, re.M)) == cfg['expected_targets']
assert len(re.findall(r'^LITERAL ', log, re.M)) == cfg['expected_literals']

for module, raw in baseline['raws'].items():
    bound = next(a for a in owned if a['module'] == module)
    for k in ('source_sha256', 'object_sha256', 'receipt', 'receipt_sha256'):
        assert raw[k] == bound[k], ('Frozen exact raw differs', module, k)

def tokens(s):
    return re.sub(r'\s+', '', re.sub(r'/\-.*?\-/', '', s, flags=re.S))

def definition(s, name):
    rest = s.split('def ' + name, 1)[1]
    return re.split(r'\n(?:def |open |end Poincare4D\.)', rest, maxsplit=1)[0].strip()

def remove_once(s, old, new=''):
    assert s.count(old) == 1, ('inverse change missing or ambiguous', old)
    return s.replace(old, new, 1)

def check_inverse(new, old, results, name):
    assert tokens(new) == tokens(old), ('old full body did not recover', name)
    results[name] = hashlib.sha256(tokens(old).encode()).hexdigest()

parent_scope = parent_path.parent.parent
old_scope = r.parent / 'actual_original_global_residual_ledger'
old = (old_scope / 'source/OriginalGlobalResidualTarget.lean').read_text()
old_fam = (old_scope / 'source/OriginalGlobalResidualFamilyTarget.lean').read_text()
raw = (r / 'source/OriginalCommonUnitTarget.lean').read_text()
raw_fam = (r / 'source/OriginalCommonUnitFamilyTarget.lean').read_text()
results = {}

unit_marker = ' ∧\n              ∃ sigmaUnit : ℤ, (sigmaUnit=1 ∨ sigmaUnit= -1) ∧\n'
sign_binder = '(∀ (v : ball (0:ℂ) etaSign) (j : cutIndex cap g r),'
selected = definition(raw_fam, 'selectedCommonUnitProperty')
assert selected.count(unit_marker) == 1
selected, added = selected.split(unit_marker, 1)
assert '∀ v : ball (0:ℂ) etaSign,' in added
assert 'NativeMixedSurjectiveOn g (S v.val) {((y0:ℂ),qUnit)}' in added
assert added.rstrip().endswith('hUnitHit u w=sigmaUnit')
selected = remove_once(selected, sign_binder, sign_binder[1:])
assert selected.endswith('hU u w=mu j))')
old_selected = definition(old_fam, 'selectedGlobalResidualProperty')
assert selected[:-1] == old_selected
check_inverse(selected[:-1], old_selected, results, 'old_selected_entire_etaSign_E_residual_signs')

family = remove_once(definition(raw_fam, 'protectedCommonUnitSphereFamilyProperty'),
                     'selectedCommonUnitProperty', 'selectedGlobalResidualProperty')
check_inverse(family, definition(old_fam, 'protectedGlobalResidualSphereFamilyProperty'),
              results, 'old_protected_family_all_profiles_and_mu')

norm = remove_once(definition(raw, 'NormalizedRealizedWithCommonUnitLedger'),
                   'protectedCommonUnitSphereFamilyProperty', 'protectedGlobalResidualSphereFamilyProperty')
check_inverse(norm, definition(old, 'NormalizedRealizedWithGlobalResidualLedger'),
              results, 'old_complete_normalized_Gprime')

ready = remove_once(definition(raw, 'OriginalCommonUnitReady'), 'NormalizedRealizedWithCommonUnitLedger',
                    'NormalizedRealizedWithGlobalResidualLedger')
check_inverse(ready, definition(old, 'OriginalGlobalResidualReady'), results, 'old_complete_Ready')
pair = remove_once(definition(raw, 'originalCommonUnitPairTarget'), 'OriginalCommonUnitReady', 'OriginalGlobalResidualReady')
check_inverse(pair, definition(old, 'originalGlobalResidualPairTarget'), results,
              'old_entire_F_g_witness_orientation_Ready_UnitPair')

literal_file = (r / 'source/OriginalCommonUnitLiteral.lean').read_text()
old_literal_file = (old_scope / 'source/OriginalGlobalResidualLiteral.lean').read_text()
def literal_body(source, label):
    return source.split(f'def original{label}PairLiteralTarget : Prop :=', 1)[1].split(
        f'theorem original{label}Pair_contract_iff', 1)[0]
literal = literal_body(literal_file, 'CommonUnit')
old_literal = literal_body(old_literal_file, 'GlobalResidual')
assert literal.count(unit_marker) == 1
prefix, added_and_tail = literal.split(unit_marker, 1)
prefix = remove_once(prefix, sign_binder, sign_binder[1:])
assert prefix.endswith('hU u w=mu j))')
unit_ends = list(re.finditer(r'hUnitHit\s+u\s+\w+\s*=\s*sigmaUnit\)\)\) ∧', added_and_tail))
assert len(unit_ends) == 1
unit_end = unit_ends[0]
unit_block, suffix_literal = added_and_tail[:unit_end.start()], added_and_tail[unit_end.end():]
assert '∀ v : ball (0:ℂ) etaSign,' in unit_block
assert 'NativeMixedSurjectiveOn g (S v.val)' in unit_block
recovered_literal = prefix + ')) ∧' + suffix_literal
assert recovered_literal == old_literal
check_inverse(recovered_literal, old_literal, results,
              'old_complete_recursive_literal_after_only_new_unit_conjunct_inverse')

main_file = (r / 'source/OriginalCommonUnitMain.lean').read_text()
main = re.split(r'\ntheorem actual_original_common_unit(?:_ledger|_pair)?_literal\s*:', main_file, maxsplit=1)[1]
main_parts = re.split(r':=\s*(?:by\s+exact\s+)?(?:actual_original_common_unit|originalCommonUnitPair_contract_iff)', main, maxsplit=1)
assert len(main_parts) == 2
main_type = main_parts[0]
check_inverse(main_type, literal, results, 'public_full_recursive_literal_equals_frozen')
for name in ('OriginalImmersionWitness', 'OriginalCommonUnitReady', 'NormalizedRealizedWithCommonUnitLedger',
             'protectedCommonUnitSphereFamilyProperty', 'selectedCommonUnitProperty',
             'unitAtMiddleProperty', 'OriginalUnitPlaneData', 'selectedUnitPlaneNativeProperty'):
    assert not re.search(r'\b' + name + r'\b', literal), ('wrapped field in complete literal', name)
assert tokens('originalCommonUnitPairTarget ↔ originalCommonUnitPairLiteralTarget := Iff.rfl') in tokens(literal_file)

pvp = pathlib.Path(baseline['parent_verification'])
assert pvp == parent_scope / 'VERIFICATION.json' and sha(pvp) == baseline['parent_verification_sha256']
pv = read(pvp)
assert pv['environment_sha256'] == sha(parent_path)
assert pv['actual_same_supplied_original_witness_S_p_mixed_transverse_proved']
assert not pv['original_theorem_complete']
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

for context in baseline['suffix_contexts']:
    e = pathlib.Path(context['environment'])
    vp = pathlib.Path(context['verification'])
    assert sha(e) == context['environment_sha256'] and sha(vp) == context['verification_sha256']
    check_context(vp, 'authorized absent suffix context, not automatically a supplier', True)
    assert read(vp)['environment_sha256'] == sha(e)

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
    attempts.append({'receipt': str(receipt), 'sha256': sha(receipt), 'source_sha256': d['source_sha256'],
                     'exit_code': d['exit_code'], 'watchdog_reason': d.get('watchdog_reason'),
                     'warnings': count_warnings(log_path.read_text()),
                     'source_changed_during_build': d['source_sha256'] != d['source_sha256_after'],
                     'historical_environment': hist, 'accepted_current': current})

for module in owned_names:
    code = (r / 'source' / (module + '.lean')).read_text()
    code = re.sub(r'/\-.*?\-/', '', code, flags=re.S)
    code = re.sub(r'--[^\n]*', '', code)
    code = re.sub(r'#print axioms[^\n]*', '', code)
    code = re.sub(r'"[^"]*"', '', code)
    assert not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|implemented_by)\b', code)

inverse = {
    'status': 'EXACT_REMOVAL_OF_ONLY_COMMON_UNIT_CONJUNCT_AND_FULL_RECURSIVE_LITERAL_CHECK',
    'old_body_tokens_sha256': results,
    'old_selected_property_body_exact_bytes_after_inverse': True,
    'old_complete_recursive_literal_body_exact_bytes_after_inverse': True,
    'method': 'Remove only the new common-unit tail and undo its conjunction grouping. Rename strengthened properties to their old originals. Require exact bytes on the recovered entire selected property and recursive literal bodies. Compare the other complete bodies after whitespace and block comment removal.',
    'frozen_kernel_Iff_rfl_receipt': baseline['raws']['OriginalCommonUnitLiteral']['receipt'],
}
v = {
    'status': 'AUTHOR_COMPILED_SOURCE_BOUND_STD3_ORIGINAL_SAME_QUNIT_COMMON_UNIT_LEDGER',
    'task': cfg['task'], 'at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'accepted': owned,
    'owned': int(g[1]), 'private': int(g[2]), 'generated': int(g[3]), 'actual_closure': int(g[4]),
    'suppliers': uses, 'exact_targets': int(g[6]), 'full_literals': int(g[7]),
    'standard_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
    'selected_providers': providers, 'selected_library_context_pins': libraries,
    'inherited_context_packets': contexts,
    'parent_environment': str(parent_path), 'parent_environment_sha256': sha(parent_path),
    'parent_environment_snapshot': str(parent_copy), 'parent_verification_sha256': sha(pvp),
    'environment_sha256': sha(ep), 'own_two_entire_parent_only_approved_suffix': True,
    'authorized_after_paths': baseline['exact_suffix_paths'],
    'absent_suffix_modules_current_first_objects_checked': len(suffix_sources),
    'shared_suffix_direct_import_first_objects': shared_imports,
    'suffix_preflight_sha256': sha(preflight_path),
    'aliases_unchanged': True, 'watchdog': env['watchdog'], 'max_heartbeats': 8000000,
    'driver_sha256': sha(driver), 'lean_binary_sha256': sha(env['lean']),
    'raw_freeze_commit_root_reported': baseline['raw_freeze_commit_root_reported'],
    'raw_source_commit_root_reported': baseline['raw_source_commit_root_reported'],
    'raw_final_bindings': baseline['raws'],
    'baseline_sha256': sha(baseline_path), 'current_source_inverse_checks': inverse,
    'attempts_preserved': attempts, 'official_compiler_calls': len(attempts),
    'failed_attempts': sum(a['exit_code'] != 0 for a in attempts),
    'guard_hits': sum(bool(a['watchdog_reason']) for a in attempts),
    'historical_warnings': sum(a['warnings'] for a in attempts),
    'full_original_only_same_sphere_residual_and_common_unit_ledger_proved': True,
    'same_etaSign_qUnit_sigmaUnit_before_all_parameters_and_frames': True,
    'group_ring_cancellation_or_prescribed_Whitney_zero_asserted': False,
    'whole_library_rebuilt': False, 'independent_review_claimed': False,
    'original_theorem_complete': False, 'Git_operations': False, 'network_or_new_models': False,
    'binder_sha256': sha(__file__), 'verification_config_sha256': sha(config_path),
}
(r / 'VERIFICATION.json').write_text(json.dumps(v, indent=2) + '\n')
print('PASS ACTUAL OWNED SOURCE OBJECT OFFICIAL RECEIPTS SNAPSHOTS FOUR TARGETS FULL LITERAL PROVIDERS PARENT SUFFIX ALIASES')
print('FINAL', len(owned), 'CALLS', v['official_compiler_calls'], 'FAILED', v['failed_attempts'],
      'GUARDS', v['guard_hits'], 'SUFFIX_ABSENT', len(suffix_sources))
print('OLD_BODY_INVERSE', len(results), 'COMPARISONS')
print('VERIFICATION', sha(r / 'VERIFICATION.json'))
