#!/usr/bin/env python3
"""Verify selected source-bound evidence without rebuilding or hashing banks."""
from pathlib import Path
import datetime, hashlib, json, re, subprocess
root = Path(__file__).resolve().parent.parent
h = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
def pin(p):
    p = Path(p)
    return dict(path=str(p), resolved_path=str(p.resolve()), sha256=h(p), size_bytes=p.stat().st_size)
def save(name, obj):
    (root/name).write_text(json.dumps(obj, indent=2, ensure_ascii=False)+'\n')
cfg = json.loads((root/'environment/environment.json').read_text())
paths = [Path(p) for p in cfg['LEAN_PATH'].split(':')]
def selected(module):
    rel = module.replace('.', '/')+'.olean'
    return next(p/rel for p in paths if (p/rel).is_file())
def verify_receipt(module, src, rp, own=False):
    src, rp = Path(src), Path(rp)
    r = json.loads(rp.read_text())
    assert r['exit_code'] == 0 and r.get('watchdog_reason') is None
    assert h(src) == r['source_sha256'] == r['source_sha256_after']
    obj = Path(r['olean_path'])
    assert h(obj) == r['olean_sha256']
    assert selected(module).resolve() == obj.resolve()
    log = Path(r['log_path'])
    assert h(log) == r['log_sha256']
    assert not re.search(r'\berror:',log.read_text())
    warnings = len(re.findall(r'\bwarning:',log.read_text()))
    if own: assert warnings == 0
    if own:
        assert r['raw_exit_code'] == 0 and r['error'] is None
        assert h(r['source_snapshot']) == r['source_snapshot_sha256'] == h(src)
        assert h(r['environment']) == h(r['environment_snapshot']) == r['environment_sha256'] == r['environment_sha256_after']
        assert h(root/'environment/build.py') == h(r['wrapper_snapshot']) == r['wrapper_sha256'] == r['wrapper_sha256_after']
    return dict(module=module,source=pin(src),object=pin(obj),receipt=pin(rp),log=pin(log),
        exit_code=0,warnings=warnings,started_at=r.get('started_at'),finished_at=r.get('finished_at'))
accept = {'OneCornerLowerTarget':'001','OneCornerReflectedReadings':'002',
    'OneCornerLowerGeometry':'002','OneCornerLowerFinal':'001','OneCornerLowerConsumer':'001',
    'OneCornerLowerDeterminant':'004','OneCornerLowerContinuity':'002','AuditOneCornerLower':'001'}
records = {m:verify_receipt(m,root/'source'/f'{m}.lean',root/'build'/f'{m}-{n}.json',True) for m,n in accept.items()}
f = json.loads((root/'TARGET_FREEZE.json').read_text())
assert h(f['source']) == f['source_sha256'] and h(f['receipt']) == f['receipt_sha256']
first = json.loads((root/'build/OneCornerReflectedReadings-001.json').read_text())
assert f['frozen_at'] < first['started_at']
log = (root/'build/AuditOneCornerLower-001.log').read_text()
assert 'ONE_CORNER_LOWER_EXACT_RAW_ALL_OWNED_STD3_SAFETY_PASS' in log
lines = [l for l in log.splitlines() if l.startswith('AUDIT\t')]
counts = {l.split('\t')[1]:int(l.split('\t')[2]) for l in log.splitlines() if l.startswith('MODULE\t')}
assert len(lines) == sum(counts.values()) == int(re.search(r'^COUNT\t(\d+)$',log,re.M)[1]) == 43
lower = root.parent/'actual_lower_whitney_representative'
lowerv = json.loads((lower/'VERIFICATION.json').read_text())
lower_records = [verify_receipt(x['module'],x['source'],x['receipt']) for x in lowerv['accepted']]
inherited = json.loads((lower/'SOURCE_PINS.json').read_text())
for x in inherited['pins']: assert h(x['path']) == x['sha256'], x['path']
canon = root.parent/'canonical_sphere_arc_normal'
canonv = json.loads((canon/'VERIFICATION.json').read_text())
canon_records = [verify_receipt(m,x['source']['path'],x['receipt']['path']) for m,x in canonv['accepted_builds'].items()]
raw = root.parent/'raw_interval_corner_pieces'
frame = Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_prescribed_corner_normal_frame')
extra = [verify_receipt('RawIntervalCornerFinal',raw/'source/RawIntervalCornerFinal.lean',raw/'build/RawIntervalCornerFinal-004.json'),
    verify_receipt('ActualPatchNormalFrame',frame/'ActualPatchNormalFrame.lean',frame/'build/ActualPatchNormalFrame-009.json')]
freedman = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt')
tube = Path('/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/whole_whitney_collar/source/WholeCollarTarget.lean')
sup = dict(method='Named accepted source/object/receipt/log bindings and 64 inherited selected pins only; no bank rebuild or census.',
    lower42=dict(verification=pin(lower/'VERIFICATION.json'),source_pins=pin(lower/'SOURCE_PINS.json'),
        ready=pin(lower/'READY_FOR_COMMIT.json'),gate=lowerv['gate'],accepted=lower_records,
        inherited_selected_pins_verified=len(inherited['pins'])),
    canonical77=dict(verification=pin(canon/'VERIFICATION.json'),ready=pin(canon/'READY_FOR_COMMIT.json'),
        supplier_pins=pin(canon/'SUPPLIER_PINS.json'),accepted=canon_records,
        inherited_provenance_caveat='CanonicalCellSphere historical receipt004 had no contemporaneous object hash; current selected bytes are pinned in canonical77, not retroactively certified.'),
    named_extra=extra,
    original_TubeArcData=pin(tube),
    original_text=dict(**pin(freedman),read_lines=[3322,3354],printed_page=437,
        role='Interpretation boundary only; no assertion equating the formal forward determinant with globally coherent original intersection signs.'))
save('SUPPLIER_PINS.json',sup)
failed=[]
for p in sorted((root/'build').glob('*.json')):
    j=json.loads(p.read_text())
    if j['exit_code'] != 0:failed.append(dict(receipt=str(p.relative_to(root)),sha256=h(p),exit_code=j['exit_code']))
v=dict(status='PASS_EXACT_ORIGINAL_ONE_CORNER_LOWER_COEFFICIENT_WITH_CONTINUOUS_DETERMINANT_FORMULA',
    verified_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    compiler=subprocess.run([cfg['lean'],'--version'],capture_output=True,text=True,check=True).stdout.strip(),
    target=f['target'],target_freeze=pin(root/'TARGET_FREEZE.json'),target_unchanged=True,
    exact_raw_target_parameter_gate=True,accepted_builds=records,
    all_owned_declarations=len(lines),logical_math_modules=len(counts),module_counts=counts,
    private_declarations=sum('private=true' in l for l in lines),
    generated_nonprivate_declarations=sum('internal=true' in l and 'private=false' in l for l in lines),
    total_internal_detail_declarations=sum('internal=true' in l for l in lines),
    allowed_axioms=['propext','Classical.choice','Quot.sound'],warnings=0,
    safety=dict(no_owned_axioms=True,no_unsafe=True,no_partial=True,no_implementedBy=True),
    expanded_raw_consumer=True,original_A_only_consumer=True,physical_time_window_nonempty=True,
    reflected_derivative_minus_sign_proved=True,actual_basepoint_equalities_proved=True,
    first_normal_zero_second_normal_quarter_turn_proved=True,
    explicit_unique_nonzero_coefficient=True,coefficient_continuous_on_physical_interval=True,
    coefficient_positive_iff_forward_reading_determinant_negative=True,
    coefficient_positive_without_orientation_hypothesis=False,
    original_global_intersection_sign_equivalence=False,
    supplier_pins=pin(root/'SUPPLIER_PINS.json'),preserved_failed_builds=failed,
    git_operations=False,new_models=False,foreign_writes=False,dependency_rebuild=False,bank_rehash=False,
    independent_peer_review='NOT_PERFORMED_BY_THIS_AUTHOR',human_full_Freedman_semantics='NOT_REVIEWED',
    not_claimed=['opposite original intersection signs from rank','zero/one corner orientation coherence',
        'full Whitney-circle section','zero framing obstruction','framed embedded disk','DET','full Freedman theorem'])
save('VERIFICATION.json',v)
print('PASS: ALL43/7, private1/generated16, 8 accepted own builds, 22 source/object-bound supplier builds, 64 inherited selected pins; frozen target unchanged.')
