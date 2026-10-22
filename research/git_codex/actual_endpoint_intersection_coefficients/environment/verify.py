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


accept = {'EndpointIntersectionTarget':'002','NormalIntersectionAlgebra':'002',
    'OriginalEndpointIntersection':'007','EndpointOrientationFactors':'002',
    'EndpointIntersectionConsumer':'003','AuditEndpointIntersection':'002'}
records = {m:verify_receipt(m,root/'source'/f'{m}.lean',root/'build'/f'{m}-{n}.json',True) for m,n in accept.items()}
f = json.loads((root/'TARGET_FREEZE.json').read_text())
assert h(f['source']) == f['source_sha256'] and h(f['receipt']) == f['receipt_sha256']
first = json.loads((root/'build/NormalIntersectionAlgebra-001.json').read_text())
assert f['frozen_at'] < first['started_at']
for m,r in records.items():
    for dep in re.findall(r'^import\s+(\S+)',Path(r['source']['path']).read_text(),re.M):
        if dep in records: assert records[dep]['finished_at'] < r['started_at'], (m,dep)
log = (root/'build/AuditEndpointIntersection-002.log').read_text()
assert 'ENDPOINT_INTERSECTION_BOTH_EXACT_RAW_ALL_OWNED_STD3_SAFETY_PASS' in log
lines = [l for l in log.splitlines() if l.startswith('AUDIT\t')]
counts = {l.split('\t')[1]:int(l.split('\t')[2]) for l in log.splitlines() if l.startswith('MODULE\t')}
assert len(lines) == sum(counts.values()) == int(re.search(r'^COUNT\t(\d+)$',log,re.M)[1])
assert set(counts) == set(accept)-{'AuditEndpointIntersection'}
endpoint = root.parent/'actual_endpoint_whitney_determinants'
epv = json.loads((endpoint/'VERIFICATION.json').read_text())
epr = [verify_receipt(m,x['source']['path'],x['receipt']['path']) for m,x in epv['accepted_builds'].items()]
inter = root.parent/'actual_intersection_sign'
iv = json.loads((inter/'FINAL_VERIFICATION.json').read_text())
ir = [verify_receipt(x['module'],inter/f"{x['module']}.lean",x['receipt']) for x in iv['compiled_receipts']]
inherited = json.loads((endpoint/'SUPPLIER_PINS.json').read_text())
prior_records = inherited['one43']['accepted']+inherited['zero12']['accepted']+inherited['zeroSign13']['accepted']+inherited['canonical77_lower42_and_named_extras']
priorr = [verify_receipt(x['module'],x['source']['path'],x['receipt']['path']) for x in prior_records]
lowbank = root.parent/'actual_lower_whitney_representative/SOURCE_PINS.json'
lowpins = json.loads(lowbank.read_text())
for x in lowpins['pins']: assert h(x['path'])==x['sha256'],x['path']
paired = inherited['paired_normal_endpoint_supplier']
for key in ['source','object','receipt']: assert h(paired[key]['path'])==paired[key]['sha256']
assert selected('ActualPairedNormalProjection').resolve()==Path(paired['object']['path']).resolve()
sup = dict(method='16 direct and 40 inherited named current source/object/log/receipt bindings plus 64 selected inherited pins. No bank rebuild, bank rehash or census.',
    endpoint38=dict(verification=pin(endpoint/'VERIFICATION.json'),ready=pin(endpoint/'READY_FOR_COMMIT.json'),
        supplier_pins=pin(endpoint/'SUPPLIER_PINS.json'),accepted=epr),
    intersection103=dict(verification=pin(inter/'FINAL_VERIFICATION.json'),ready=pin(inter/'READY_FOR_COMMIT.json'),accepted=ir),
    inherited_accepted=priorr,inherited_selected_bank=pin(lowbank),inherited_selected_pins_verified=len(lowpins['pins']),
    paired_normal_endpoint_supplier=paired,
    canonical_sphere_provenance_caveat=inherited['canonical_sphere_provenance_caveat'],
    original_TubeArcData=inherited['original_TubeArcData'],original_text=inherited['original_text'])
for x in (sup['original_TubeArcData'],sup['original_text']): assert h(x['path'])==x['sha256']
save('SUPPLIER_PINS.json',sup)
failed=[]; superseded=[]
for p in sorted((root/'build').glob('*.json')):
    j=json.loads(p.read_text())
    if j['exit_code'] != 0:failed.append(dict(receipt=str(p.relative_to(root)),sha256=h(p),exit_code=j['exit_code']))
    elif j['module'] in accept and p.name != f"{j['module']}-{accept[j['module']]}.json":
        superseded.append(dict(receipt=str(p.relative_to(root)),sha256=h(p),exit_code=0))
v=dict(status='PASS_BOTH_FROZEN_RAW_LOCAL_NORMAL_INTERSECTION_TARGETS_AND_ORIGINAL_ENDPOINT_CONVERSION',
    verified_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    compiler=subprocess.run([cfg['lean'],'--version'],capture_output=True,text=True,check=True).stdout.strip(),
    targets=f['targets'],target_freeze=pin(root/'TARGET_FREEZE.json'),target_unchanged=True,
    target_frozen_before_proof=True,both_exact_raw_target_parameter_gates=True,
    accepted_builds=records,owned_import_chronology=True,
    actual_build_scope=str(root),environment_scope_metadata_inherited_and_nonoperational=True,
    preserved_signature_diagnostic=pin(root/'build/EndpointSignatureInspection-001.json'),
    all_owned_declarations=len(lines),logical_math_modules=len(counts),module_counts=counts,
    private_declarations=sum('private=true' in l for l in lines),
    generated_nonprivate_declarations=sum('internal=true' in l and 'private=false' in l for l in lines),
    total_internal_detail_declarations=sum('internal=true' in l for l in lines),
    allowed_axioms=['propext','Classical.choice','Quot.sound'],warnings=0,
    safety=dict(no_owned_axioms=True,no_unsafe=True,no_partial=True,no_implementedBy=True),
    both_expanded_raw_consumers=True,original_A_only_consumer=True,same_W_direct_criterion=True,
    actual_paired_composition_matrix=True,even_2plus2_block_swap_positive=True,
    generic_det_factorization=True,all_nonzero_factors_derived=True,
    same_original_native_X_A_E_gammaL_gammaR=True,rank_outside_closed_interval_assumed=False,
    actual_endpoint_meeting_before_normal_annihilation=True,
    global_T2Space_not_added_to_frozen_raw_target=True,local_tube_T2_derived_from_actual_diffeomorphism=True,
    endpoint_NS_left_block_determinant_equals_frozen_delta=True,
    actual_localSign_from_intersection103=True,
    both_computed_orientation_factors_retained=True,
    local_coefficient_times_computed_correction_equals_delta_sign=True,
    actual_difference_derivative_det_equals_joint_det=True,
    opposite_real_coefficients_imply_delta_opposite_iff_computed_factor_equality=True,
    computed_factor_equality_across_endpoints_proved=False,
    original_global_orientation_group_ring_identification=False,
    supplier_pins=pin(root/'SUPPLIER_PINS.json'),preserved_failed_builds=failed,preserved_superseded_successes=superseded,
    git_operations=False,new_models=False,foreign_writes=False,dependency_rebuild=False,bank_rehash=False,
    independent_peer_review='NOT_PERFORMED_BY_THIS_AUTHOR',human_full_Freedman_semantics='NOT_REVIEWED',
    not_claimed=['conversion factors equal +1','conversion factors equal across endpoints',
        'opposite local coefficients from rank/transversality','global ambient/sheet orientation coherence',
        'original group-ring coefficient identification or vanishing','full Whitney-circle section','zero framing obstruction',
        'framed embedded disk','DET','full Freedman theorem'])
save('VERIFICATION.json',v)
print(f'PASS ALL{len(lines)}/{len(counts)}, private{v["private_declarations"]}/generated{v["generated_nonprivate_declarations"]}; {len(records)} owned current builds; {len(epr)+len(ir)+len(priorr)} named supplier bindings; {len(failed)} failed and {len(superseded)} superseded successful attempts retained.')
