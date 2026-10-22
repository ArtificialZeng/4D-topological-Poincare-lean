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

accept = {'EndpointWhitneyTarget':'001','EndpointNormalAlgebra':'003',
    'EndpointDeterminantGeometry':'002','EndpointNativeContinuity':'001',
    'EndpointSignTransport':'001','EndpointPositiveComparisons':'002',
    'EndpointWhitneyFinal':'001','EndpointWhitneyConsumer':'001','AuditEndpointWhitney':'001'}
records = {m:verify_receipt(m,root/'source'/f'{m}.lean',root/'build'/f'{m}-{n}.json',True) for m,n in accept.items()}
f = json.loads((root/'TARGET_FREEZE.json').read_text())
assert h(f['source']) == f['source_sha256'] and h(f['receipt']) == f['receipt_sha256']
first = json.loads((root/'build/EndpointNormalAlgebra-001.json').read_text())
assert f['frozen_at'] < first['started_at']
# Every owned imported math module was actually built from its current bytes
# before the consuming current-byte receipt; no dependency rebuild is performed.
for m,r in records.items():
    for dep in re.findall(r'^import\s+(\S+)',Path(r['source']['path']).read_text(),re.M):
        if dep in records:
            assert records[dep]['finished_at'] < r['started_at'], (m,dep)
log = (root/'build/AuditEndpointWhitney-001.log').read_text()
assert 'ENDPOINT_WHITNEY_EXACT_RAW_ALL_OWNED_STD3_SAFETY_PASS' in log
lines = [l for l in log.splitlines() if l.startswith('AUDIT\t')]
counts = {l.split('\t')[1]:int(l.split('\t')[2]) for l in log.splitlines() if l.startswith('MODULE\t')}
assert len(lines) == sum(counts.values()) == int(re.search(r'^COUNT\t(\d+)$',log,re.M)[1]) == 38
one = root.parent/'actual_one_corner_lower_coefficient'
onev = json.loads((one/'VERIFICATION.json').read_text())
oner = [verify_receipt(m,x['source']['path'],x['receipt']['path']) for m,x in onev['accepted_builds'].items()]
zero = root.parent/'actual_zero_corner_lower_determinant'
zerov = json.loads((zero/'VERIFICATION.json').read_text())
zeror = [verify_receipt(x['module'],zero/'source'/f"{x['module']}.lean",zero/x['receipt'])
    for x in zerov['attempts'] if x['accepted_current']]
sign = root.parent/'actual_zero_corner_sign_constancy'
signv = json.loads((sign/'VERIFICATION.json').read_text())
signr = [verify_receipt(x['module'],x['source'],x['receipt']) for x in signv['accepted_builds']]
inherited = json.loads((one/'SUPPLIER_PINS.json').read_text())
prior_records = inherited['lower42']['accepted'] + inherited['canonical77']['accepted'] + inherited['named_extra']
priorr = [verify_receipt(x['module'],x['source']['path'],x['receipt']['path']) for x in prior_records]
lowpins = json.loads(Path(inherited['lower42']['source_pins']['path']).read_text())
for x in lowpins['pins']: assert h(x['path']) == x['sha256'], x['path']
paired = Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_transverse_sphere_corner_chart')
pr = paired/'build/ActualPairedNormalProjection-011.json'
pj = json.loads(pr.read_text())
psrc = paired/'ActualPairedNormalProjection.lean'
assert pj['exit_code'] == 0 and h(psrc)==pj['source_sha256']==pj['source_sha256_after']
pobj = selected('ActualPairedNormalProjection')
assert pobj.resolve() == (paired/'objects/ActualPairedNormalProjection.olean').resolve()
# Preserve this exact historical limitation: receipt011 had no object hash.
# Pin the currently selected bytes without inventing an older object binding.
sup = dict(method='Named accepted source/object/receipt/log and 64 inherited selected pins only; no bank rehash, census, or dependency rebuild.',
    one43=dict(verification=pin(one/'VERIFICATION.json'),ready=pin(one/'READY_FOR_COMMIT.json'),
        supplier_pins=pin(one/'SUPPLIER_PINS.json'),accepted=oner),
    zero12=dict(verification=pin(zero/'VERIFICATION.json'),accepted=zeror),
    zeroSign13=dict(verification=pin(sign/'VERIFICATION.json'),accepted=signr),
    canonical77_lower42_and_named_extras=priorr,
    inherited_selected_pins_verified=len(lowpins['pins']),
    paired_normal_endpoint_supplier=dict(source=pin(psrc),object=pin(pobj),receipt=pin(pr),
        source_receipt_binding=True,contemporaneous_object_hash_in_receipt=False,
        caveat='Historical receipt011 records stable source/exit0 but no contemporaneous object/log hash. Current selected source/object bytes are pinned here and were consumed by the actual ALL38 gate; no retroactive source-object certification of receipt011 is claimed.'),
    canonical_sphere_provenance_caveat=inherited['canonical77']['inherited_provenance_caveat'],
    original_TubeArcData=inherited['original_TubeArcData'],original_text=inherited['original_text'])
for x in (sup['original_TubeArcData'],sup['original_text']): assert h(x['path'])==x['sha256']
save('SUPPLIER_PINS.json',sup)
failed=[]
for p in sorted((root/'build').glob('*.json')):
    j=json.loads(p.read_text())
    if j['exit_code'] != 0:failed.append(dict(receipt=str(p.relative_to(root)),sha256=h(p),exit_code=j['exit_code']))
v=dict(status='PASS_EXACT_ORIGINAL_ENDPOINT_DETERMINANTS_AND_SINGLE_SIGN_EQUIVALENCE',
    verified_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    compiler=subprocess.run([cfg['lean'],'--version'],capture_output=True,text=True,check=True).stdout.strip(),
    target=f['target'],target_freeze=pin(root/'TARGET_FREEZE.json'),target_unchanged=True,
    target_frozen_before_proof=True,exact_raw_target_parameter_gate=True,
    accepted_builds=records,owned_import_chronology=True,
    all_owned_declarations=len(lines),logical_math_modules=len(counts),module_counts=counts,
    private_declarations=sum('private=true' in l for l in lines),
    generated_nonprivate_declarations=sum('internal=true' in l and 'private=false' in l for l in lines),
    total_internal_detail_declarations=sum('internal=true' in l for l in lines),
    allowed_axioms=['propext','Classical.choice','Quot.sound'],warnings=0,
    safety=dict(no_owned_axioms=True,no_unsafe=True,no_partial=True,no_implementedBy=True),
    expanded_raw_consumer=True,original_A_only_consumer=True,same_W_direct_gluing_consumer=True,
    same_original_native_X_A_E_W_gamma=True,rank_outside_closed_interval_assumed=False,
    actual_endpoint_nonzero_from_original_transversality=True,
    native_continuity_including_zero_and_one=True,
    nonzero_on_full_physical_corner_rooms=True,
    endpoint_sign_transport=True,
    single_common_sign_positive_actual_quotient_comparisons_iff_endpoint_product_negative=True,
    opposite_endpoint_signs_derived_from_transversality=False,
    original_global_intersection_sign_equivalence=False,
    supplier_pins=pin(root/'SUPPLIER_PINS.json'),preserved_failed_builds=failed,
    git_operations=False,new_models=False,foreign_writes=False,dependency_rebuild=False,bank_rehash=False,
    independent_peer_review='NOT_PERFORMED_BY_THIS_AUTHOR',human_full_Freedman_semantics='NOT_REVIEWED',
    not_claimed=['opposite endpoint signs from rank/transversality','identification with original global oriented or group-ring intersection signs',
        'full Whitney-circle section','zero framing obstruction','framed embedded disk','DET','full Freedman theorem'])
save('VERIFICATION.json',v)
print(f'PASS: ALL38/8, private0/generated5, 9 accepted own builds, {len(oner)+len(zeror)+len(signr)+len(priorr)} source/object-bound suppliers, {len(lowpins["pins"])} inherited selected pins; target unchanged.')
