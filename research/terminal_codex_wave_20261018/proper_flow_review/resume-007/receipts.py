"""Exact receipt/source/physical-object inventory, without any promotion.

Pending authors/development objects never enter this accepted inventory.
The already accepted local-ambient closure supplies the transitive old
research receipts; their hashes and selections remain visible in its freeze.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
BASE = ROOT/'research/parallel_codex/edwards_kirby_finite_gluing/integration-image-reparam'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
load = lambda p: json.loads(Path(p).read_text())
def save(n,d):
    (HERE/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
def absolute(s, directory=ROOT):
    p = Path(s)
    return p if p.is_absolute() else directory/p
def artifact_path(s, directory):
    p = Path(s)
    if p.is_absolute():
        return p
    if p.parts[0] in ['research','stable435','toolchains']:
        return ROOT/p
    return directory/p

PACKS = [
 ('local_ambient3', 'research/parallel_codex/edwards_kirby_local_ambient_extension/independent-review'),
 ('restriction_recenter3', 'research/parallel_codex/ambient_restriction_and_recenter_review'),
 ('time_cover3', 'research/parallel_codex/lashof_time_cover/independent-review'),
 ('finite_pasting1', 'research/parallel_codex/lashof_local_to_parametric/independent-review'),
 ('source_reparam1', 'research/terminal_codex_wave_20261018/proper_flow_review/resume-005'),
 ('compact_image1', 'research/parallel_codex/compact_isotopy_image/independent-review'),
 ('finite_deformation2', 'research/parallel_codex/edwards_kirby_finite_deformation/independent-review'),
 ('normalization1', 'research/parallel_codex/lashof_parametric_normalization/independent-review'),
 ('handle_contract', 'research/parallel_codex/lashof_handle_contract_independent'),
 ('path_cube4', 'research/parallel_codex/lashof_path_cube_adapter_review'),
 ('uniform_local_time1', 'research/terminal_codex_wave_20261018/periodic_lift/resume-015'),
 ('theorem_c5', 'research/parallel_codex/lashof_cube_extension/independent-review'),
]

def validated_pack(label, p):
    receipt = p/'root-acceptance.json'
    if not receipt.is_file():
        return dict(label=label, directory=str(p), accepted=False,
                    reason='Exact root-acceptance.json absent'), None
    a = load(receipt)
    assert a['status'].startswith('ROOT_ACCEPTED'), (label,a)
    verify_candidates = [p/'verification.json',p/'evidence/verification.json']
    if a.get('verification_path'):
        verify_candidates.insert(0,absolute(a['verification_path']))
    vhash = a.get('verification_sha256',a.get('integration_verification_sha256'))
    vs = [q for q in dict.fromkeys(verify_candidates) if q.is_file() and sha(q)==vhash]
    assert len(vs)==1, ('exact accepted verification not resolved',label)
    v = vs[0]
    assert sha(p/'REPORT.md') == a['report_sha256'], label
    fhash = a.get('final_freeze_sha256',a.get('freeze_sha256',a.get('final_promotion_freeze_sha256')))
    freezes = [q for q in p.glob('*FREEZE.json') if sha(q)==fhash]
    assert len(freezes)==1, ('exact accepted freeze not resolved',label)
    freeze = freezes[0]
    fd = load(freeze)
    entries = fd.get('files',fd.get('artifacts'))
    assert entries is not None, label
    locked = {}
    for n,item in entries.items():
        q = artifact_path(n,p)
        h = item['sha256'] if isinstance(item,dict) else item
        assert sha(q)==h, ('accepted frozen file changed',label,n)
        locked[str(q)] = h
    for q in [receipt,v,p/'REPORT.md',freeze]:
        locked[str(q)] = sha(q)
    row=dict(label=label,directory=str(p),accepted=True,receipt=str(receipt),
             receipt_sha256=sha(receipt),receipt_data=a,verification=str(v),
             verification_sha256=sha(v),freeze=str(freeze),freeze_sha256=sha(freeze),
             checked_artifacts=len(entries),locked_files=locked)
    return row,locked

def pack_module_pairs(row):
    p = Path(row['directory'])
    # Older accepted gates used two header-file spellings; no search through
    # author prefixes or unrelated development directories is permitted.
    head = next((q for q in [p/'evidence/real-headers.json',p/'evidence/headers.json'] if q.exists()),None)
    actual = p/'evidence/actual-loader.json'
    if not actual.is_file() or head is None:
        return {}
    hh, aa = load(head),load(actual)
    locks = row['locked_files']
    result = {}
    # The pack's full before/after lock is itself frozen by its receipt.
    bh = p/'evidence/hashes-before.json'
    before = load(bh) if bh.is_file() else {}
    ah = p/'evidence/hashes-after.json'
    if ah.is_file():
        assert before==load(ah), ('old gate before/after differs',row['label'])
    for n,d in aa.items():
        if n not in hh:
            continue
        s = hh[n]
        s = s.get('source',s.get('path')) if isinstance(s,dict) else s
        src = absolute(s)
        obj = (absolute(d) if isinstance(d,str) else
               absolute(d.get('resolved_path',d.get('physical_object',d.get('resolved',d.get('object',d.get('selected_path')))))))
        obj = obj.resolve()
        sh = before.get(str(src),before.get(str(src.relative_to(ROOT))))
        oh = (d.get('sha256',d.get('object_sha256')) if isinstance(d,dict) else None)
        oh = oh or before.get(str(obj),before.get(str(obj.relative_to(ROOT))))
        sh = sh or locks.get(str(src))
        oh = oh or locks.get(str(obj))
        assert sh and oh, ('accepted source/object hash absent',row['label'],n)
        result[n] = dict(source=str(src),source_sha256=sh,object=str(obj),object_sha256=oh,
                         receipt=row['receipt'],pack=row['label'],verification=row['verification'])
    return result

def main():
    research=load(HERE/'research-closure.json')
    original=load(HERE/'original-recursive-headers.json')
    receipts=[]; matched={}; all_pairs={}; all_locks={}
    for label,directory in PACKS:
        row,locks=validated_pack(label,ROOT/directory)
        receipts.append(row)
        if not row['accepted']:
            continue
        all_locks.update(locks)
        pairs=pack_module_pairs(row)
        for n,d in pairs.items():
            all_pairs.setdefault(n,[]).append(d)
            if n not in research:
                continue
            want=ROOT/research[n]['source']
            assert Path(d['source'])==want and d['source_sha256']==research[n]['sha256'], ('peer source differs',n,label)
            assert sha(want)==d['source_sha256'] and sha(d['object'])==d['object_sha256'], ('peer bytes changed',n,label)
            # Preserve the first physically selected accepted peer, while
            # recording any equal-byte alternative from a newer receipt.
            if n in matched:
                assert matched[n]['object_sha256']==d['object_sha256'], ('accepted peers disagree on object bytes',n)
                matched[n]['also_matched_receipts'].append(row['receipt'])
            else:
                matched[n]=dict(d,also_matched_receipts=[])
    # Exact accepted canonical/native closure plus seven reference modules
    # accepted through the actual local-ambient/finite-deformation old chain.
    bc=load(BASE/'native-native-cache-reuse.json')
    bsrc=load(BASE/'native-source-headers.json')
    bloader=load(BASE/'native-loader.json')
    bbefore=load(BASE/'native-hashes-after.json')
    bbefore.update(load(BASE/'default-native-new-object-hashes.json'))
    native={}; extra={}
    for n,h in original.items():
        if n in research:
            continue
        src=ROOT/h['source']
        if n in bc:
            d=bc[n]
            assert Path(d['source'])==src and d['source_sha256']==h['sha256']
            obj=Path(d['object']).resolve()
            pair=dict(source=str(src),source_sha256=h['sha256'],object=str(obj),
                object_sha256=d['sha256'],receipt=str(BASE/'root-acceptance.json'),pack='canonical779')
        elif n in bloader:
            # The two latest promoted baseline modules were fresh targets of
            # its native gate and therefore are absent from its cache table.
            obj=Path(bloader[n]).resolve()
            assert Path(bsrc[n])==src
            pair=dict(source=str(src),source_sha256=h['sha256'],object=str(obj),
                object_sha256=bbefore[str(obj)],receipt=str(BASE/'root-acceptance.json'),pack='canonical779')
        else:
            opts=[x for x in all_pairs.get(n,[]) if Path(x['source'])==src and x['source_sha256']==h['sha256']]
            assert opts, ('native prerequisite lacks accepted provenance',n)
            pair=opts[0]
            extra[n]=pair
        assert not src.is_relative_to(ROOT/'research')
        assert sha(src)==pair['source_sha256'] and sha(pair['object'])==pair['object_sha256'], ('native bytes differ',n)
        native[n]=pair
    pending=sorted(set(research)-set(matched))
    save('receipt-inventory.json',dict(recorded_utc=datetime.now(timezone.utc).isoformat(),
        packs=receipts,root_receipts_complete=not any(not r['accepted'] for r in receipts),
        accepted_candidate_source_count=len(matched),pending_candidate_modules=pending,
        all_candidate_sources_matched=not pending,canonical_writes=False))
    save('accepted-source-object-provenance.json',matched)
    save('native-input-provenance.json',native)
    save('additional-accepted-reference-inputs.json',extra)
    save('accepted-receipt-artifact-locks.json',all_locks)
    print(json.dumps(dict(accepted_source_object_pairs=len(matched),pending=pending,
       accepted_native_pairs=len(native),additional_accepted_reference_modules=sorted(extra),
       pending_receipts=[r['label'] for r in receipts if not r['accepted']],canonical_writes=False),indent=2),flush=True)

if __name__=='__main__':
    main()
