"""Promote only the exact accepted and freshly gated Lashof C candidate.

No old mathematical body, reference source, config or frozen evidence is
written. The only existing source permitted to change is the umbrella,
which acquires the single previously recorded import line.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[3]
FORMAL=ROOT/'stable435/formal'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def save(p,d):p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')

def main():
    # Exact receipt and staged proof checks precede every canonical write.
    freeze=load(HERE/'STAGED_FREEZE.json')
    for p,h in freeze['files'].items():assert sha(HERE/p)==h,('staged frozen artifact differs',p)
    ev=HERE/freeze['staged_gate']
    gate=load(ev/'verification.json')
    assert sha(ev/'verification.json')==freeze['staged_verification_sha256']
    assert gate['pass_gate'] and gate['all_new_std3_safety'] and gate['all_inputs_unchanged']
    assert gate['endpoint_no_theorem_input_assumptions'] and not gate['canonical_writes']
    ri=load(HERE/'receipt-inventory.json')
    assert ri['root_receipts_complete'] and ri['all_candidate_sources_matched']
    for row in ri['packs']:
        assert row['accepted'] and sha(row['receipt'])==row['receipt_sha256']
        assert load(row['receipt'])['status'].startswith('ROOT_ACCEPTED')
    for p,h in load(ev/'hashes-after.json').items():assert sha(p)==h,('staged input drift',p)
    old=load(HERE/'baseline/canonical779-source-hashes.json')
    current={str(p.relative_to(ROOT)):sha(p) for p in (FORMAL/'Poincare4D').rglob('*.lean')}
    assert old==current and len(old)==779
    before=load(HERE/'baseline/umbrella-before.lean.json')
    umbrella=ROOT/before['path'];assert sha(umbrella)==before['sha256']
    plan=load(HERE/'candidate-manifest.json')
    assert len(plan['sources'])==81
    records=[]
    for r in plan['sources']:
        source=ROOT/r['candidate'];assert sha(source)==r['candidate_sha256']
        assert sha(ROOT/r['source'])==r['source_sha256']
        dest=FORMAL/Path(*r['module'].split('.')).with_suffix('.lean')
        assert dest.resolve().is_relative_to(FORMAL.resolve()) and not dest.exists()
        records.append(dict(r,destination=str(dest.relative_to(ROOT))))
    proposed=dict(status='EXACT_ACCEPTED_STAGED_CANDIDATE_READY_FOR_PRECISE_PROMOTION',
        sources=records,staged_gate=str(ev.relative_to(HERE)),
        staged_verification_sha256=sha(ev/'verification.json'),
        staged_freeze_sha256=sha(HERE/'STAGED_FREEZE.json'),
        umbrella_added_import=plan['umbrella_added_import'],
        old_canonical_sources=779,new_canonical_sources=860,
        old_canonical_names=18901,new_owned_declarations=gate['all_new_owned_declarations'],
        candidate_canonical_names=gate['candidate_canonical_names'],
        original_poincare_formalization_complete=False)
    if (HERE/'promotion-plan.json').exists():assert load(HERE/'promotion-plan.json')==proposed
    else:save(HERE/'promotion-plan.json',proposed)
    completed=[];number=1
    while (HERE/f'promotion-attempt-{number:03d}.json').exists():number+=1
    record=HERE/f'promotion-attempt-{number:03d}.json'
    try:
        for r in records:
            dest=ROOT/r['destination'];dest.parent.mkdir(parents=True,exist_ok=True)
            with dest.open('xb') as f:f.write((ROOT/r['candidate']).read_bytes())
            assert sha(dest)==r['candidate_sha256'];completed.append(r['destination'])
        # Guard again immediately before the one permitted old-file change.
        assert sha(umbrella)==before['sha256']
        assert (HERE/'candidate/Poincare4D.lean').read_text()==before['text']+plan['umbrella_added_import']+'\n'
        with umbrella.open('ab') as f:f.write((plan['umbrella_added_import']+'\n').encode())
        assert sha(umbrella)==sha(HERE/'candidate/Poincare4D.lean')
    except (OSError,PermissionError) as error:
        result=dict(status='PRECISE_CANONICAL_PROMOTION_WRITE_BLOCKED',
            recorded_utc=datetime.now(timezone.utc).isoformat(),error_type=type(error).__name__,
            error=str(error),completed_new_sources=completed,
            canonical_mathematical_writes_performed=bool(completed),
            old_mathematical_sources_unchanged=all(sha(ROOT/p)==h for p,h in old.items()),
            umbrella_changed=sha(umbrella)!=before['sha256'],
            staged_candidate_complete_and_preserved=True,
            staged_verification_sha256=sha(ev/'verification.json'),
            no_permission_or_security_change_attempted=True)
        save(record,result);print(json.dumps(result,indent=2));raise SystemExit(2)
    assert all(sha(ROOT/p)==h for p,h in old.items())
    inventory={str(p.relative_to(ROOT)):sha(p) for p in (FORMAL/'Poincare4D').rglob('*.lean')}
    assert len(inventory)==860 and inventory=={**old,**{r['destination']:r['candidate_sha256'] for r in records}}
    result=dict(proposed,status='PRECISE_SOURCE_PROMOTION_DONE_PENDING_CANONICAL_LAKE_GATE',
        recorded_utc=datetime.now(timezone.utc).isoformat(),canonical_writes_performed=True,
        umbrella_sha256=sha(umbrella),all_779_old_mathematical_sources_unchanged=True)
    save(HERE/'promotion.json',result);save(record,result)
    print('Promoted exact81 and one umbrella import; canonical Lake gate remains.',flush=True)

if __name__=='__main__':main()
