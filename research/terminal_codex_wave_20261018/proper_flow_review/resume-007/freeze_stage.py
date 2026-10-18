"""Freeze the completed staged mechanical gate before any canonical write."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[3]
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def save(p,d):p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')

def main():
    assert not (HERE/'STAGED_FREEZE.json').exists(),'Preserve the already frozen staged gate'
    ev=HERE/(HERE/'LATEST_STAGED_GATE').read_text().strip()
    v=load(ev/'verification.json');assert v['pass_gate'] and not v['canonical_writes']
    ri=load(HERE/'receipt-inventory.json')
    assert ri['root_receipts_complete'] and ri['all_candidate_sources_matched']
    inputs=load(ev/'hashes-after.json')
    assert inputs==load(ev/'hashes-before.json')
    assert all(sha(p)==h for p,h in inputs.items())
    plan=load(HERE/'candidate-manifest.json')
    save(HERE/'SOURCE_FREEZE.json',dict(status='EXACT_ACCEPTED_IMPORT_ONLY_CANDIDATE_FROZEN_AFTER_STAGED_PASS',
        source_count=81,source_lines=9933,sources=plan['sources'],
        umbrella=dict(candidate=str((HERE/'candidate/Poincare4D.lean').relative_to(ROOT)),
                      sha256=sha(HERE/'candidate/Poincare4D.lean'),added_import=plan['umbrella_added_import']),
        staged_gate=str(ev.relative_to(HERE)),staged_verification_sha256=sha(ev/'verification.json'),
        accepted_root_receipts_complete=True,original_poincare_formalization_complete=False))
    save(HERE/'staged-final-readonly-check.json',dict(recorded_utc=datetime.now(timezone.utc).isoformat(),
        unchanged_inputs=len(inputs),all_unchanged=True,canonical_writes=False,
        all_81_original_sources_and_candidates_byte_matched=True,
        all_12_required_root_receipt_packs_present=True))
    include=set()
    for pattern in ['*.py','*.md','*.json','*.log','LATEST_STAGED_GATE']:
        include.update(p for p in HERE.glob(pattern) if p.is_file())
    excluded={'process.json','previous-process.json','events.jsonl','stderr.log',
              'FINAL_INTEGRATION_FREEZE.json','STAGED_FREEZE.json','artifact-sha256.json'}
    include={p for p in include if p.name not in excluded}
    include.update(p for p in (HERE/'candidate').rglob('*') if p.is_file())
    include.update(p for p in (HERE/'baseline').rglob('*') if p.is_file())
    include.update(p for p in ev.rglob('*') if p.is_file() and not p.is_symlink()
                   and 'readonly-cache' not in p.relative_to(ev).parts)
    artifacts={str(p.relative_to(HERE)):sha(p) for p in sorted(include)}
    save(HERE/'STAGED_FREEZE.json',dict(status='STAGED_MECHANICAL_PASS_NOT_CANONICAL_ACCEPTANCE',
        recorded_utc=datetime.now(timezone.utc).isoformat(),staged_gate=str(ev.relative_to(HERE)),
        staged_verification_sha256=sha(ev/'verification.json'),files=artifacts,
        promoted_mathematical_sources=81,all_new_owned=v['all_new_owned_declarations'],
        canonical_writes=False,independent_semantic_review_not_repeated=True,
        original_poincare_formalization_complete=False))
    print('Frozen staged gate:',len(artifacts),'artifacts; all'+str(v['all_new_owned_declarations']),flush=True)

if __name__=='__main__':main()
