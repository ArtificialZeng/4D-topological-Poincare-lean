"""Correct one provisional live-log hash; preserve the invalid snapshot.

No compiled gate result, source, object, old evidence or verifier is changed.
This correction must be used before any canonical write, and permits only
the exact stdout-log mismatch caused by the freeze writer's final print.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,sys
sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def save(p,d):p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
p=HERE/'STAGED_FREEZE.json';old=load(p)
assert 'provisional_freeze_correction' not in old
bad={n for n,h in old['files'].items() if sha(HERE/n)!=h}
assert bad=={'freeze-stage.log'},bad
assert not (HERE/'promotion.json').exists()
ev=HERE/old['staged_gate'];v=load(ev/'verification.json')
assert v['pass_gate'] and sha(ev/'verification.json')==old['staged_verification_sha256']
inputs=load(ev/'hashes-after.json');assert inputs==load(ev/'hashes-before.json')
assert all(sha(q)==h for q,h in inputs.items())
archive=HERE/'attempts/02-provisional-freeze-live-log'
archive.mkdir(parents=True,exist_ok=False)
snapshot=archive/'STAGED_FREEZE.initial.json';snapshot.write_bytes(p.read_bytes())
correction=dict(recorded_utc=datetime.now(timezone.utc).isoformat(),
    prior_invalid_freeze=str(snapshot.relative_to(HERE)),prior_invalid_freeze_sha256=sha(snapshot),
    mismatch='freeze-stage.log',recorded_hash=old['files']['freeze-stage.log'],
    final_closed_log_sha256=sha(HERE/'freeze-stage.log'),
    reason='Final stdout line was appended after the provisional writer captured its own redirected log.',
    compiled_gate_sources_objects_inputs_and_receipts_unchanged=True,
    unchanged_input_hash_count=len(inputs),canonical_writes=False,
    original_verifier_code_unchanged=True)
save(archive/'CORRECTION.json',correction)
notes=HERE/'HARNESS_NOTES.md'
with notes.open('a') as f:
    f.write('\nThe first provisional STAGED_FREEZE included its own redirected log before\n'
            'the writer appended its final status line. The promotion guard rejected\n'
            'that single hash mismatch before any canonical write. The invalid\n'
            'snapshot is preserved under attempts/02-provisional-freeze-live-log.\n'
            'correct_stage_freeze.py rechecks every compiled-gate input, allows only\n'
            'that precise closed-log mismatch, and binds the corrected log plus this\n'
            'disclosure. No mathematical source/object, compiler or verifier changed.\n')
updated=dict(old)
updated['files']=dict(old['files'])
for q in [HERE/'freeze-stage.log',notes,Path(__file__).resolve(),snapshot,archive/'CORRECTION.json',HERE/'promotion.log']:
    updated['files'][str(q.relative_to(HERE))]=sha(q)
updated['provisional_freeze_correction']=correction
assert all(sha(HERE/n)==h for n,h in updated['files'].items())
save(p,updated)
print('Corrected only provisional metadata after full readonly-input recheck; invalid snapshot preserved.',flush=True)
