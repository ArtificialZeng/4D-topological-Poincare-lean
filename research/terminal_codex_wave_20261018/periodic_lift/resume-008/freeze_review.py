"""Freeze the completed independent bounded review; never writes outside HERE."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
load = lambda p: json.loads(Path(p).read_text())
rel = lambda p: str(Path(p).relative_to(ROOT))

def save(name, value):
    (HERE / name).write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')

v = load(HERE / 'verification.json')
assert v['pass'] and v['status'] == 'INDEPENDENT_BOUNDED_PASS'
assert v['all_compiled_declaration_count'] == 95 and v['mathematical_declaration_count'] == 89
assert v['actual_header_count'] == 6952 and v['internal_or_private_count'] == 31
assert v['accepted_research_prerequisite_reuse_count'] == 8 and v['accepted_native_object_reuse_count'] == 6940 and v['additional_native_object_reuse_count'] == 0
assert v['reviewer_compiled_helper_declarations'] == 0
assert set(v['axioms']) == {'propext', 'Classical.choice', 'Quot.sound'}
assert load(HERE / 'hashes-before.json') == load(HERE / 'hashes-after.json')
assert load(HERE / 'completion-hashes-before.json') == load(HERE / 'completion-hashes-after.json')
freeze = load(HERE / 'SOURCE_FREEZE.json')
for name, item in freeze['sources'].items():
    assert sha(ROOT / item['source']) == item['sha256']
for label in ['author', 'previous']:
    snapshot = load(HERE / (label + '-before.json'))
    assert load(HERE / (label + '-after.json')) == snapshot
    assert all(sha(ROOT / filename) == expected for filename, expected in snapshot.items())
for filename, expected in freeze['accepted_peer_artifacts'].items():
    assert sha(ROOT / filename) == expected
steering = HERE.parent / 'STEERING.md'
save('STEERING-read-at-handoff.json', dict(path=rel(steering), sha256=sha(steering), text=steering.read_text(), stale_prior_assignment=True, governing_assignment='Latest explicit user message and resume-008/RESUME.md', read_utc=datetime.now(timezone.utc).isoformat()))
sources = {item['source']: item['sha256'] for item in freeze['sources'].values()}
for p in HERE.rglob('*'):
    if p.is_file() and p.suffix in ['.lean', '.py']:
        sources[rel(p)] = sha(p)
save('source-sha256.json', sources)
v.update(review_assignment_complete=True, canonical_integration_performed=False, root_acceptance='Pending root; this packet is an independent bounded PASS only', report='REPORT.md', handoff='HANDOFF.md', source_manifest='source-sha256.json', final_artifact_freeze='FINAL_REVIEW_FREEZE.json', report_scope='Only the proved homology-product, literal signed parallel and actual puncture-excision content', final_steering_read='STEERING-read-at-handoff.json', finished_at=datetime.now(timezone.utc).isoformat())
save('verification.json', v)
progress = load(HERE / 'progress.json')
progress.update(status='complete', complete=True, bounded_result='PASS', model='gpt-6.1-sol', model_reasoning_effort='max', milestone='Independent mathematical review and official435 fresh4/all95 native std3/safety gate complete; exact loader6952, eight accepted research prerequisites,6940 prior native dependencies,no additions; full preservation and final source/artifact freeze complete; root owns acceptance.', all_compiled_declarations=95, mathematical_declarations=89, private_or_generated=31, actual_loader_modules=6952, final_fresh_prefix='objects-fresh2', source_defects=[], tool_only_errors_documented=2, hashes_unchanged=True, original_poincare_theorem_complete=False, final_report='REPORT.md', verification='verification.json', final_freeze='FINAL_REVIEW_FREEZE.json', updated=datetime.now(timezone.utc).isoformat())
save('progress.json', progress)
excluded_names = {'events.jsonl','process.json','previous-process.json','stderr.log','FINAL.txt','FINAL.md','exit.json'}
files = {rel(p): sha(p) for p in sorted(HERE.rglob('*')) if p.is_file() and p.name not in excluded_names and p != HERE / 'FINAL_REVIEW_FREEZE.json' and '__pycache__' not in p.parts}
manifest = dict(status='FINAL_INDEPENDENT_BOUNDED_PASS_FROZEN', reviewer='gpt-6.1-sol', model_reasoning_effort='max', pass_=True, root_acceptance=False, artifact_count=len(files), artifacts=files, target_sources=freeze['sources'], final_target_objects={name:dict(path=rel(Path(v['final_fresh_prefix']) / (name+'.olean')), sha256=v['fresh_object_sha256'][name]) for name in v['fresh_modules']}, prior_author_frozen_manifest=rel(HERE / 'SOURCE_FREEZE.json'), authoritative_fixed_inputs_before=rel(HERE / 'hashes-before.json'), authoritative_fixed_inputs_after=rel(HERE / 'hashes-after.json'), own_completion_inputs_before=rel(HERE / 'completion-hashes-before.json'), own_completion_inputs_after=rel(HERE / 'completion-hashes-after.json'), mutable_root_process_outputs_excluded=sorted(excluded_names), all_private_generated_and_auditor_declarations=95, allowed_axioms=['propext','Classical.choice','Quot.sound'], original_poincare_complete=False, recorded_utc=datetime.now(timezone.utc).isoformat())
save('FINAL_REVIEW_FREEZE.json', manifest)
assert all(sha(ROOT / filename) == expected for filename, expected in files.items())
assert all(sha(ROOT / filename) == expected for filename, expected in sources.items())
print('FINAL FROZEN', len(files), 'owned immutable artifacts; verification SHA256', sha(HERE / 'verification.json'), '; manifest SHA256', sha(HERE / 'FINAL_REVIEW_FREEZE.json'))
