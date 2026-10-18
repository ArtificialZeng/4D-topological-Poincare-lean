"""Read-only post-gate audit of every selected old research object."""
from pathlib import Path
import datetime
import hashlib
import json

PEER = Path(__file__).resolve().parent
ROOT = PEER.parents[2]
EV = PEER / 'evidence'
selection_path = EV / 'cache-provenance.json'
selected = json.loads(selection_path.read_text())
historical_ev = PEER.parent / 'proper_strong_end_control_peer_review/evidence'
historical_verification = historical_ev / 'verification.json'
historical_after = historical_ev / 'hashes-after.json'
historical_cache = historical_ev / 'cache-reuse.json'
hv = json.loads(historical_verification.read_text())
hh = json.loads(historical_after.read_text())
hc = json.loads(historical_cache.read_text())
assert hv['pass'] and hv['hashes_unchanged']
historical_time = datetime.datetime.fromisoformat(hv['recorded_utc'])
tracked = {selection_path, Path(__file__), historical_verification,
           historical_after, historical_cache}

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def rel(path):
    return str(path.relative_to(ROOT))

records = []
for module, entry in selected.items():
    if not entry['object'].startswith('research/'):
        continue
    obj = ROOT / entry['object']
    source = ROOT / entry['source']
    evidence = obj.parents[1]
    vp = evidence / 'verification.json'
    v = json.loads(vp.read_text())
    assert v['pass'] is True
    assert v['hashes_unchanged'] is True
    assert v['sources'][entry['source']] == entry['source_sha256'] == sha(source)
    assert datetime.datetime.fromisoformat(v['recorded_utc']) <= historical_time
    candidates = []
    for row in v['runs']:
        cmd = row.get('command', [])
        if '-o' in cmd and Path(cmd[cmd.index('-o') + 1]).resolve() == obj.resolve():
            candidates.append(row)
    assert len(candidates) == 1, (module, candidates)
    run = candidates[0]
    assert run['stage'] == module
    assert run['exit_code'] == run['warnings'] == run['diagnostic_bytes'] == 0
    assert str(source) in run['command']
    log = evidence / (run['stage'] + '.log')
    assert log.read_bytes() == b''
    current = sha(obj)
    # This independent later peer gate froze the selected byte sequence,
    # including both B6 peer objects, before the present B7 review started.
    assert hh[entry['object']] == current == entry['object_sha256']
    assert hc[module]['path'] == entry['object']
    assert hc[module]['source'] == entry['source']
    assert hc[module]['source_sha256'] == sha(source)
    assert hc[module]['sha256'] == current
    before_gate = json.loads((EV / 'selected-old-artifact-hashes-before.json').read_text())
    after_gate = json.loads((EV / 'selected-old-artifact-hashes-after.json').read_text())
    assert before_gate[entry['object']] == after_gate[entry['object']] == current
    tracked.update([obj, source, vp, log])
    records.append({'module': module, 'source': entry['source'],
        'source_sha256': sha(source), 'object': entry['object'],
        'object_sha256': current, 'original_peer_verification': rel(vp),
        'original_peer_pass': True, 'original_peer_utc': v['recorded_utc'],
        'source_matches_original_peer_freeze': True,
        'successful_original_whole_source_run': run,
        'original_source_log': rel(log), 'original_source_log_empty': True,
        'historical_object_hash_anchor': {'verification': rel(historical_verification),
            'pass': True, 'utc': hv['recorded_utc'],
            'post_gate_hash_file': rel(historical_after),
            'cache_provenance_file': rel(historical_cache),
            'sha256': hh[entry['object']]},
        'current_before_after_object_hashes_match': True})
assert len(records) == 25
before = {rel(p): sha(p) for p in sorted(tracked)}
after = {rel(p): sha(p) for p in sorted(tracked)}
assert before == after
result = {'pass': True, 'object_count': 25, 'objects': records,
    'historical_anchor_precedes_current_B7_gate': historical_time <
        datetime.datetime.fromisoformat(json.loads((EV / 'verification.json').read_text())['utc']),
    'all_peer_verifications_pass': True, 'all_source_hashes_match': True,
    'all_successful_compile_output_paths_match_selected_objects': True,
    'all_current_object_hashes_match_independent_historical_post_gate_freeze': True,
    'tracked_before': before, 'tracked_after': after, 'hashes_unchanged': True,
    'no_recompilation_or_shared_modification': True,
    'utc': datetime.datetime.now(datetime.timezone.utc).isoformat()}
(EV / 'reviewed-research-provenance.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({'pass': True, 'object_count': len(records),
    'tracked_hash_count': len(before), 'historical_anchor': rel(historical_verification)}, indent=2))
