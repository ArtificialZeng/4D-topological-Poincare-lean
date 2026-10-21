#!/usr/bin/env python3
"""Read-only binding of the assigned packets, never a build or library census."""
from pathlib import Path
import hashlib, json, re, datetime

ROOT = Path(__file__).resolve().parent.parent
BASE = Path('/Users/zeng/Lean4D-worktrees')
SPECS = [
 ('codex-desk', 'native_cancel_end_neighborhood', 'AuditNativeCancelEndNeighborhood', 59),
 ('codex-desk', 'native_cancel_chosen_transit', None, None),
 ('codex-desk', 'native_cancel_avoiding_transit', 'AuditAvoidingTransit', None),
 ('codex-desk', 'native_cancel_interior_badset', 'AuditNativeCancelInteriorBadSet', None),
 ('codex-desk', 'native_cancel_end_tube_neighborhood', 'AuditNativeEndTubeNeighborhood', None),
 ('codex-4', 'cancel_original_morse_data', 'AuditCancelOriginalMorse', 57),
 ('codex', 'native_high_pair_cancel', 'AuditHighPair', 56),
 ('codex', 'native_negative_dual', 'AuditNegativeDual', None),
 ('codex', 'native_pair_restriction', 'AuditPairRestriction', 61),
 ('codex-2', 'cancelled_native_slab_product', 'AuditCancelledNativeSlab', 37),
 ('codex-2', 'prescribed_end_slab_product', 'AuditPrescribedEndSlab', 67),
]
LEAN = '/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def bind(rp, current=None):
    r = json.loads(rp.read_text())
    assert r['command'][0] == LEAN, rp
    assert r['source_sha256'] == r['source_sha256_after'], rp
    assert sha(r['source_snapshot']) == r['source_snapshot_sha256'] == r['source_sha256'], rp
    assert sha(r['log_path']) == r['log_sha256'], rp
    ep = r.get('environment_snapshot', r['environment'])
    assert sha(ep) == r['environment_sha256'], rp
    row = dict(receipt=str(rp), receipt_sha256=sha(rp), module=r['module'],
      exit_code=r['exit_code'], source_snapshot=r['source_snapshot'],
      source_sha256=r['source_sha256'], log=r['log_path'], log_sha256=r['log_sha256'],
      environment_snapshot=ep, environment_sha256=r['environment_sha256'],
      started_at=r['started_at'], finished_at=r['finished_at'])
    if current:
        assert r['exit_code'] == 0 and not r.get('timed_out') and not r.get('watchdog_reason'), rp
        assert sha(current) == r['source_sha256'], rp
        assert sha(r['olean_path']) == r['olean_sha256'], rp
        text = Path(r['log_path']).read_text()
        assert 'sorryAx' not in text and 'declaration uses' not in text, rp
        row.update(source=str(current), object=r['olean_path'], object_sha256=r['olean_sha256'])
    return row

packets = []
for wt,scope,audit,expected in SPECS:
    p = BASE/wt/'research/git_codex'/scope
    receipts = []
    failures = []
    for rp in sorted((p/'build').glob('*-*.json')):
        r = json.loads(rp.read_text())
        if 'module' not in r or 'exit_code' not in r:
            continue
        receipts.append((rp,r))
        if r['exit_code'] != 0:
            row = bind(rp)
            row['accepted'] = False
            row['failure_log_contains_sorryAx'] = 'sorryAx' in Path(r['log_path']).read_text()
            failures.append(row)
    selected = []
    for source in sorted((p/'source').glob('*.lean')):
        matches = [(rp,r) for rp,r in receipts if r['module'] == source.stem
          and r['exit_code'] == 0 and r['source_sha256'] == sha(source)]
        assert matches, ('No successful current-source receipt', source)
        rp,r = max(matches,key=lambda pair:pair[1]['finished_at'])
        selected.append(bind(rp,source))
    gate = None
    if audit:
        gate = next(x for x in selected if x['module'] == audit)
        txt = Path(gate['log']).read_text()
        counts = re.findall(r'^COUNT\s+(\d+)\s*$',txt,re.M)
        if not counts:
            counts = re.findall(r'ALL_OWNED_STD3_SAFETY_PASS COUNT=(\d+)',txt)
        assert counts, ('No count in gate',gate['receipt'])
        count = int(counts[-1])
        if expected is not None:
            assert count == expected, (scope,count,expected)
        gate = dict(receipt=gate['receipt'],receipt_sha256=gate['receipt_sha256'],
          log=gate['log'],log_sha256=gate['log_sha256'],count=count,
          module_counts=re.findall(r'^MODULE\s+(\S+)\s+(\d+)\s*$',txt,re.M),
          markers=[s for s in txt.splitlines() if ('PASS' in s or s.startswith('GATE_CURRENT'))])
    packets.append(dict(scope=str(p),selected=selected,gate=gate,
      preserved_failed_attempts=failures,attempt_count=len(receipts)))

out=dict(schema='freedman4d/native-cancel-milestone-evidence/v1',
  recorded_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
  method='Reuse source-bound author receipts; hash only the explicitly assigned packets and required scoped suppliers. No Lean rebuild, reference-library hashing or Git.',
  official_lean=LEAN, packets=packets,
  selected_current_receipts=sum(len(p['selected']) for p in packets),
  preserved_failed_attempts=sum(len(p['preserved_failed_attempts']) for p in packets))
target=ROOT/'evidence/source-receipt-bindings.json'
target.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:out[k] for k in ['selected_current_receipts','preserved_failed_attempts']}))
print('All selected source/snapshot/log/environment/object bindings PASS; no compilation performed.')
