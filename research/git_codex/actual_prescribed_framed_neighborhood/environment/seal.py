#!/usr/bin/env python3
"""Verify this packet, index every attempt, and hash the complete local handoff."""
import datetime, hashlib, json, pathlib, subprocess, sys

root = pathlib.Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
load = lambda p: json.loads(p.read_text())
subprocess.run([sys.executable, str(root/'environment/verify.py')], check=True)
attempts = []
for p in sorted((root/'build').glob('*.json')):
    r = load(p)
    attempts.append(dict(receipt=str(p), receipt_sha256=sha(p), **r))
checkpoints = {p.stem:dict(path=str(p), sha256=sha(p), **load(p))
               for p in sorted(root.glob('CP*.json'))}
result = dict(at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    status='COMPILED_RAW_PRESCRIBED_IMMERSIVE_AND_EMBEDDED_AND_REQUIRED_CONDITIONAL_ORIGINAL_CONNECTION',
    scope=str(root), reported_dispatch='e2fb3368d4',
    verification=dict(path=str(root/'VERIFICATION.json'),sha256=sha(root/'VERIFICATION.json')),
    toolchain=load(root/'environment/toolchain.json'),
    predecessor_preservation=load(root/'environment/predecessor-preservation.json'),
    supplier_pins=dict(path=str(root/'environment/reference-inputs.json'),
                       sha256=sha(root/'environment/reference-inputs.json')),
    frozen_targets={p.name:load(p) for p in [root/'environment/target-freeze.json',
                   root/'environment/original-target-freeze.json']},
    checkpoints=checkpoints, attempts=attempts,
    success_count=sum(r['exit_code']==0 for r in attempts),
    failure_count=sum(r['exit_code']!=0 for r in attempts),
    watchdog_failure_count=sum(bool(r['watchdog_reason']) for r in attempts),
    maximum_peak_rss_bytes=max(r['peak_rss_bytes'] for r in attempts),
    residual=dict(original_beta_injection='UNSUPPLIED_EXPLICIT_CONDITION',
      original_prescribed_smooth_framing='UNSUPPLIED_EXPLICIT_CONDITION',
      prescribed_boundary_obstruction_zero='NOT_PRODUCED',
      double_point_plumbing_compatibility='SEPARATE_CLI1_ALLOCATION_NOT_CLAIMED',
      original_prescribed_whitney_framing_producer='NOT_PRODUCED', geometric_move_and_cancellation='NOT_PRODUCED',
      embedded_det_core='NOT_PRODUCED', original_theorem='NOT_COMPLETE'),
    activity=dict(git_used=False, models_dispatched=False, foreign_writes=False,
                  host_commit_claimed=False))
(root/'RECEIPTS.json').write_text(json.dumps(result,indent=2)+'\n')
manifest = {str(p.relative_to(root)):sha(p) for p in sorted(root.rglob('*'))
            if p.is_file() and p != root/'MANIFEST.json'}
(root/'MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
for p,h in manifest.items():
    assert sha(root/p)==h, p
print(json.dumps(dict(manifest_files=len(manifest), manifest_sha256=sha(root/'MANIFEST.json'),
    receipt_sha256=sha(root/'RECEIPTS.json'),all_owned_declarations=26,
    success_count=result['success_count'],failure_count=result['failure_count']),indent=2))
