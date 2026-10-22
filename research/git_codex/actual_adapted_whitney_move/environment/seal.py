#!/usr/bin/env python3
"""Verify exact compiled evidence, index every attempt, then seal this scope."""
import datetime, hashlib, json, pathlib, subprocess, sys

root = pathlib.Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
load = lambda p: json.loads(p.read_text())
subprocess.run([sys.executable,str(root/'environment/verify.py')],check=True)
verification = load(root/'VERIFICATION.json')
task = load(root/'environment/task.json')
now = datetime.datetime.now(datetime.timezone.utc)
assert now <= datetime.datetime.fromisoformat(task['bounded_deadline_utc'])
attempts = []
for p in sorted((root/'build').glob('*.json')):
    r = load(p)
    attempts.append(dict(receipt=str(p),receipt_sha256=sha(p),**r))
checkpoints = {p.stem:dict(path=str(p),sha256=sha(p),**load(p))
               for p in sorted(root.glob('CP*.json'))}
result = dict(at=now.isoformat(),
    status='COMPILED_EXACT_CONDITIONAL_NATIVE_ADAPTED_WHITNEY_MOVE_AND_RANGE_NCARD_CONSUMERS',
    scope=str(root),reported_dispatch=task['reported_dispatch'],
    bounded_deadline_utc=task['bounded_deadline_utc'],finished_within_bounded_run=True,
    verification=dict(path=str(root/'VERIFICATION.json'),sha256=sha(root/'VERIFICATION.json')),
    toolchain=load(root/'environment/toolchain.json'),
    predecessor_preservation=load(root/'environment/predecessor-preservation.json'),
    supplier_pins=dict(path=str(root/'environment/reference-inputs.json'),
                       sha256=sha(root/'environment/reference-inputs.json')),
    legacy_supplier_original_build_receipts_unavailable=5,
    legacy_provenance_limit='Current source/object/first-resolution pins and current kernel/axiom evidence; no reconstructed original source-bound build history claimed.',
    frozen_target=load(root/'environment/target-freeze.json'),
    initial_parse_failed_target_freeze=load(root/'environment/target-freeze-parse001.json'),
    checkpoints=checkpoints,attempts=attempts,
    success_count=sum(r['exit_code']==0 for r in attempts),
    failure_count=sum(r['exit_code']!=0 for r in attempts),
    watchdog_failure_count=sum(bool(r['watchdog_reason']) for r in attempts),
    maximum_peak_rss_bytes=max(r['peak_rss_bytes'] for r in attempts),
    all_owned_declarations=verification['all_owned_declarations'],
    residual=dict(genuine_native_adapted_chart='EXPLICIT_RAW_INPUT_NOT_PRODUCED',
      whole_chart_original_sheet_identifications='EXPLICIT_RAW_INPUTS_NOT_PRODUCED',
      embedded_framed_whitney_disk='NOT_PRODUCED', prescribed_boundary_framing_obstruction_zero='NOT_PRODUCED',
      whole_source_seam_other_sheet_compatibility='NOT_PRODUCED',
      actual_morse_marked_cancellation='NOT_PRODUCED', embedded_det_core='NOT_PRODUCED',
      same_W_product='NOT_PRODUCED',original_theorem='NOT_COMPLETE'),
    activity=dict(git_used=False,models_dispatched=False,foreign_writes=False,
                  massive_DG_chain_rebuilt=False,host_commit_claimed=False))
(root/'RECEIPTS.json').write_text(json.dumps(result,indent=2)+'\n')
manifest = {str(p.relative_to(root)):sha(p) for p in sorted(root.rglob('*'))
            if p.is_file() and p != root/'MANIFEST.json'}
(root/'MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
for p,h in manifest.items():
    assert sha(root/p)==h,p
print(json.dumps(dict(manifest_files=len(manifest),manifest_sha256=sha(root/'MANIFEST.json'),
    receipt_sha256=sha(root/'RECEIPTS.json'),all_owned_declarations=verification['all_owned_declarations'],
    success_count=result['success_count'],failure_count=result['failure_count']),indent=2))
