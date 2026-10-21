from pathlib import Path
import datetime
import hashlib
import json
import re
import subprocess

r = Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
write_json = lambda p, obj: p.write_text(json.dumps(obj, ensure_ascii=False, indent=2) + '\n')
cfg = json.loads((r / 'environment/environment.json').read_text())
sources = json.loads((r / 'evidence/SCOPED_SOURCES.json').read_text())
boundary = json.loads((r / 'evidence/INHERITED_BOUNDARY.json').read_text())
peer = json.loads((r / 'evidence/PEER_REVIEW_POINTER.json').read_text())
fresh = json.loads((r / 'build/FreshBuildSummary.json').read_text())
audit = json.loads((r / 'build/AuditBuildSummary.json').read_text())
assert fresh['status'] == audit['status'] == 'PASS'
assert len(sources) == fresh['module_count'] == 28
assert len(boundary) == 11
assert audit['receipts'] == [str(r / 'build/AuditNativeIsolatedPairIntegration-003.json')]
for name, item in sources.items():
    assert sha(Path(item['origin'])) == sha(Path(item['staged'])) == item['source_sha256'], name
    assert re.fullmatch('[0-9a-f]{40}', item['root_supplied_fixed_commit']), name
for name, item in boundary.items():
    assert sha(Path(item['resolved_olean'])) == item['olean_sha256'], name
assert sha(Path(peer['ready'])) == peer['ready_sha256']

toolchain = subprocess.run([cfg['lean'], '--version'], capture_output=True, text=True, check=True)
assert 'version 4.35.0' in toolchain.stdout
write_json(r / 'environment/toolchain.json', {
    'binary': cfg['lean'], 'binary_sha256': sha(Path(cfg['lean'])),
    'command': [cfg['lean'], '--version'], 'exit_code': toolchain.returncode,
    'stdout': toolchain.stdout, 'stderr': toolchain.stderr,
})

receipts = []
warnings = []
for p in sorted((r / 'build').glob('*-*.json')):
    rec = json.loads(p.read_text())
    log = Path(rec['log_path'])
    assert sha(log) == rec['log_sha256']
    for line in log.read_text().splitlines():
        if 'warning:' in line:
            warnings.append({'module': rec['module'], 'receipt': str(p), 'warning': line})
    receipts.append({'receipt': str(p), 'receipt_sha256': sha(p), **rec})
assert len(receipts) == 31
failures = [x for x in receipts if x['exit_code'] != 0]
assert len(failures) == 1 and failures[0]['module'] == 'AuditNativeIsolatedPairIntegration'
assert 'Unknown option `pp.maxDepth`' in Path(failures[0]['log_path']).read_text()
assert all(json.loads(Path(p).read_text())['exit_code'] == 0 for p in fresh['receipts'])

gate_log = r / 'build/AuditNativeIsolatedPairIntegration-003.log'
gate_text = gate_log.read_text()
assert 'error:' not in gate_text and '⋯' not in gate_text
declarations = []
counts = {}
for line in gate_text.splitlines():
    if line.startswith('AUDIT\t'):
        _, module, name, private, internal, axioms = line.split('\t')
        declarations.append({'module': module, 'name': name, 'private': private == 'true',
                             'internal': internal == 'true', 'axioms': axioms})
    elif line.startswith('MODULE\t'):
        _, name, count = line.split('\t')
        counts[name] = int(count)
assert len(declarations) == sum(counts.values()) == 185
assert set(counts) == set(sources)
assert 'COUNT\t185' in gate_text and 'OWNED_MODULE_COUNT\t28' in gate_text
write_json(r / 'evidence/DECLARATIONS.json', {
    'status': 'PASS', 'module_count': 28, 'declaration_count': 185,
    'all_public_private_and_generated_declarations': True,
    'allowed_transitive_axioms': ['propext', 'Classical.choice', 'Quot.sound'],
    'reject_owned_axiom_declarations': True, 'reject_unsafe': True,
    'reject_partial': True, 'reject_implementedBy': True,
    'gate_receipt': str(r / 'build/AuditNativeIsolatedPairIntegration-003.json'),
    'module_counts': counts, 'declarations': declarations,
})
write_json(r / 'evidence/WARNINGS.json', {
    'warning_count': len(warnings), 'warnings': warnings,
    'policy': 'Existing supplier linter and tactic suggestions retained; no frozen proof edits.',
})
write_json(r / 'evidence/COMPILE_RECEIPTS.json', {
    'all_attempt_count': len(receipts), 'mathematical_compile_count': 28,
    'mathematical_failures': 0, 'joint_gate_final': '003 PASS',
    'joint_gate_attempts': [
        {'attempt': '001', 'status': 'PASS', 'note': 'ALL185 PASS; default #check print depth folded the final type.'},
        {'attempt': '002', 'status': 'FAIL_PRINT_OPTION_ONLY', 'note': 'Unknown pp.maxDepth option in official 4.35.0; all logs and exact source preserved.'},
        {'attempt': '003', 'status': 'PASS', 'note': 'Same ALL185 gate, official pp.deepTerms true; complete terminal type has no ellipses.'},
    ], 'receipts': receipts,
})

fullname = 'Poincare4D.NativeRelativeCriticalSwap.ActualIsolatedPair.exists_native_actual_isolated_pair'
terminal_start = gate_text.index('@' + fullname + ' :')
(r / 'TerminalTypes.txt').write_text(gate_text[terminal_start:])
terminal_source = r / 'source/NativeActualIsolatedPair.lean'
signature_context = terminal_source.read_text().split(' := by\n  obtain', 1)[0]
assert signature_context.count('theorem exists_native_actual_isolated_pair') == 1
(r / 'ExactTarget.lean.txt').write_text(
    '-- Exact source context and terminal statement; no theorem proof body.\n'
    '-- Source SHA256: ' + sources['NativeActualIsolatedPair']['source_sha256'] + '\n'
    + signature_context + '\n')

limitations = [
    'Conditional statement retains given original native D/F, hcrit, end tangency, honest chart-interior input, injectivity, index-height ordering, G-gap/end-margin/radius hypotheses, allPairs orbit avoidance and the old native good pair.',
    'OriginalMorseData alone is not proved to supply these hypotheses or arbitrary wide-window D/F.',
    'The final restricted field/flow equals the moved field/flow globally, for all real times; equality with the original flow is asserted on both physical ends only.',
    'No Boundaryless assumption is introduced. No connected-strip, cancellation, product, DET, Poincare or Freedman completion is claimed.',
    'The 11 accepted direct object boundaries and their ancestors are inherited, not rebuilt or semantically reaudited here.',
    'The later chart-interior, basin-entry, cancellation-transit, transverse-field and support-buffer tasks are outside this import closure.',
    'Human expert review remains NOT_REVIEWED.',
]
report = {
    'status': 'PASS_SCOPED_FRESH_SOURCE_INTEGRATION',
    'completed_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'scope_root': str(r), 'terminal_fullname': fullname,
    'principal_root_supplied_commit': sources['NativeActualIsolatedPair']['root_supplied_fixed_commit'],
    'principal_source_sha256': sources['NativeActualIsolatedPair']['source_sha256'],
    'fixed_commit_provenance': 'Root-supplied exact 40-character SHAs; no Git invocation in this task.',
    'fresh_mathematical_module_count': 28, 'owned_declaration_count': 185,
    'inherited_direct_boundary_count': 11,
    'accepted_native_bridge_L2': cfg['baseline_acceptance'],
    'mathematical_sources_modified': False, 'full_bank_rebuild': False,
    'all_28_mathematical_compiles_first_attempt_PASS': True,
    'joint_gate_final_receipt': str(r / 'build/AuditNativeIsolatedPairIntegration-003.json'),
    'all_standard_three_axioms_only': True,
    'unsafe_partial_implementedBy_owned_axiom_findings': [],
    'complete_terminal_type': str(r / 'TerminalTypes.txt'),
    'complete_terminal_type_ellipsis_count': 0,
    'exact_source_statement_with_context': str(r / 'ExactTarget.lean.txt'),
    'source_isolation': {
        'fresh_objects_first': True, 'old_owned_object_directories_removed': 14,
        'owned_direct_imports_resolved_to_fresh_objects': True,
        'DS182_legacy_generic_Target_excluded': True,
        'only_generic_Target_origin': str(Path(sources['Target']['origin'])),
        'basename_collisions': [],
        'all_original_staged_and_boundary_hashes_unchanged': True,
    },
    'independent_semantics': {
        'status': 'REUSED_PEER_PASS_EXACT_CONDITIONAL_STATEMENT',
        'pointer': peer, 'new_semantic_review_by_this_gate': False,
        'concrete_defects': [],
    },
    'human_expert': 'NOT_REVIEWED', 'OriginalFreedman': 'NOT_COMPLETE',
    'concrete_defects': [], 'scope_limits': limitations,
    'warning_count': len(warnings),
    'preserved_printing_failure': str(r / 'build/AuditNativeIsolatedPairIntegration-002.json'),
    'mathematical_build_elapsed_seconds': fresh['elapsed_seconds'],
    'final_gate_elapsed_seconds': json.loads((r / 'build/AuditNativeIsolatedPairIntegration-003.json').read_text())['elapsed_seconds'],
    'build_command': 'python3 environment/build_fresh.py',
    'joint_gate_command': 'python3 environment/build_fresh.py AuditNativeIsolatedPairIntegration',
}
write_json(r / 'REPORT.json', report)

module_rows = '\n'.join('| `' + m + '` | ' + str(counts[m]) + ' |' for m in cfg['compile_order'])
boundary_names = ', '.join('`' + m + '`' for m in sorted(boundary))
report_md = f'''Scoped fresh-source integration PASS. The actual isolated-pair terminal and its 27 new mathematical dependencies were compiled from pinned, byte-identical source using official Lean 4.35.0. All 28 mathematical compiles passed on their first attempt. The joint gate passed for all 185 public, private and generated declarations across these modules.

| Check | Result | Evidence |
|---|---|---|
| Fresh mathematical source closure | PASS, 28 modules | `build/FreshBuildSummary.json`; 28 source-bound `-001.json` receipts |
| ALL-owned kernel axioms and safety | PASS, 185 declarations | `build/AuditNativeIsolatedPairIntegration-003.log`; `evidence/DECLARATIONS.json` |
| Terminal complete type | PASS, zero folded ellipses | `TerminalTypes.txt`; `ExactTarget.lean.txt` includes ambient source context |
| Source/object isolation | PASS | `environment/environment.json`; `evidence/IMPORT_DAG.json` |
| Independent semantic review | Reused peer PASS for this exact conditional statement | `evidence/PEER_REVIEW_POINTER.json` |
| Human expert review | NOT_REVIEWED | No human acceptance claimed |

Terminal: `{fullname}` in `source/NativeActualIsolatedPair.lean:33`. Principal candidate is `{report['principal_root_supplied_commit']}`; source SHA256 `{report['principal_source_sha256']}`. `evidence/SCOPED_SOURCES.json` contains every staged source path, origin, source hash, full root-supplied fixed commit and direct imports. No Git was invoked.

The terminal actually consumes the quantitative moves and DS183 restriction producers internally. It produces the two-move function, original Morse data, compact support inside the old level window and native interior, unchanged global critical points and indices, the actual two-critical narrow strip and flow, regular cuts, a native good pair, radius/gap bounds and middle-ball avoidance. Narrow strip field and flow equal the moved field and flow globally and at all real times. On both physical ends they equal the original field and all-real flow.

The exact original hypotheses remain: actual original D/F, native critical-set identity, end tangency, honest chart-interior data, critical-value injectivity, index-height ordering, finite gap/end-margin/radius assumptions, allPairs orbit avoidance and the old native good pair. The theorem does not derive these from OriginalMorseData alone. It does not establish cancellation, product/DET or the original Poincare/Freedman theorem. No Boundaryless assumption or connected-strip assertion is added.

The accepted native bridge L2 boundary `{cfg['baseline_acceptance']}` and earlier direct dependencies are inherited. Only the following 11 directly resolved inherited objects were pinned, without ancestor expansion or rebuilding: {boundary_names}. Their hashes remained unchanged. This is not a whole-bank rebuild or another semantic audit of that accepted boundary.

All 14 old owned object directories were removed from the inherited search path, and fresh isolated `objects/` is first. Every owned direct import resolved to its freshly compiled object. DS182 contributes only `DS182RestrictionTarget` and `NativeStripRestriction`; its legacy generic `Target` is excluded. The single generic `Target` is the genuine Claude value-band source required by `NativeMoveValueBands`. No module collision was found.

The sole joint audit module has three preserved attempts: 001 passed all 185 checks, but default #check printing folded the long type; 002 failed solely because `pp.maxDepth` is not a 4.35 option; 003 uses the documented `pp.deepTerms true` and passed with an unabridged type. Exact 001/002 audit source snapshots and all logs/receipts are retained. No mathematical module was rebuilt for this printing correction. Existing supplier linter/tactic warnings ({len(warnings)} warning headers) are preserved in `evidence/WARNINGS.json`, with no frozen proof edits.

For reproduction, the exact official binary, complete LEAN_PATH and removed paths are recorded in `environment/environment.json`, and the binary version/hash in `environment/toolchain.json`. The source-bound build driver is `environment/build_fresh.py`; the exact command, environment hash, source hashes, direct owned resolutions, output-object hash and actual timestamps are recorded for every attempt. `evidence/COMPILE_RECEIPTS.json` indexes all 31 attempts. Generated objects are retained locally and hashed by receipts; they are excluded from the host-commit allowlist.

| Fresh module | ALL-owned declarations |
|---|---:|
{module_rows}

`REPORT.json` records the machine-readable conditional scope and limits. Concrete defects: none within this scoped integration gate. Human expert: NOT_REVIEWED. Original Freedman: NOT_COMPLETE.
'''
(r / 'REPORT.md').write_text(report_md)

all_paths = sorted(p for p in r.rglob('*') if p.is_file() and 'objects' not in p.relative_to(r).parts
                   and p.name not in ['READY.json', 'MANIFEST.json', 'ALLOWLIST.txt'])
allowlist = [str(p.relative_to(r)) for p in all_paths] + ['ALLOWLIST.txt', 'MANIFEST.json', 'READY.json']
(r / 'ALLOWLIST.txt').write_text('\n'.join(sorted(allowlist)) + '\n')
all_paths.append(r / 'ALLOWLIST.txt')
manifest = {
    'scope_root': str(r), 'file_count': len(all_paths),
    'excluded': ['objects/** (generated, hashes in compiler receipts)', 'MANIFEST.json (self)',
                 'READY.json (binds manifest)'],
    'files': [{'path': str(p.relative_to(r)), 'bytes': p.stat().st_size, 'sha256': sha(p)}
              for p in sorted(all_paths)],
}
write_json(r / 'MANIFEST.json', manifest)
ready = {
    'status': 'READY_FOR_ROOT', 'result': report['status'], 'scope': str(r),
    'manifest': str(r / 'MANIFEST.json'), 'manifest_sha256': sha(r / 'MANIFEST.json'),
    'allowlist': str(r / 'ALLOWLIST.txt'), 'allowlist_sha256': sha(r / 'ALLOWLIST.txt'),
    'report': str(r / 'REPORT.json'), 'report_sha256': sha(r / 'REPORT.json'),
    'terminal': fullname, 'fresh_math_modules': 28, 'ALL_owned_declarations': 185,
    'inherited_boundary_modules': 11, 'math_compiles_first_attempt_PASS': 28,
    'final_gate': str(r / 'build/AuditNativeIsolatedPairIntegration-003.json'),
    'final_gate_sha256': sha(r / 'build/AuditNativeIsolatedPairIntegration-003.json'),
    'complete_terminal_type': str(r / 'TerminalTypes.txt'),
    'complete_terminal_type_sha256': sha(r / 'TerminalTypes.txt'),
    'all_attempts_preserved': True, 'frozen_math_source_edits': False,
    'independent_semantics': peer['semantic_decision'], 'human_expert': 'NOT_REVIEWED',
    'OriginalFreedman': 'NOT_COMPLETE', 'concrete_defects': [],
}
write_json(r / 'READY.json', ready)
for p in all_paths + [r / 'MANIFEST.json', r / 'READY.json']:
    p.chmod(0o444)
print(json.dumps({'READY': str(r / 'READY.json'), 'manifest_file_count': len(all_paths),
                  'allowlist_file_count': len(allowlist), 'fresh_modules': 28,
                  'ALL_declarations': 185, 'preserved_attempts': len(receipts),
                  'warning_headers': len(warnings)}, indent=2))
