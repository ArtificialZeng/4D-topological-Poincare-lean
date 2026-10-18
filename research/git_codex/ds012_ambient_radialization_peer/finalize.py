"""Finalize only this nonauthor review; never compile, mutate Git or change old artifacts."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
W = Path(__file__).resolve().parent
read = lambda p: json.loads(Path(p).read_text())
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
save = lambda name, d: (W / name).write_text(json.dumps(d, indent=2) + '\n')
assert not (W / 'FINAL_REVIEW_FREEZE.json').exists()
raw = read(W / 'evidence/verification.json')
assert raw['status'] == 'INDEPENDENT_DS012_FRESH1_ALL97_STRICT_STD3_PASS'
controls = read(W / 'evidence/hashes-after.json')
assert controls == read(W / 'evidence/hashes-before.json')
for p, expected in controls.items():
    assert sha(p) == expected, ('final postcheck drift', p)
for p, expected in read(W / 'evidence/fresh-native-hashes-after-audit.json').items():
    assert sha(p) == expected
for p, physical in read(W / 'evidence/namespace-aliases.json').items():
    assert str(Path(p).resolve(strict=True)) == physical
D = W.parent / 'ds015_generic_family_peer'
f = read(D / 'FINAL_REVIEW_FREEZE.json')
assert sha(D / 'FINAL_REVIEW_FREEZE.json') == '5d2601fda38c0c4d05f8369deec722ab8ac844738c83ad321e6bd26da2cf151d'
for p, r in f['files'].items():
    assert sha(D / p) == r['sha256']
comparison = read(W / 'DS015_BANK_COMPARISON.json')
assert comparison['DS015_peer_verification_sha256'] == sha(D / 'verification.json')
assert comparison['shared_with_any_native_family_difference'] == 1
for item in comparison['shared_conflicts']:
    for role in ['DS012', 'DS015']:
        r = item[role]
        assert sha(r['source']) == r['source_sha256']
        assert sha(r['physical_object']) == r['object_sha256']
        for v in r['family']:
            assert sha(v['physical']) == v['sha256']
post = {'status': 'FINAL_SELECTED_INPUTS_AND_FROZEN_PEER_COMPARISON_FIXED',
        'at': datetime.now(timezone.utc).isoformat(), 'controlled_input_hashes': len(controls),
        'fresh_native_files': len(read(W / 'evidence/fresh-native-hashes-after-audit.json')),
        'DS015_regular_frozen_artifacts_checked': len(f['files']),
        'DS015_actual_shared_conflict_sources_mains_families_checked': True,
        'no_new_compilation_or_combined_bank_gate': True}
save('FINAL_POSTCHECK.json', post)
result = {k: raw[k] for k in ['source_commit','source_sha256','source_lines','fresh_whole_sources','all_owned',
          'public','private','internal_including_private','actual_loader','old_modules','native_family_files',
          'controlled_hashes','source_warning_headers','unpaired_old','reference277_overlap']}
result.update({'status': 'DS012_SCOPED_NONAUTHOR_SEMANTIC_FRESH_KERNEL_PASS',
    'proof_author': 'DeepSeek', 'reviewer_role': 'Codex internal nonauthor',
    'source_object_provenance_pass': True, 'strict_target_flags_and_std3_pass': True,
    'all_private_generated_checked': True, 'old_math_rebuilt_or_newly_reviewed': False,
    'root_acceptance_claimed': False, 'raw_verification_sha256': sha(W / 'evidence/verification.json'),
    'source_warning_classes': {'deprecation':12,'unused_section_variables':7,'unused_variable':1,'unused_simp_argument':2},
    'semantic_report_sha256': sha(W / 'SEMANTIC_REVIEW.md'),
    'author_snapshot_no_old_cache_hash_lock': True, 'target_or_development_fallback': False,
    'literal_Fin0_consumer': True, 'Fin2_infinite_general_positive_R_calibrations': True,
    'actual_DS015_shared_native_version_conflicts': 1, 'combined_gate_claimed': False,
    'historical277_strict_FAIL_preserved': True, 'full_B_S2_Poincare_claimed': False})
save('verification.json', result)
(W / 'HANDOFF.md').write_text('''# DS012 peer handoff

Scoped internal nonauthor semantic and independent kernel PASS for DeepSeek commit `9bc4a2b391bd41b812c7fffc122c6ac1150c4e89`. The source is preserved verbatim; no DeepSeek directory, Git, cache, registry or author artifact was changed.

Read `REPORT.md`, `SEMANTIC_REVIEW.md` and `verification.json`. The actual complete fresh1/all97 gate is `evidence/verification.json`, with its raw compiler/audit logs under `evidence/logs/`. The inherited 22 warnings are retained. `attempts/01-reference-manifest-schema` preserves the setup failure before any target compilation.

Use only these exact interfaces for later gate preparation:

- Target source: `sources/AmbientRadial.lean`.
- Fresh target prefix: `evidence/objects`.
- Official tool and ordered prefixes: `evidence/environment.json` (`tool`, `tool_sha256`, `LEAN_PATH`).
- Full actual source/main/family mapping: `evidence/actual-source-object-pairs.json`; old/fresh subsets: `inherited-source-object-pairs.json` and `fresh-source-object-pairs.json` in the same directory.
- Actual selected paths: `evidence/actual-loader.json`; full old companion/alias bindings: `native-family-bindings.json` and `namespace-aliases.json`.
- Native declarations and storage/index coverage: `evidence/all-owned.json`, `evidence/coverage.json`.
- Before/after/final selected-input checks: `evidence/hashes-before.json`, `evidence/hashes-after.json`, `FINAL_POSTCHECK.json`.
- Original source and author-receipt capture: `SOURCE_FREEZE.json`, `author-inputs/`.

`DS015_BANK_COMPARISON.json` is a read-only compatibility check, not a composite gate. The one actual shared native-version conflict must be resolved explicitly before combination. The later joint-bank calculation has a separate assigned scope; this review prefix stays immutable.

No root acceptance or full B/S2/tube-family claim is made. DeepSeek retains source authorship; prior producer authors and existing acceptance boundaries are not relabelled.
''')
rows = {}
aliases = {}
for p in sorted(W.rglob('*')):
    if p.name == 'FINAL_REVIEW_FREEZE.json' or '__pycache__' in p.parts:
        continue
    if p.is_symlink():
        aliases[str(p.relative_to(W))] = str(p.resolve(strict=True))
    elif p.is_file():
        rows[str(p.relative_to(W))] = {'sha256': sha(p), 'bytes': p.stat().st_size}
save('FINAL_REVIEW_FREEZE.json', {'status': result['status'],
     'source_commit': raw['source_commit'], 'source_sha256': raw['source_sha256'],
     'verification_sha256': sha(W / 'verification.json'),
     'raw_verification_sha256': sha(W / 'evidence/verification.json'),
     'no_root_acceptance_claimed': True, 'regular_files': len(rows),
     'files': rows, 'symlink_aliases': aliases})
print(json.dumps({'regular_files': len(rows), 'verification_sha256': sha(W / 'verification.json'),
      'raw_verification_sha256': sha(W / 'evidence/verification.json'),
      'final_freeze_sha256': sha(W / 'FINAL_REVIEW_FREEZE.json')}, indent=2))
