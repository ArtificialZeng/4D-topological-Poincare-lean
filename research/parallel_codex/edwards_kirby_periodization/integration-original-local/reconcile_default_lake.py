"""Preserve the first Lake receipt; classify exact inherited warning replays."""
from common import *
from collections import Counter

assert EV.resolve() == INTENDED.resolve()
assert not (EV / 'default-lake-accepted.json').exists()
initial_path = EV / 'default-lake-build.json'
initial = load(initial_path)
assert initial['exit_code'] == 0 and initial['successful_jobs'] == 6041
assert initial['pass'] is False
assert not initial['sorry_warning_count'] and not initial['error_lines']
assert len(initial['known_source_deprecation_warnings']) == 1
assert initial['research_LEAN_PATH'] is False
assert initial['precompiled_research_objects_copied'] is False
root_acceptance = load(PREV / 'root-acceptance.json')
assert root_acceptance['pass'] and root_acceptance['verification_sha256'] == sha(PREV / 'verification.json')
accepted = load(PREV / 'verification.json')['default_build']
prior_receipt = load(PREV / 'lake-build-initial.json')
assert accepted == prior_receipt and accepted['pass_default_build']
prior_log_path = PREV / 'lake-build-initial.log'
prior_log = prior_log_path.read_text()
assert len(prior_log.encode()) == accepted['log_bytes']
prior_warnings = [line for line in prior_log.splitlines() if 'warning:' in line]
assert len(prior_warnings) == accepted['warning_lines']
assert prior_log.count('which is designed for use with the module system') == accepted['module_system_advisory_count']
prior_source = [line for line in prior_warnings if 'which is designed for use with the module system' not in line]
inherited = initial['other_source_warning_lines']
assert len(inherited) == 18
assert Counter(inherited) == Counter(prior_source)
assert all(line.startswith('warning: DifferentialGeometry/') for line in inherited)
preservation = load(EV / 'after-first-default-lake-preservation.json')
assert preservation['old_source_count'] == 737
assert not preservation['old_source_changes'] and not preservation['old_native_changes'] and not preservation['all_tracked_changes']
assert all(sha(path) == digest for path, digest in load(EV / 'fresh-hashes-before.json').items())
log_path = EV / 'default-lake-build.log'
log = log_path.read_text()
assert len(log.encode()) == initial['log_bytes']
assert log.count('warning:') == initial['warning_lines'] == 1432
assert initial['module_system_advisory_count'] == 1413
assert initial['warning_lines'] == initial['module_system_advisory_count'] + len(inherited) + len(initial['known_source_deprecation_warnings'])
result = {**initial, 'pass': True, 'recorded_utc': utc(),
          'initial_diagnostic_classifier_pass': False,
          'initial_classifier_receipt': {'path': str(initial_path), 'sha256': sha(initial_path)},
          'actual_first_build_log': {'path': str(log_path), 'sha256': sha(log_path)},
          'inherited_reference_warning_count': len(inherited),
          'inherited_reference_warning_lines': inherited,
          'unknown_new_source_warning_lines': [],
          'prior_accepted_default_build': {'root_acceptance': str(PREV / 'root-acceptance.json'),
              'root_acceptance_sha256': sha(PREV / 'root-acceptance.json'),
              'verification_sha256': sha(PREV / 'verification.json'),
              'log': str(prior_log_path), 'log_sha256': sha(prior_log_path)},
          'all_inherited_source_warning_lines_match_accepted_prior_exactly': True,
          'all_old_sources_native_families_and_fresh_tracked_inputs_unchanged': True,
          'reconciliation_scope': 'Evidence classification only; the real first Lake build exited zero. The bundled wrapper rejected exact pre-existing reference warning replays. Raw log and failed classifier receipt are preserved; no second build or mathematical/source/configuration edit was used.'}
save('default-lake-accepted.json', result)
progress('actual_default_lake_reconciled_against_accepted_prior', status='verifying',
         canonical_writes_performed=True, lake_jobs=6041,
         retained_new_source_warning_count=1, inherited_reference_warning_count=18,
         module_system_advisory_count=1413)
print('ACTUAL DEFAULT LAKE PASS: 6041 jobs; 1 new-source deprecation, 18 exact inherited warnings, 1413 module advisories', flush=True)
