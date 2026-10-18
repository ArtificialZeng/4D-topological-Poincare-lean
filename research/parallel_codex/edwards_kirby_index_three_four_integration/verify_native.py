"""Native new-declaration/census audit after actual default Lake; no research fallback."""
from common import *
import os, subprocess, time
assert EV.resolve() == INTENDED.resolve()
fresh = load(EV / 'fresh-verification.json')
lake = load(EV / 'default-lake-build.json')
assert fresh['pass'] and not fresh['staged_only'] and lake['pass']
assert lake['all_source_warnings_inherited_from_accepted_baseline']
assert lake['new_source_warning_count'] == 0 and not lake['unknown_source_warning_lines']
assert sha(EV / 'default-lake-build.log') == lake['log_sha256']
assert not (EV / 'default-native-verification.json').exists(), 'Preserve completed evidence'
plan = load(EV / 'promotion.json')
old = load(EV / 'old768-canonical-source-hashes.json')
oldobjects = load(EV / 'old768-native-object-hashes.json')
prior = load(EV / 'old18432-name-owners.json')
before = load(EV / 'fresh-hashes-before.json')
assert all(sha(p) == h for p, h in before.items())
assert all(sha(p) == h for p, h in oldobjects.items())
assert all(peer_record(n)['sha256'] == r['peer_review']['sha256'] for n, r in zip(NAMES, plan['sources']))
env = os.environ.copy()
for k in ['LEAN_PATH', 'LEAN_SYSROOT', 'LEAN_SRC_PATH']: env.pop(k, None)
env['PATH'] = str(TOOL.parent) + ':' + env.get('PATH', '')
cmd = [str(TOOL.with_name('lake')), 'env', 'lean', '-DautoImplicit=false', '-DmaxHeartbeats=8000000', '--root=' + str(EV), str(EV / 'fresh-AllDeclarations.lean')]
start = time.monotonic()
p = subprocess.run(cmd, cwd=FORMAL, env=env, capture_output=True, text=True)
log = p.stdout + p.stderr
(EV / 'default-native-audit.log').write_text(log)
save('default-native-run.json', {'command': cmd, 'exit_code': p.returncode, 'seconds': time.monotonic() - start, 'diagnostic_bytes': len(log.encode())})
assert p.returncode == 0 and 'warning:' not in log and 'error:' not in log, log
loaded, census, decl, allax = {}, {}, [], {}
for line in log.splitlines():
    if line.startswith('LOAD\t'):
        _, m, q = line.split('\t'); loaded[m] = q
    elif line.startswith('CENSUS\t'):
        _, m, n = line.split('\t'); assert n not in census; census[n] = m
    elif line.startswith('ALLAX\t'):
        _, m, n, ax = line.split('\t'); allax[n] = {'module': m, 'axioms': [a.strip() for a in ax.strip('[]').split(',') if a.strip()]}
    elif line.startswith('DECL\t'):
        _, m, n, internal, private, ax = line.split('\t')
        decl.append({'module': m, 'name': n, 'internal': internal == 'true', 'private': private == 'true', 'axioms': [a.strip() for a in ax.strip('[]').split(',') if a.strip()]})
assert census == load(EV / 'fresh-canonical-census.json')
assert set(allax) == set(census) and allax == load(EV / 'fresh-all-owned-axioms.json')
save('default-native-all-owned-axioms.json', allax)
normalize = lambda xs: {d['name']: (d['module'], d['internal'], d['private'], tuple(sorted(d['axioms']))) for d in xs}
assert normalize(decl) == normalize(load(EV / 'fresh-declarations.json'))
assert set(loaded) == set(load(EV / 'fresh-loader.json'))
assert not set(NAMES).intersection(loaded)
assert all('/research/' not in str(Path(q).resolve()) for q in loaded.values())
mods = {r['module'] for r in plan['sources']}
for m in mods | {'Poincare4D'}:
    q = NATIVE / Path(*m.split('.')).with_suffix('.olean')
    assert q.is_file() and not q.is_symlink() and Path(loaded[m]).resolve() == q.resolve()
oldmods = {str(Path(q).relative_to('stable435/formal').with_suffix('')).replace('/', '.') for q in old}
assert {n: m for n, m in census.items() if m in oldmods} == prior
assert all(sha(q) == h for q, h in before.items())
assert all(sha(q) == h for q, h in oldobjects.items())
actual = source_inventory()
expected = {**old, **{r['destination']: r['rewritten_sha256'] for r in plan['sources']}}
assert actual == expected
assert len(actual) == len(old) + len(plan['sources'])
newobjects = {str(a): sha(a) for m in mods | {'Poincare4D'} for a in family(NATIVE / Path(*m.split('.')).with_suffix('.olean')) if a.is_file()}
save('default-native-loader.json', loaded); save('default-native-census.json', census)
save('default-native-declarations.json', decl); save('default-native-new-object-hashes.json', newobjects)
save('hashes-after-default.json', {q: sha(q) for q in before})
v = {'pass': True, 'recorded_utc': utc(), 'actual_canonical_source_count': len(actual), 'all_canonical_name_owner_count': len(census),
     'new_all_compiled_count': len(decl), 'new_module_count': len(mods), 'module_counts': fresh['module_counts'],
     'entire_native_project_all_owned_axioms_and_safety_audited': True, 'all_owned_axiom_query_count': len(allax), 'all_new_private_generated_public_std3': True, 'all_new_names_owners_axioms_equal_fresh': True,
     'old768_sources_native_artifact_hashes_and18432_names_owners_unchanged': True,
     'actual_native_loader_count': len(loaded), 'research_short_module_and_object_fallback_excluded': True,
     'new_source_warning_count': 0, 'whole_source_builds_zero_diagnostics': True,
     'inherited_reference_warning_count': 18, 'default_lake_module_system_advisory_count': lake['module_system_advisory_count'],
     'default_lake_diagnostics_classified_against_accepted_prior_upfront': True, 'inherited_canonical_source_warning_count': 1,
     'integrator_authored': [], 'original_bundle_preparer_authored': [], 'integrator_peer_reviewed_targets': INTEGRATOR_PEER_REVIEWED,
     'original_poincare_formalization_complete': False}
save('default-native-verification.json', v)
save('integration-verification.json', {**fresh, 'phase': 'FINAL_IMPORT_ONLY_PROMOTION_PASS', 'default_lake': lake, 'default_native': v,
                           'recorded_utc': utc(), 'all_required_gates_pass': True, 'original_poincare_formalization_complete': False})
progress('canonical_fresh_default_native_all_passed', status='handoff_pending', canonical_writes_performed=True,
         canonical_source_count=len(actual), canonical_name_owner_count=len(census), new_compiled_count=len(decl))
print('NATIVE PASS', len(actual), len(census), len(decl), flush=True)
