"""Actual default Lake build; canonical execution only, no research object injection."""
from common import *
import os, subprocess, time
assert EV.resolve() == INTENDED.resolve(), 'Canonical execution requires the assigned integration directory'
fresh = load(EV / 'fresh-verification.json')
assert fresh['pass'] and not fresh['staged_only']
assert not (EV / 'default-lake-build.json').exists(), 'Preserve the first actual default build record'
assert all(peer_record(n)['sha256'] == r['peer_review']['sha256'] for n, r in zip(NAMES, load(EV / 'promotion.json')['sources']))
assert all(sha(p) == h for p, h in load(EV / 'fresh-hashes-before.json').items())
env = os.environ.copy()
for k in ['LEAN_PATH', 'LEAN_SYSROOT', 'LEAN_SRC_PATH']: env.pop(k, None)
env['PATH'] = str(TOOL.parent) + ':' + env.get('PATH', '')
cmd = [str(TOOL.with_name('lake')), 'build']
start = time.monotonic()
p = subprocess.run(cmd, cwd=FORMAL, env=env, capture_output=True, text=True)
log = p.stdout + p.stderr
(EV / 'default-lake-build.log').write_text(log)
jobs = re.findall(r'Build completed successfully \((\d+) jobs\)', log)
warnings = [line for line in log.splitlines() if 'warning:' in line]
deprecations = [line for line in warnings if 'Set.mem_setOf_eq' in line and 'deprecated' in line]
other_source_warnings = [line for line in warnings if line not in deprecations and 'which is designed for use with the module system' not in line]
v = {'pass': p.returncode == 0 and not other_source_warnings, 'recorded_utc': utc(), 'command': cmd, 'cwd': str(FORMAL),
     'exit_code': p.returncode, 'seconds': time.monotonic() - start,
     'successful_jobs': int(jobs[-1]) if jobs else None, 'research_LEAN_PATH': False,
     'precompiled_research_objects_copied': False, 'log_bytes': len(log.encode()),
     'warning_lines': len(warnings), 'known_source_deprecation_warnings': deprecations,
     'module_system_advisory_count': log.count('which is designed for use with the module system'),
     'other_source_warning_lines': other_source_warnings, 'whole_build_zero_diagnostics': not log,
     'sorry_warning_count': sum('sorry' in line for line in warnings), 'error_lines': [line for line in log.splitlines() if 'error:' in line]}
save('default-lake-build.json', v)
assert p.returncode == 0 and not other_source_warnings and not v['sorry_warning_count'], v
assert len(deprecations) == 1, 'The actual first default build must report the one retained source deprecation'
assert all(sha(p) == h for p, h in load(EV / 'old737-native-object-hashes.json').items())
assert all(sha(ROOT / p) == h for p, h in load(EV / 'old737-canonical-source-hashes.json').items())
progress('actual_default_lake_build_passed', status='verifying', canonical_writes_performed=True,
         lake_jobs=v['successful_jobs'], default_build_known_deprecation_warning_count=len(deprecations))
print(json.dumps(v, ensure_ascii=False), flush=True)
