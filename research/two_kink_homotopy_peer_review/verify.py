"""Independent source and all-public audit by supported_avoidance."""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, subprocess

w = Path(__file__).resolve().parent
r = w.parents[1]
ev = w
ev.mkdir(exist_ok=True)
obj = ev / 'objects'
obj.mkdir(exist_ok=True)
p = r / 'research/two_kink_homotopy/TwoKinkHomotopyType.lean'
expected_sha = '505b41f58ebbe7010262a517fce7036e5f272396bf7970c932dba5cafdd54fb6'
t = r / 'toolchains/lean-4.35.0-darwin_aarch64/bin'
project = r / 'stable435/formal'
sha = lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
tracked = set()
for name in ['research/two_kink_core_graph_peer_review/evidence/source-hashes-after.json', 'research/two_kink_retraction_peer_review/hashes-after.json']:
    tracked.update(json.loads((r / name).read_text()))
tracked.add(str(p.relative_to(r)))
assert sha(p) == expected_sha, 'Frozen source mismatch'
def hashes():
    return {name: sha(r / name) for name in sorted(tracked)}
before = hashes()
(ev / 'source-hashes-before.json').write_text(json.dumps(before, indent=2) + '\n')
spec = importlib.util.spec_from_file_location('parser', r / 'research/build435stable/verify-current.py')
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)
code = parser.without_comments(p.read_text())
assert not re.search(r'\b(?:sorry|admit|axiom|sorryAx|unsafe)\b', code)
names = ['Poincare4D.TwoKinkHomotopyType.' + n for n in re.findall(r'^(?:def|theorem)\s+(\w+)', code, re.M)]
assert len(names) == 2
audit = ev / 'AxiomAudit.lean'
audit.write_text('import TwoKinkHomotopyType\n\n' + ''.join('#print axioms ' + n + '\n' for n in names))
env = os.environ.copy()
env['PATH'] = str(t) + ':' + env['PATH']
base = subprocess.check_output([str(t / 'lake'), 'env', 'printenv', 'LEAN_PATH'], cwd=project, env=env, text=True).strip()
env['LEAN_PATH'] = ':'.join(map(str, [obj, r / 'research/two_kink_retraction_peer_review/objects', r / 'research/two_kink_core_graph_peer_review/objects'])) + ':' + base
(ev / 'environment.json').write_text(json.dumps({'LEAN_PATH': env['LEAN_PATH']}, indent=2) + '\n')
runs = []
for f in [p, audit]:
    cmd = [str(t / 'lean'), '--root=' + str(f.parent), str(f)]
    if f == p:
        cmd += ['-o', str(obj / 'TwoKinkHomotopyType.olean')]
    q = subprocess.run(cmd, cwd=project, env=env, capture_output=True, text=True)
    log = q.stdout + q.stderr
    stage = 'source' if f == p else 'all-public-axioms'
    (ev / (stage + '.log')).write_text(log)
    runs.append({'stage': stage, 'command': cmd, 'exit_code': q.returncode, 'diagnostic_bytes': len(log.encode()), 'warnings': log.count('warning:')})
    if q.returncode:
        print(log)
        break
log = (ev / 'all-public-axioms.log').read_text() if (ev / 'all-public-axioms.log').is_file() else ''
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
axs = sorted({a.strip() for b in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log) for a in b.split(',') if a.strip()})
after = hashes()
(ev / 'source-hashes-after.json').write_text(json.dumps(after, indent=2) + '\n')
passed = len(runs) == 2 and all(x['exit_code'] == 0 and x['warnings'] == 0 for x in runs) and runs[0]['diagnostic_bytes'] == 0 and reported == names and set(axs) <= {'propext', 'Classical.choice', 'Quot.sound'} and before == after
result = {'reviewer': 'supported_avoidance independent peer review; no editing or authorship of this source', 'toolchain': subprocess.check_output([str(t / 'lean'), '--version'], text=True).strip(), 'sources': {str(p.relative_to(r)): sha(p)}, 'source_count': 1, 'all_public_queries': len(reported), 'public_names': names, 'axioms': axs, 'runs': runs, 'recorded_hash_count': len(after), 'hashes_unchanged': before == after, 'forbidden_tokens': [], 'pass': passed, 'utc': datetime.datetime.now(datetime.timezone.utc).isoformat()}
(ev / 'verification.json').write_text(json.dumps(result, indent=2) + '\n')
assert result['sources'][str(p.relative_to(r))] == expected_sha, 'Frozen source changed'
print(json.dumps({k: v for k, v in result.items() if k != 'runs'}, indent=2))
raise SystemExit(0 if passed else 1)
