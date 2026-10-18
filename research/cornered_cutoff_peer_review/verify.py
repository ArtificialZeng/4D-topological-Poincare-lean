#!/usr/bin/env python3
"""Independent complete-source/public-query review in explicit small scope."""
from pathlib import Path
import datetime, hashlib, importlib.util, json, os, re, shutil, subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EVIDENCE = HERE / 'evidence'
OBJECTS = EVIDENCE / 'objects'
EVIDENCE.mkdir(exist_ok=True)
if OBJECTS.exists(): shutil.rmtree(OBJECTS)
OBJECTS.mkdir()
SOURCE = ROOT / 'research/core_reembedding/CorneredCutoffPerturbation.lean'
EXPECTED_SHA = '1a584578f7326262a98690fa69221dfd3bd281cd0ebad4f8e364a7d9eb9e7e33'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(SOURCE) == EXPECTED_SHA
parser_path = ROOT / 'research/build435stable/verify-current.py'
spec = importlib.util.spec_from_file_location('header_parser', parser_path)
parser = importlib.util.module_from_spec(spec); spec.loader.exec_module(parser)
body = parser.without_comments(SOURCE.read_text())
names = re.findall(r'^\s*(?:theorem|def|abbrev|instance)\s+([^\s({:]+)', body, re.M)
assert names == ['exists_small_relative_doublePerturbation']
assert not re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe)\b', body)
query = 'Poincare4D.CoreReembedding.CorneredCutoffPerturbation.' + names[0]
base_env = ROOT / 'research/core_reembedding/mixed-triple-environment.json'
paths = [str(OBJECTS),
         str(ROOT / 'research/double_cutoff_perturbation_peer_review/evidence/objects'),
         str(ROOT / 'research/mathlib_foundations_peer_review_germ/objects')]
paths += json.loads(base_env.read_text())['LEAN_PATH'].split(':')
paths = list(dict.fromkeys(paths))
env = os.environ.copy(); env['LEAN_PATH'] = ':'.join(paths)
imports = re.findall(r'^import\s+([\w.]+)', body, re.M)
assert imports == ['DoubleCutoffPerturbation', 'RelativeSmoothGerm']
tracked = [SOURCE, Path(__file__).resolve(), parser_path, base_env]
direct = {}
for module in imports:
    obj = next(Path(p) / (module + '.olean') for p in paths
               if (Path(p) / (module + '.olean')).is_file())
    direct[module] = str(obj.relative_to(ROOT))
    for ext in ['.olean', '.olean.private', '.olean.server', '.ir', '.ir.sig']:
        p = obj.with_name(module + ext)
        if p.is_file(): tracked.append(p)
    p = ROOT / 'research/core_reembedding' / (module + '.lean')
    if not p.is_file(): p = ROOT / 'research/mathlib_foundations' / (module + '.lean')
    tracked.append(p)
for module in ['RelativeWhitneyFilling']:
    obj = next(Path(p) / (module + '.olean') for p in paths
               if (Path(p) / (module + '.olean')).is_file())
    tracked += [ROOT / 'research/core_reembedding' / (module + '.lean'), obj]
audit = EVIDENCE / 'AxiomAudit.lean'
audit.write_text('import CorneredCutoffPerturbation\n#print axioms ' + query + '\n#check @' + query + '\n')
tracked.append(audit)
environment = EVIDENCE / 'environment.json'
environment.write_text(json.dumps({'LEAN_PATH': env['LEAN_PATH'], 'direct_import_objects': direct,
    'scope': 'Fresh reviewed module first; prior independent direct-dependency objects plus normal historical geometry cache.'}, indent=2) + '\n')
tracked.append(environment)
tracked = list(dict.fromkeys(p.resolve() for p in tracked))
hashes = lambda: {str(p.relative_to(ROOT)): sha(p) for p in tracked}
before = hashes(); runs = []
lean = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
for stage, source in [('whole-source', SOURCE), ('all-public-axioms', audit)]:
    command = [str(lean), '--root=' + str(source.parent), str(source)]
    if source == SOURCE: command += ['-o', str(OBJECTS / 'CorneredCutoffPerturbation.olean')]
    result = subprocess.run(command, cwd=ROOT / 'stable435/formal', env=env,
                            text=True, capture_output=True)
    log = result.stdout + result.stderr
    (EVIDENCE / (stage + '.log')).write_text(log)
    runs.append({'stage': stage, 'command': command, 'exit_code': result.returncode,
                 'diagnostic_bytes': len(log.encode()), 'warnings': log.count('warning:')})
    print(stage, result.returncode, len(log.encode()), flush=True)
    if result.returncode: break
log = (EVIDENCE / 'all-public-axioms.log').read_text() if len(runs) == 2 else ''
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
axioms = sorted({a.strip() for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log, re.S)
                 for a in group.split(',') if a.strip()})
after = hashes()
passed = len(runs) == 2 and all(r['exit_code'] == 0 and r['warnings'] == 0 for r in runs) \
    and runs[0]['diagnostic_bytes'] == 0 and reported == [query] and before == after \
    and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'} and sha(SOURCE) == EXPECTED_SHA
record = {'pass': passed, 'scope': 'Independent full-source semantic review, fresh own complete source/all one public query; explicit direct source/object/config hashes. Historical geometry and Mathlib dependencies reused, not a full recursive-closure rebuild.',
          'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'sources': {str(SOURCE.relative_to(ROOT)): EXPECTED_SHA}, 'source_count': 1,
          'all_public_queries': [query], 'query_count': 1, 'axioms': axioms,
          'scope_hash_count': len(tracked), 'before': before, 'after': after,
          'hashes_unchanged': before == after, 'forbidden_token_count': 0,
          'direct_import_objects': direct, 'runs': runs,
          'toolchain': subprocess.check_output([str(lean), '--version'], text=True).strip()}
(EVIDENCE / 'verification.json').write_text(json.dumps(record, indent=2) + '\n')
print('FINAL', passed, 'source 1; query 1;', len(tracked), 'scope hashes', flush=True)
raise SystemExit(0 if passed else 1)
