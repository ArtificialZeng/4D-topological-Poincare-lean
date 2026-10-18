#!/usr/bin/env python3
"""Independent Mathlib-only review of the protected self-separation theorem."""
from pathlib import Path
import datetime, hashlib, json, os, re, shutil, subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FOUNDATIONS = ROOT / 'research/mathlib_foundations'
EVIDENCE = HERE / 'evidence_relative_self_separation_435'
OBJECTS = EVIDENCE / 'objects'
EVIDENCE.mkdir(exist_ok=True)
if OBJECTS.exists(): shutil.rmtree(OBJECTS)
OBJECTS.mkdir()
SOURCE = FOUNDATIONS / 'RelativeSelfSeparation.lean'
PREREQUISITE = FOUNDATIONS / 'CompactImmersion.lean'
EXPECTED_SHA = 'c29fb307a97e49f5d8ea7749cc5c801c2811fd5fc07ffc908fb82b6ed33653e1'
QUERY = 'IsCompact.exists_pos_self_separation_of_eqOn_protected'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(SOURCE) == EXPECTED_SHA
body = SOURCE.read_text()
assert re.findall(r'^theorem\s+([\w.]+)', body, re.M) == [QUERY]
assert not re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|set_option)\b', body)
assert re.findall(r'^public import (\S+)', body, re.M) == [
    'CompactImmersion', 'Mathlib.Topology.MetricSpace.Pseudo.Lemmas']
freeze = FOUNDATIONS / 'RelativeSelfSeparation-freeze.json'
author = FOUNDATIONS / 'relative-self-separation-435/verification.json'
assert json.loads(freeze.read_text())['status'] == 'final_author_pass_frozen'
assert json.loads(author.read_text())['pass']
BASE_ENV = FOUNDATIONS / 'environment.json'
paths = [p for p in json.loads(BASE_ENV.read_text())['LEAN_PATH'].split(':')
         if p and not Path(p).resolve().is_relative_to(FOUNDATIONS)]
assert all('Poincare' not in p and 'differential-geometry' not in p
           and '/core_reembedding' not in p for p in paths)
env = os.environ.copy(); env.pop('LEAN_SYSROOT', None)
env['LEAN_PATH'] = ':'.join([str(OBJECTS)] + paths)
environment = EVIDENCE / 'environment.json'
environment.write_text(json.dumps({'LEAN_PATH': env['LEAN_PATH'],
    'scope': 'Fresh prerequisite and reviewed module only; normal Mathlib packages and official toolchain cache, no prior foundation objects.'}, indent=2) + '\n')
audit = EVIDENCE / 'AxiomAudit.lean'
audit.write_text('import RelativeSelfSeparation\n#print axioms ' + QUERY + '\n#check @' + QUERY + '\n')
tracked = [SOURCE, PREREQUISITE, Path(__file__).resolve(), BASE_ENV, freeze, author,
           environment, audit]
hashes = lambda: {str(p.relative_to(ROOT)): sha(p) for p in tracked}
before = hashes(); runs = []
lean = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
for stage, source in [('CompactImmersion', PREREQUISITE),
                      ('RelativeSelfSeparation', SOURCE), ('all-public-axioms', audit)]:
    command = [str(lean), '--root=' + str(source.parent), str(source)]
    if source != audit: command += ['-o', str(OBJECTS / (source.stem + '.olean'))]
    result = subprocess.run(command, cwd=FOUNDATIONS, env=env,
                            text=True, capture_output=True)
    log = result.stdout + result.stderr
    (EVIDENCE / (stage + '.log')).write_text(log)
    runs.append({'stage': stage, 'command': command, 'exit_code': result.returncode,
                 'diagnostic_bytes': len(log.encode()), 'warnings': log.count('warning:')})
    print(stage, result.returncode, len(log.encode()), flush=True)
    if result.returncode: break
log = (EVIDENCE / 'all-public-axioms.log').read_text() if len(runs) == 3 else ''
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)", log, re.M)
axioms = sorted({a.strip() for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', log, re.S)
                 for a in group.split(',') if a.strip()})
after = hashes()
passed = len(runs) == 3 and all(r['exit_code'] == 0 and r['warnings'] == 0 for r in runs) \
    and all(r['diagnostic_bytes'] == 0 for r in runs[:2]) and reported == [QUERY] \
    and before == after and sha(SOURCE) == EXPECTED_SHA \
    and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'}
record = {'pass': passed, 'scope': 'Independent complete-source semantic review and fresh Lean4.35 own1/all1. CompactImmersion also freshly rebuilt as a prerequisite; normal Mathlib caches reused, no full dependency-closure rebuild or hash claim.',
          'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'sources': {str(SOURCE.relative_to(ROOT)): EXPECTED_SHA}, 'source_count': 1,
          'fresh_prerequisite': {str(PREREQUISITE.relative_to(ROOT)): sha(PREREQUISITE)},
          'all_public_queries': [QUERY], 'query_count': 1, 'axioms': axioms,
          'scope_hash_count': len(tracked), 'before': before, 'after': after,
          'hashes_unchanged': before == after, 'forbidden_token_count': 0,
          'runs': runs, 'toolchain': subprocess.check_output([str(lean), '--version'], text=True).strip()}
(EVIDENCE / 'verification.json').write_text(json.dumps(record, indent=2) + '\n')
print('FINAL', passed, 'own source 1; query 1;', len(tracked), 'scope hashes', flush=True)
raise SystemExit(0 if passed else 1)
