#!/usr/bin/env python3
"""Author fresh official435 gate for one actual complement calibration."""
from pathlib import Path
import datetime, hashlib, json, os, re, shutil, subprocess

WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[2]
SOURCE = WORK / 'ZeroKinkCoreComplement.lean'
EV = WORK / 'evidence'
OBJ = EV / 'objects'
EV.mkdir(exist_ok=True)
if OBJ.exists(): shutil.rmtree(OBJ)
OBJ.mkdir()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
initial = sha(SOURCE)
body = re.sub(r'/\-.*?\-/', '', SOURCE.read_text(), flags=re.S)
names = re.findall(r'^(?:theorem|lemma|def|abbrev|instance|structure)\s+(\w+)', body, re.M)
assert len(names) == 13, names
assert not re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b', body)
queries = ['Poincare4D.Reembedding44.ZeroKinkCoreComplement.' + n for n in names]
base = [p for p in json.loads((WORK / 'environment.json').read_text())['LEAN_PATH'].split(':')
        if Path(p).resolve() != WORK]
assert all('/research/' not in p for p in base)
assert all(not (Path(p) / 'ZeroKinkCoreComplement.olean').exists() for p in base)
env = os.environ.copy()
env.pop('LEAN_SYSROOT', None)
env['LEAN_PATH'] = ':'.join([str(OBJ)] + base)
audit = EV / 'AxiomAudit.lean'
audit.write_text('import ZeroKinkCoreComplement\n' +
                 ''.join('#print axioms ' + q + '\n' for q in queries))
effective = EV / 'environment.json'
effective.write_text(json.dumps({'LEAN_PATH': env['LEAN_PATH'],
    'scope': 'Fresh own1 object and public queries; all older proof objects are normal canonical527/reference/package/toolchain caches, not rebuilt.'}, indent=2) + '\n')
tracked = [SOURCE, WORK / 'environment.json', Path(__file__).resolve(), audit, effective]
resolved = {}
for module in ['FiniteKinkCoreRange','FiniteKinkCore','FiniteKinkQuotient',
               'FiniteKinkRetraction','FiniteKinkPorts','PuncturedNormalWinding']:
    relative = Path('Poincare4D') / (module + '.olean')
    obj = next(Path(p) / relative for p in base if (Path(p) / relative).is_file())
    source = ROOT / 'stable435/formal/Poincare4D' / (module + '.lean')
    tracked += [source,obj]
    resolved[module] = str(obj.relative_to(ROOT))
hashes = lambda: {str(p.relative_to(ROOT)): sha(p) for p in tracked}
before = hashes()
(EV / 'hashes-before.json').write_text(json.dumps(before, indent=2) + '\n')
lean = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
runs = []
for label, source in [('whole-source',SOURCE),('all-public-axioms',audit)]:
    cmd = [str(lean),'--root='+str(source.parent),str(source)]
    if source == SOURCE: cmd += ['-o',str(OBJ / 'ZeroKinkCoreComplement.olean')]
    result = subprocess.run(cmd,cwd=ROOT/'stable435/formal',env=env,capture_output=True,text=True)
    log = result.stdout + result.stderr
    (EV / (label+'.log')).write_text(log)
    runs.append({'stage':label,'command':cmd,'exit_code':result.returncode,
                 'diagnostic_bytes':len(log.encode()),'warnings':log.count('warning:')})
    print(label,result.returncode,len(log.encode()),flush=True)
    if result.returncode:
        print(log,flush=True)
        break
log = (EV/'all-public-axioms.log').read_text() if len(runs)==2 else ''
reported = re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
axioms = sorted({a.strip() for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log,re.S)
                 for a in group.split(',') if a.strip()})
after = hashes()
(EV/'hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
passed = len(runs)==2 and all(r['exit_code']==0 and r['warnings']==0 for r in runs) \
    and runs[0]['diagnostic_bytes']==0 and reported==queries and before==after \
    and sha(SOURCE)==initial and set(axioms)<={'propext','Classical.choice','Quot.sound'}
record = {'pass':passed,'source_count':1,'sources':{str(SOURCE.relative_to(ROOT)):initial},
    'all_public_queries':queries,'query_count':len(queries),'axioms':axioms,'runs':runs,
    'scope_hash_count':len(tracked),'hashes_unchanged':before==after,
    'cached_prerequisites':resolved,'author_object_fallbacks':[],
    'scope':'Author fresh own1/all13 scoped official4.35; immediate source-object/config hashes only. No full recursive source or object rebuild. Zero-kink core complement and actual meridian calibration only; not Lemma4.1, reembedding4.4, or Casson standardness.',
    'full_reembedding_44_proved':False,
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'toolchain':subprocess.check_output([str(lean),'--version'],text=True).strip()}
(EV/'verification.json').write_text(json.dumps(record,indent=2)+'\n')
if passed:
    (WORK/'source-freeze.json').write_text(json.dumps({'status':'final_author_pass_frozen',
        'sources':record['sources'],'public_query_count':len(queries),
        'scope':record['scope']},indent=2)+'\n')
print('FINAL',passed,initial,flush=True)
raise SystemExit(0 if passed else 1)
