#!/usr/bin/env python3
"""Fresh own complete source/public check; old normal caches explicitly reused."""
from pathlib import Path
import datetime, hashlib, json, os, re, shutil, subprocess

WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[2]
SOURCE = WORK / 'CoreCollarAbsorption.lean'
EV = WORK / 'evidence'
OBJ = EV / 'objects'
EV.mkdir(exist_ok=True)
if OBJ.exists(): shutil.rmtree(OBJ)
OBJ.mkdir()
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
initial = sha(SOURCE)
body = re.sub(r'/\-.*?\-/', '', SOURCE.read_text(), flags=re.S)
names = re.findall(r'^(?:theorem|lemma|def|abbrev|instance|structure)\s+(\w+)', body, re.M)
assert names == ['exists_centered_absorption'], names
assert not re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|implemented_by)\b', body)
queries = ['Poincare4D.CoreCollarAbsorption.' + n for n in names]
base = [p for p in json.loads((WORK / 'environment.json').read_text())['LEAN_PATH'].split(':')
        if Path(p).resolve() != WORK]
assert all('/research/' not in p for p in base)
assert all(not (Path(p) / 'CoreCollarAbsorption.olean').exists() for p in base)
env = os.environ.copy()
env.pop('LEAN_SYSROOT', None)
env['LEAN_PATH'] = ':'.join([str(OBJ)] + base)
audit = EV / 'AxiomAudit.lean'
audit.write_text('import CoreCollarAbsorption\n' +
                 ''.join('#print axioms ' + q + '\n' for q in queries))
effective = EV / 'environment.json'
effective.write_text(json.dumps({'LEAN_PATH': env['LEAN_PATH'],
    'scope': 'Fresh own1; normal canonical527/reference/package/toolchain caches only for earlier sources. No other research proof object prefix and no own author fallback.'}, indent=2) + '\n')
tracked = [SOURCE, WORK / 'environment.json', Path(__file__).resolve(), audit, effective]
modules = ['Poincare4D.ChartDiskCore', 'Poincare4D.DiskEmbeddingRetraction',
    'Poincare4D.MappingCylinderFreeEndHEP',
    'DifferentialGeometry.Topology.Collar.Attachment',
    'DifferentialGeometry.Topology.Collar.AttachmentRescaling',
    'DifferentialGeometry.Topology.Order.IntervalPush',
    'DifferentialGeometry.Topology.Manifold.ChartDisk.Construction']
resolved = {}
for module in modules:
    relative = Path(*module.split('.'))
    obj = next(Path(p) / relative.with_suffix('.olean') for p in base
               if (Path(p) / relative.with_suffix('.olean')).is_file())
    directory = 'stable435/formal' if module.startswith('Poincare4D.') else 'stable435/differential-geometry'
    source = ROOT / directory / relative.with_suffix('.lean')
    assert source.is_file()
    tracked += [source,obj]
    resolved[module] = str(obj.relative_to(ROOT))
hashes = lambda: {str(p.relative_to(ROOT)): sha(p) for p in tracked}
before = hashes()
(EV/'hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
lean = ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
runs = []
for label, source in [('whole-source',SOURCE),('all-public-axioms',audit)]:
    cmd = [str(lean),'--root='+str(source.parent),str(source)]
    if source == SOURCE: cmd += ['-o',str(OBJ/'CoreCollarAbsorption.olean')]
    result = subprocess.run(cmd,cwd=ROOT/'stable435/formal',env=env,capture_output=True,text=True)
    log = result.stdout + result.stderr
    (EV/(label+'.log')).write_text(log)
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
    'scope':'Author fresh own1/all1 scoped official4.35. Seven direct/critical earlier normal source/object caches plus own configs tracked, not a full import-closure rebuild. No core recognition or core contractibility assumed; actual concentric chart annulus and mapping-cylinder absorption constructed.',
    'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'toolchain':subprocess.check_output([str(lean),'--version'],text=True).strip()}
(EV/'verification.json').write_text(json.dumps(record,indent=2)+'\n')
if passed:
    (WORK/'source-freeze.json').write_text(json.dumps({'status':'final_author_pass_frozen',
        'sources':record['sources'],'public_count':len(queries),
        'all_public_queries':queries,'evidence':'evidence/verification.json'},indent=2)+'\n')
print('FINAL',passed,initial,flush=True)
raise SystemExit(0 if passed else 1)
