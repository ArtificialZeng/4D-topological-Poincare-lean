from pathlib import Path
import hashlib, json, os, re, subprocess

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
AUTHOR = ROOT / 'research/mathlib_foundations'
EVIDENCE = HERE / 'evidence_proper_self_intersections_435'
OBJECTS = EVIDENCE / 'objects'
OBJECTS.mkdir(parents=True, exist_ok=True)
OLD_OBJECTS = HERE / 'evidence_self/objects'
SOURCE = AUTHOR / 'ProperSelfIntersections.lean'
LEAN = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
queries = re.findall(r'^\s*theorem\s+([\w.]+)', SOURCE.read_text(), re.M)
assert queries == ['IsProperMap.finite_doubleValues_of_injective_fderiv_difference']
environment = AUTHOR / 'environment.json'
paths = [str(OBJECTS), str(OLD_OBJECTS)] + [p for p in
    json.loads(environment.read_text())['LEAN_PATH'].split(':') if Path(p) != AUTHOR]
assert not any('differential-geometry' in p or 'Poincare' in p or Path(p) == AUTHOR for p in paths)
env = os.environ.copy(); env['LEAN_PATH'] = ':'.join(paths)
mathlib = ROOT / 'stable435/formal/.lake/packages/mathlib'
native = Path('Mathlib/Topology/Maps/Proper/Basic')
tracked = [SOURCE, AUTHOR / 'ProperSelfIntersections-freeze.json', environment,
           Path(__file__).resolve(), HERE / 'evidence_self/verification.json',
           mathlib / native.with_suffix('.lean')]
tracked += [mathlib / name for name in ['lean-toolchain','lake-manifest.json','lakefile.lean']]
for module in ['FiniteRegularFiber','CompactSelfIntersections']:
    tracked.append(AUTHOR / (module + '.lean'))
    for suffix in ['.olean','.olean.private','.olean.server','.ir','.ir.sig']:
        p = OLD_OBJECTS / (module + suffix)
        if p.is_file(): tracked.append(p)
for suffix in ['.olean','.olean.private','.olean.server','.ir','.ir.sig']:
    p = Path(str(mathlib / '.lake/build/lib/lean' / native) + suffix)
    if p.is_file(): tracked.append(p)
tracked = list(dict.fromkeys(tracked))
before = {str(p.relative_to(ROOT)):sha(p) for p in tracked}
runs = []
def run(name,args):
    log = EVIDENCE / (name + '.log'); command = [str(LEAN)] + args
    with log.open('w') as f:
        result = subprocess.run(command,env=env,cwd=ROOT/'stable435/formal',stdout=f,stderr=subprocess.STDOUT)
    runs.append({'name':name,'command':command,'exit_code':result.returncode,
                 'log_bytes':log.stat().st_size,'log':str(log.relative_to(ROOT))})
    print(name,result.returncode,log.stat().st_size,flush=True)
    return result.returncode == 0
compiled = run('ProperSelfIntersections',['--root='+str(AUTHOR),'-o',
    str(OBJECTS/'ProperSelfIntersections.olean'),str(SOURCE)])
audit = EVIDENCE/'AxiomAudit.lean'
audit.write_text('import ProperSelfIntersections\n' + ''.join(
    '#print axioms '+q+'\n#check @'+q+'\n' for q in queries))
audited = compiled and run('AxiomAudit',['--root='+str(EVIDENCE),str(audit)])
text = (EVIDENCE/'AxiomAudit.log').read_text() if audited else ''
axioms = sorted(set(a.strip() for s in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',text,re.S)
                    for a in s.split(',') if a.strip()))
after = {str(p.relative_to(ROOT)):sha(p) for p in tracked}
freeze = json.loads((AUTHOR/'ProperSelfIntersections-freeze.json').read_text())
freeze_match = freeze['sources'][str(SOURCE.relative_to(ROOT))] == sha(SOURCE)
record = {'scope':'Independent fresh Lean4.35 own1/all1 only; reuses previously independently fresh-built CompactSelfIntersections and FiniteRegularFiber peer objects plus cached Mathlib. No recursive dependency rebuild or 4.36 peer claim.',
    'source_count':1,'sources':{str(SOURCE.relative_to(ROOT)):sha(SOURCE)},'public_count':1,
    'all_public_queries':queries,'axioms':axioms,'runs':runs,'lean_path':env['LEAN_PATH'],
    'toolchain':subprocess.check_output([str(LEAN),'--version'],text=True).strip(),
    'reused_peer_prerequisite_evidence':'research/mathlib_foundations_peer_review/evidence_self/verification.json',
    'tracked_hash_count':len(tracked),'before':before,'after':after,
    'hashes_unchanged':before==after,'freeze_match':freeze_match,
    'pass':compiled and audited and runs[0]['log_bytes']==0 and before==after and freeze_match
      and len(re.findall(r'depends on axioms:',text))==1
      and set(axioms)<={'propext','Classical.choice','Quot.sound'}}
(EVIDENCE/'verification.json').write_text(json.dumps(record,indent=2)+'\n')
print('FINAL',record['pass'],flush=True)
raise SystemExit(0 if record['pass'] else 1)
