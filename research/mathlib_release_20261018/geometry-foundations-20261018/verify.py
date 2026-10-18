#!/usr/bin/env python3
"""Portable fresh-source / all-public-axiom check; no candidate cache reuse.

Default: obtain the pinned toolchain and dependency path through `lake env`.
Offline: pass --lean, --library-path and --mathlib-root explicitly.
This rebuilds the 13 bundle sources, not Mathlib or its dependency closure.
"""
from pathlib import Path
import argparse, datetime, hashlib, json, os, re, shutil, subprocess, sys, time

W = Path(__file__).resolve().parent

def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def check(condition, message):
    if not condition:
        raise SystemExit(message)

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument('--lean', help='Official Lean executable (required with --library-path)')
ap.add_argument('--library-path', action='append', help='Read-only dependency LEAN_PATH; repeat or use the OS path separator')
ap.add_argument('--mathlib-root', type=Path, help='Mathlib source checkout; its exact commit is verified')
ap.add_argument('--pin', choices=['baseline435', 'historical436'], default='baseline435')
ap.add_argument('--output', type=Path, help='New evidence directory; must not already exist')
a = ap.parse_args()
pins = json.loads((W/'PINS.json').read_text())
pin = pins[a.pin]
manifest = json.loads((W/'SOURCE_SHA256.json').read_text())
decls = json.loads((W/'DECLARATIONS.json').read_text())
modules = decls['module_order']
queries = decls['public_declarations']
check(len(modules) == 13 and len(queries) == 33, 'Unexpected source/declaration inventory')
check(set(manifest) == {m+'.lean' for m in modules}, 'Source manifest differs from module inventory')
for p,h in manifest.items():
    check(sha(W/p) == h, 'Frozen source changed: '+p)

# Check the complete distributed payload before and after the run. Generated
# verification outputs are deliberately not listed in this immutable manifest.
file_manifest = {}
for line in (W/'MANIFEST.sha256').read_text().splitlines():
    h,p = line.split('  ',1)
    check(not Path(p).is_absolute() and '..' not in Path(p).parts, 'Unsafe manifest path')
    file_manifest[p] = h

def check_payload():
    for p,h in file_manifest.items():
        check((W/p).is_file() and sha(W/p) == h, 'Payload changed: '+p)
check_payload()

baseenv = os.environ.copy()
baseenv.pop('LEAN_SYSROOT',None)
baseenv.pop('LEAN_SRC_PATH',None)
if a.library_path:
    check(a.lean is not None, '--lean is required with --library-path')
    lean = Path(a.lean).expanduser().resolve()
    paths = [Path(p).expanduser().resolve() for v in a.library_path for p in v.split(os.pathsep) if p]
    environment_mode = 'explicit read-only dependencies'
else:
    check(a.lean is None, 'Use --library-path when supplying --lean')
    check(shutil.which('lake') is not None, 'lake not found; set up the pinned project or use explicit offline options')
    child = subprocess.check_output(['lake','env',sys.executable,'-c',
        'import json,os;print(json.dumps(dict(LEAN_PATH=os.environ.get("LEAN_PATH",""))))'],
        cwd=W, env=baseenv, text=True)
    raw = json.loads(child)['LEAN_PATH']
    paths = []
    for p in raw.split(os.pathsep):
        if not p:
            continue
        q = (W/p).resolve()
        if q.is_relative_to(W) and not q.is_relative_to(W/'.lake/packages'):
            continue  # Exclude all existing objects of this package.
        paths.append(q)
    prefix = Path(subprocess.check_output(['lake','env','lean','--print-prefix'],cwd=W,env=baseenv,text=True).strip())
    lean = prefix/'bin'/('lean.exe' if os.name=='nt' else 'lean')
    environment_mode = 'lake env (candidate build paths removed)'
check(lean.is_file(), 'Lean executable does not exist')
for p in paths:
    check(p.is_dir(), 'Missing dependency directory: '+str(p))
    check(not any((p/(m+'.olean')).exists() for m in modules),
          'Dependency path contains a bundle target object (forbidden fallback): '+str(p))
version = subprocess.check_output([str(lean),'--version'],text=True).strip()
check('version '+pin['lean_version']+',' in version, 'Wrong toolchain for selected pin: '+version)
mathlib = a.mathlib_root.expanduser().resolve() if a.mathlib_root else W/'.lake/packages/mathlib'
mathlib_commit = None
mathlib_status = None
if mathlib.is_dir():
    mathlib_commit = subprocess.check_output(['git','-C',str(mathlib),'rev-parse','HEAD'],text=True).strip()
    check(mathlib_commit == pin['mathlib_commit'], 'Mathlib commit does not match '+a.pin+': '+mathlib_commit)
    mathlib_status = subprocess.check_output(['git','-C',str(mathlib),'status','--porcelain','--untracked-files=no'],text=True).strip()
    check(not mathlib_status, 'Tracked Mathlib sources differ from the selected commit')
else:
    check(a.mathlib_root is None, 'Supplied Mathlib source checkout is missing')

# Check only the actually direct Mathlib imports, not an unclaimed full closure.
direct = {}
for m in modules:
    text=(W/(m+'.lean')).read_text()
    # Strip comments for syntax checks without changing the released sources.
    s=re.sub(r'/\-.*?\-/','',text,flags=re.S)
    s=re.sub(r'--[^\n]*','',s)
    check(not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by)\b',s),'Forbidden proof token: '+m)
    for imp in re.findall(r'^(?:public\s+)?import\s+(\S+)',s,re.M):
        check(imp in modules or imp.startswith('Mathlib.'),'Non-Mathlib import: '+imp)
        if imp.startswith('Mathlib.'):
            f=Path(*imp.split('.')).with_suffix('.olean')
            ob=next((p/f for p in paths if (p/f).is_file()),None)
            check(ob is not None,'Missing direct Mathlib dependency: '+imp)
            direct[imp]={'object':str(ob),'sha256':sha(ob)}

out = (a.output.expanduser().resolve() if a.output else
       W/'verification'/datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S.%fZ'))
check(not out.exists(),'Evidence output already exists; use a new --output directory')
objects=out/'objects'
objects.mkdir(parents=True)
env=baseenv.copy()
env['LEAN_PATH']=os.pathsep.join([str(objects)]+[str(p) for p in paths])
runs=[]

def run(stage,p,output=None):
    cmd=[str(lean),'--root='+str(p.parent),str(p)]
    if output is not None:
        cmd+=['-o',str(output)]
    st=time.monotonic()
    q=subprocess.run(cmd,cwd=W,env=env,capture_output=True,text=True)
    log=q.stdout+q.stderr
    (out/(stage+'.log')).write_text(log)
    d={'stage':stage,'exit_code':q.returncode,'diagnostic_bytes':len(log.encode()),
       'warnings':log.count('warning:'),'seconds':round(time.monotonic()-st,3),'command':cmd}
    runs.append(d)
    (out/'runs.json').write_text(json.dumps(runs,indent=2)+'\n')
    print(stage,q.returncode,len(log.encode()),flush=True)
    check(q.returncode==0,'Failed '+stage+':\n'+log)
    return log

for m in modules:
    log=run(m,W/(m+'.lean'),objects/(m+'.olean'))
    check(not log,'Source diagnostics in '+m+':\n'+log)

inventory=out/'DeclarationInventory.lean'
inventory.write_text('import GeometryFoundations\nimport Applications\nopen Lean Elab Command in\nrun_cmd do\n'
    +'  let env ← getEnv\n  let targets : Array Name := #['+', '.join('`'+m for m in modules)+']\n'
    +'  for (n, _) in env.constants.toList do\n    if let some idx := env.getModuleIdxFor? n then\n'
    +'      let m := env.header.moduleNames[idx.toNat]!\n      if targets.contains m && !n.isInternalDetail && !isPrivateName n then\n'
    +'        liftIO <| IO.println s!"PUBLIC\\t{m}\\t{n}"\n')
ilog=run('DeclarationInventory',inventory)
actual=[l.split('\t')[2] for l in ilog.splitlines() if l.startswith('PUBLIC\t')]
check(len(actual)==len(queries) and set(actual)==set(queries),'Compiled public inventory differs from the 33 declarations')
audit=out/'AxiomAudit.lean'
audit.write_text('import GeometryFoundations\nimport Applications\n'+''.join('#print axioms '+n+'\n' for n in queries))
log=run('AxiomAudit',audit)
reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
check(reported==queries,'Axiom output omitted or changed a declared public theorem')
axioms=sorted({x.strip() for xs in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for x in xs.split(',') if x.strip()})
check(set(axioms)<={'propext','Classical.choice','Quot.sound'},'Nonstandard transitive axiom')
check(all(r['warnings']==0 for r in runs),'Unexpected diagnostic warning')
check_payload()
for d in direct.values():
    check(sha(d['object'])==d['sha256'],'A direct dependency object changed during verification')
report={'pass':True,'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'toolchain':version,'pin':a.pin,'expected_mathlib_commit':pin['mathlib_commit'],
    'verified_mathlib_commit':mathlib_commit,'mathlib_tracked_source_status':mathlib_status,
    'environment_mode':environment_mode,'source_count':13,'core_source_count':11,
    'public_count':33,'compiled_public_inventory':sorted(actual),'all_public_queries':queries,
    'axioms':axioms,'source_sha256':manifest,'payload_hashes_unchanged':True,
    'fresh_candidate_objects':True,'candidate_target_fallbacks':False,
    'dependency_scope':'Existing read-only pinned Mathlib/package caches reused; direct imports snapshotted. No whole-Mathlib source rebuild or full transitive dependency audit claimed.',
    'direct_mathlib_objects':direct,'lean_path':env['LEAN_PATH'],'runs':runs,
    'fresh_object_sha256':{p.name:sha(p) for p in objects.iterdir() if p.is_file()}}
(out/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
print('FINAL PASS: 13 fresh complete sources / 33 compiled public declarations / standard axioms only',flush=True)
print(str(out/'verification.json'),flush=True)
