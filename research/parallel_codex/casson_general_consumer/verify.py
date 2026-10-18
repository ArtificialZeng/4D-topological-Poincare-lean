"""Fresh complete-source gate; never writes outside this consumer directory."""
from pathlib import Path
import hashlib,json,os,re,subprocess,time,sys
W=Path(__file__).resolve().parent
CFG=json.loads((W/'environment.json').read_text())
E=W/'evidence'; O=E/'fresh-objects'; L=E/'fresh-logs'
O.mkdir(exist_ok=True); L.mkdir(exist_ok=True)
ROOT=W.parent/'casson_finite_standard_pair'
CORE=['FinitePairTrace','FiniteFamilyReplacement','CappedChildrenReplacement','ExplicitZeroChildComparison']
JOBS=[(ROOT,'FinitePairFromSphere'),(ROOT,'ActualFiniteStandardPair')]+[(W,n) for n in CORE+['AxiomAudit','IntegrationAudit']]

def sha(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  while b:=f.read(1024*1024): h.update(b)
 return h.hexdigest()

before={str(d/(n+'.lean')):sha(d/(n+'.lean')) for d,n in JOBS}
paths=[str(O)]+[p for p in CFG['LEAN_PATH'].split(':') if p!=str(W/'objects')]
env=os.environ.copy();env['LEAN_PATH']=':'.join(paths)
cfg=dict(CFG,LEAN_PATH=env['LEAN_PATH'])
(E/'fresh-environment.json').write_text(json.dumps(cfg,indent=2)+'\n')
if '--audit-only' in sys.argv:
 runs=json.loads((E/'fresh-runs.json').read_text())
 assert len(runs)==len(JOBS)
 for run in runs:
  assert run['exit_code']==0
  assert sha(Path(run['source']))==run['source_sha256']
else:
 runs=[]
 for d,n in JOBS:
  t=time.monotonic(); src=d/(n+'.lean')
  cmd=[CFG['tool'],'--root='+str(d),str(src),'-o',str(O/(n+'.olean'))]
  p=subprocess.run(cmd,cwd=CFG['cwd'],env=env,capture_output=True,text=True)
  log=p.stdout+p.stderr; (L/(n+'.log')).write_text(log)
  run={'module':n,'source':str(src),'source_sha256':before[str(src)],'command':cmd,'exit_code':p.returncode,'diagnostic_bytes':len(log.encode()),'elapsed_seconds':round(time.monotonic()-t,3)}
  runs.append(run); (E/'fresh-runs.json').write_text(json.dumps(runs,indent=2)+'\n')
  print('BUILD',n,p.returncode,len(log.encode()),flush=True)
  assert p.returncode==0,log
  assert not re.search(r':\d+:\d+: (?:warning|error)',log),log
  if n not in ['AxiomAudit','IntegrationAudit']: assert not log,log
text=(L/'AxiomAudit.log').read_text()
queries=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text,re.S)
queries += [(n,'') for n in re.findall(r"'([^']+)' does not depend on any axioms",text)]
expected=(E/'public-declarations.txt').read_text().splitlines()
assert len(queries)==len(expected)+2,(len(queries),len(expected))
assert {n for n,_ in queries}==set(expected+['Poincare4D.CassonFiniteStandardPair.finite_pair_of_sphere_standardization','Poincare4D.CassonFiniteStandardPair.exists_actual_finite_standard_pair'])
allowed={'propext','Classical.choice','Quot.sound'}
for n,axs in queries: assert {a.strip() for a in axs.split(',') if a.strip()}<=allowed,(n,axs)
imports=(L/'IntegrationAudit.log').read_text()
assert 'PRIVATE_COUNT 4' in imports
names=re.findall(r'^IMPORT (\S+)\s*$',imports,re.M)
assert names
manifest=[]
for i,n in enumerate(names):
 rel=Path(*n.split('.')).with_suffix('.olean')
 selected=next((Path(p)/rel for p in paths if (Path(p)/rel).is_file()),None)
 assert selected is not None,n
 entries=[]
 for file in [selected,Path(str(selected)+'.private'),Path(str(selected)+'.server'),selected.with_suffix('.ir')]:
  if file.exists(): entries.append({'path':str(file),'realpath':str(file.resolve()),'bytes':file.stat().st_size,'sha256':sha(file)})
 manifest.append({'module':n,'artifacts':entries,'fresh_this_gate':str(selected).startswith(str(O))})
 if (i+1)%1000==0: print('INPUTS_HASHED',i+1,flush=True)
(E/'imported-artifacts.json').write_text(json.dumps(manifest,indent=2)+'\n')
after={s:sha(Path(s)) for s in before}
assert before==after
for n in CORE:
 assert not re.search(r'\b(?:sorry|admit|axiom)\b',(W/(n+'.lean')).read_text()),n
version=subprocess.run([CFG['tool'],'--version'],capture_output=True,text=True,check=True).stdout.strip()
summary={'status':'PASS','toolchain':version,'lean_executable':CFG['tool'],'lean_executable_sha256':sha(Path(CFG['tool'])),'complete_fresh_mathematical_sources':6,'own_mathematical_sources':CORE,'fresh_upstream_sources':['FinitePairFromSphere','ActualFiniteStandardPair'],'public_axiom_queries':len(queries),'own_public_axiom_queries':len(expected),'private_helpers_checked':4,'allowed_axioms':sorted(allowed),'imported_module_count':len(names),'artifact_count':sum(len(x['artifacts']) for x in manifest),'source_hashes_unchanged':before==after,'source_sha256':before,'limits':'Author consumer gate only. Torus dependency overlay and older caches reused, not independently rebuilt or peer-reviewed here. Fresh finite source build does not replace independent acceptance. General relative consumer explicitly takes arbitrary-kink block maps H, full-trace t, hmark and hhost. Only the one-kink instance supplies them from the finite theorem. No arbitrary Casson or original Poincare theorem claimed.'}
(E/'verification.json').write_text(json.dumps(summary,indent=2)+'\n')
print('FINAL PASS',len(queries),'public queries;',len(names),'imported modules;',summary['artifact_count'],'artifacts',flush=True)
