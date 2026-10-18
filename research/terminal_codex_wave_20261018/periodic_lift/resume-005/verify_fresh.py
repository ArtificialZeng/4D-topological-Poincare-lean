from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime
import hashlib,json,os,re,subprocess,time,traceback,sys
R=Path(__file__).resolve().parent
W=R.parent
A=W.parent/'casson_whitehead_geometry/resume-003'
C=json.loads((R/'environment.json').read_text())
BASE=[Path(p) for p in C['LEAN_PATH'].split(':')[1:]]
OBJ=R/'objects'
MODS=['SignedClaspCurve','SignedClaspTube','SignedClaspDiagram','SignedClaspConsumer','SignedClaspFraming','Audit003']
ROOT=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
ENV=os.environ.copy()
ENV.pop('LEAN_SYSROOT',None);ENV.pop('LEAN_SRC_PATH',None)
ENV['LEAN_PATH']=C['LEAN_PATH']
ENV['PATH']=str(Path(C['tool']).parent)+':'+ENV.get('PATH','')
RESUME = "--resume-audit" in sys.argv
runs=json.loads((R/"runs.json").read_text()) if RESUME else []
def save(name,value): (R/name).write_text(json.dumps(value,ensure_ascii=False,indent=2)+'\n')
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
 return h.hexdigest()
def snapshots(paths):
 with ThreadPoolExecutor(max_workers=6) as ex:
  return dict(ex.map(lambda f:(str(f),sha(f)),sorted(set(map(Path,paths)))))
def progress(status,milestone):
 j=json.loads((R/'progress.json').read_text());j.update({'status':status,'milestone':milestone,'updated':datetime.now().astimezone().isoformat()});save('progress.json',j)
def run(stage,source,root):
 cmd=[C['tool'],'--root='+str(root),str(source),'-o',str(OBJ/(stage+'.olean'))]
 start=time.monotonic();p=subprocess.run(cmd,cwd=C['cwd'],env=ENV,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 (R/(stage+'.log')).write_text(p.stdout)
 row={'stage':stage,'command':cmd,'cwd':C['cwd'],'exit_code':p.returncode,'seconds':time.monotonic()-start,'diagnostic_bytes':len(p.stdout.encode()),'source_sha256':sha(source)}
 if p.returncode==0:row['object_sha256']=sha(OBJ/(stage+'.olean'))
 runs.append(row);save('runs.json',runs)
 print(stage,p.returncode,len(p.stdout.encode()),flush=True)
 if p.returncode:raise RuntimeError(p.stdout[-16000:])
 if stage in MODS:assert p.stdout=='',p.stdout
try:
 if not RESUME:
  assert all(not (OBJ/(m+'.olean')).exists() for m in MODS),'Targets must start absent'
  assert all(not (b/(m+'.olean')).exists() for b in BASE for m in MODS)
  assert all(not b.is_relative_to(A) for b in BASE)
  manifest=json.loads((A/'source-sha256.json').read_text())
  for f,h in manifest.items():
   assert sha(A/f)==h,f
   s=(A/f).read_text()
   assert not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by|partial)\b',s),f
  save('source-sha256.json',{f:sha(A/f) for f in manifest})
  version=subprocess.run([C['tool'],'--version'],check=True,capture_output=True,text=True).stdout.strip()
  (R/'lean-version.txt').write_text(version+'\n')
  run('PriorLoader005',R/'PriorLoader005.lean',R)
  prior={j['module']:{'selected_path':j['selected_path'],'resolved_path':str(Path(j['selected_path']).resolve())} for j in json.loads((R/'prior-loader-paths.json').read_text())}
  assert all(m not in prior for m in MODS)
  tracked=set()
  source_roots=[ROOT/'stable435/formal',ROOT/'stable435/formal/.lake/packages/mathlib',ROOT/'stable435/differential-geometry',ROOT/'toolchains/lean-4.35.0-darwin_aarch64/src/lean',ROOT/'toolchains/lean-4.35.0-darwin_aarch64/src/lean/lake']
  for b in BASE:
   if '.lake' in b.parts:source_roots.append(b.parents[3])
  for m,d in prior.items():
   f=Path(d['selected_path']);assert any(f.is_relative_to(b) for b in BASE),(m,f)
   tracked.add(f);tracked.update(g for g in f.parent.glob(f.name+'*') if g.is_file())
   d['sha256']=sha(f)
   rel=Path(*m.split('.')).with_suffix('.lean')
   for root in source_roots:
    src=root/rel
    if src.is_file():tracked.add(src);break
  for root in source_roots[:3]:
   for name in ['lean-toolchain','lakefile.lean','lakefile.toml','lake-manifest.json']:
    f=root/name
    if f.is_file():tracked.add(f)
  tracked.add(Path(C['tool']));tracked.add(Path(C['native_base_config']))
  tracked.update(A/f for f in manifest)
  direct=json.loads((A/'evidence/final/direct-prerequisites.json').read_text())
  for d in direct.values():tracked.add(Path(d['source']));tracked.add(Path(d['selected_object']))
  save('prior-loader.json',prior)
  before=snapshots(tracked);save('hashes-before.json',before)
  progress('fresh_whole_compilation',f'Independent native loader captured {len(prior)} modules; {len(before)} source/object/config/cache hashes; fresh whole target builds starting')
  print('Before:',len(prior),'native modules;',len(before),'tracked hashes',flush=True)
  for m in MODS:
   run(m,A/(m+'.lean'),A)
   progress('fresh_whole_compilation','Whole source compiled cleanly: '+m)
 else:
  prior=json.loads((R/'prior-loader.json').read_text())
  before=json.loads((R/'hashes-before.json').read_text())
  tracked=set(map(Path,before))
  version=(R/'lean-version.txt').read_text().strip()
  manifest=json.loads((R/'source-sha256.json').read_text())
  for f,h in manifest.items():assert sha(A/f)==h,f
  for m in MODS:
   row=next(row for row in runs if row['stage']==m)
   assert row['exit_code']==0 and row['diagnostic_bytes']==0
   assert sha(OBJ/(m+'.olean'))==row['object_sha256'],m
  progress('native_axiom_census','All six complete fresh builds preserved; resuming independent auditor after correcting its native API namespace')
 run('IndependentAudit005',R/'IndependentAudit005.lean',R)
 census=json.loads((R/'compiled-declarations.json').read_text());assert census['all_pass']
 actual={j['module']:{'selected_path':j['selected_path'],'resolved_path':str(Path(j['selected_path']).resolve())} for j in json.loads((R/'actual-loader-paths.json').read_text())}
 for m,d in actual.items():
  selected=Path(d['selected_path'])
  d['sha256']=sha(selected)
  if m in MODS:assert selected==OBJ/(m+'.olean'),(m,selected)
  else:
   assert m in prior,(m,selected)
   assert d['resolved_path']==prior[m]['resolved_path'],(m,d,prior[m])
   assert d['sha256']==prior[m]['sha256'],m
 assert set(actual)==set(prior)|set(MODS)
 for m in MODS:assert any(j['module']==m for j in census['modules'])
 save('actual-loader.json',actual)
 after=snapshots(tracked);save('hashes-after.json',after)
 assert before==after,'A tracked prerequisite/source/config/cache changed'
 for name in ['author-before.json','previous-worker-before.json']:
  old=json.loads((R/name).read_text());new=snapshots(map(Path,old));assert old==new,name
  save(name.replace('before','after'),new)
 summary={'pass':True,'whole_sources':MODS,'whole_source_count':6,'zero_diagnostics':True,'all_compiled_declarations':census['declaration_count'],'module_counts':{m['module']:m['declaration_count'] for m in census['modules']},'target_modules_select_own_fresh_objects':True,'author_target_objects_excluded':True,'native_before_module_count':len(prior),'actual_loader_module_count':len(actual),'all_native_loader_selections_and_hashes_unchanged':True,'tracked_hash_count':len(before),'source_object_config_cache_hashes_unchanged':True,'author_artifacts_unchanged':True,'previous_worker_outputs_unchanged':True,'toolchain':version,'runs':runs}
 save('fresh-build-verification.json',summary)
 progress('mathematical_review_finalization',f'All six whole sources compiled cleanly; complete census passed {census["declaration_count"]} declarations; all loader and preservation checks pass')
 print('FRESH AUDIT PASS',census['declaration_count'],flush=True)
except Exception:
 save('fresh-build-verification.json',{'pass':False,'error':traceback.format_exc(),'runs':runs})
 progress('verification_error','Independent verification encountered an error; inspect fresh-build-verification.json')
 raise
