from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime
import hashlib,json,os,re,subprocess,time,traceback
R=Path(__file__).resolve().parent
ROOT=R.parents[3]
E=json.loads((R/'environment.json').read_text())
NATIVE=ROOT/'research/parallel_codex/edwards_kirby_periodization/cylinder-strip-development/environment.json'
FROZEN=ROOT/'research/parallel_codex/edwards_kirby_periodization/radial-fixed-independent'
SOURCES=ROOT/'research/parallel_codex/edwards_kirby_periodization'
OBJ=Path(E['own_objects'])
MATH=['MultiCoordinateBlock','MultiCoordinateSupportedFamily']
AUDIT=['PriorLoader006','AllDeclarations006']
PREFIXES=[Path(p) for p in E['LEAN_PATH'].split(':')]
ENV=os.environ.copy()
ENV.pop('LEAN_SYSROOT',None);ENV.pop('LEAN_SRC_PATH',None)
ENV['LEAN_PATH']=E['LEAN_PATH']
ENV['PATH']=str(Path(E['tool']).parent)+':'+ENV.get('PATH','')
runs=[]
def save(name,x): (R/name).write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n')
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''): h.update(b)
 return h.hexdigest()
def snapshot(paths):
 with ThreadPoolExecutor(max_workers=6) as ex:
  return dict(ex.map(lambda p:(str(p),sha(p)),sorted(set(map(Path,paths)))))
def progress(status,milestone):
 j=json.loads((R/'progress.json').read_text())
 j.update(status=status,milestone=milestone,updated=datetime.now().astimezone().isoformat(),model='gpt-6.1-sol',model_reasoning_effort='max')
 save('progress.json',j)
def run(stage,src,stdin=False):
 cmd=[E['tool'],'--root='+str(R)]
 cmd+=['--stdin'] if stdin else [str(src),'-o',str(OBJ/(stage+'.olean'))]
 start=time.monotonic()
 p=subprocess.run(cmd,cwd=E['cwd'],env=ENV,input=src.read_text() if stdin else None,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 (R/(stage+'.log')).write_text(p.stdout)
 row={'stage':stage,'command':cmd,'cwd':E['cwd'],'exit_code':p.returncode,'seconds':time.monotonic()-start,'diagnostic_bytes':len(p.stdout.encode()),'source':str(src),'source_sha256':sha(src)}
 if not stdin and p.returncode==0:
  row.update(object=str(OBJ/(stage+'.olean')),object_sha256=sha(OBJ/(stage+'.olean')))
 runs.append(row);save('runs.json',runs)
 print(stage,p.returncode,len(p.stdout.encode()),flush=True)
 if p.returncode:raise RuntimeError(p.stdout[-20000:])
 if stage in MATH or stage=='PriorLoader006': assert not p.stdout,p.stdout
 assert 'warning:' not in p.stdout,p.stdout
 return row
try:
 assert E['tool']==json.loads(NATIVE.read_text())['tool']
 assert E['LEAN_PATH']==str(OBJ)+':'+str(FROZEN/'objects')+':'+json.loads(NATIVE.read_text())['LEAN_PATH']
 assert PREFIXES[0]==OBJ
 for m in MATH+AUDIT:
  assert all(not (b/(m+'.olean')).exists() for b in PREFIXES[1:]),m
 version=subprocess.run([E['tool'],'--version'],check=True,capture_output=True,text=True).stdout.strip()
 assert 'version 4.35.0' in version
 (R/'lean-version.txt').write_text(version+'\n')
 source_hashes={m+'.lean':sha(R/(m+'.lean')) for m in MATH+AUDIT}
 source_hashes.update({f:sha(R/f) for f in ['compile.py','verify_final.py','census-closure-input.lean.txt','environment.json']})
 save('source-sha256.json',source_hashes)
 for m in MATH:
  text=(R/(m+'.lean')).read_text()
  assert not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by|partial)\b',text),m
 run('PriorLoader006',R/'PriorLoader006.lean')
 prior={j['module']:{'selected_path':j['selected_path'],'resolved_path':str(Path(j['selected_path']).resolve())} for j in json.loads((R/'prior-loader-paths.json').read_text())}
 assert all(m not in prior for m in MATH+AUDIT)
 accepted=json.loads((FROZEN/'verification.json').read_text())
 radial_src=SOURCES/'RadialFixedExterior.lean'
 radial_obj=Path(prior['RadialFixedExterior']['selected_path'])
 assert radial_obj==FROZEN/'objects/RadialFixedExterior.olean'
 assert sha(radial_src)==accepted['sources']['RadialFixedExterior']['sha256']
 accepted_radial=next(r for r in accepted['runs'] if r['stage']=='RadialFixedExterior')
 assert sha(radial_obj)==accepted_radial['object_sha256']
 tracked=set()
 source_roots=[ROOT/'stable435/formal',ROOT/'stable435/formal/.lake/packages/mathlib',ROOT/'stable435/differential-geometry',ROOT/'toolchains/lean-4.35.0-darwin_aarch64/src/lean',ROOT/'toolchains/lean-4.35.0-darwin_aarch64/src/lean/lake']
 for b in PREFIXES[2:]:
  if '.lake' in b.parts:source_roots.append(b.parents[3])
 source_roots=list(dict.fromkeys(source_roots))
 missing_sources=[]
 for m,d in prior.items():
  f=Path(d['selected_path'])
  assert any(f.is_relative_to(b) for b in PREFIXES[1:]),(m,f)
  tracked.add(f)
  tracked.update(g for g in f.parent.glob(f.stem+'.*') if g.is_file())
  d['sha256']=sha(f)
  if m=='RadialFixedExterior':src=radial_src
  else:
   rel=Path(*m.split('.')).with_suffix('.lean')
   src=next((root/rel for root in source_roots if (root/rel).is_file()),None)
  if src:
   tracked.add(src);d['source']=str(src);d['source_sha256']=sha(src)
  else:missing_sources.append(m)
 for root in source_roots:
  for name in ['lean-toolchain','lakefile.lean','lakefile.toml','lake-manifest.json']:
   f=root/name
   if f.is_file():tracked.add(f)
 tracked.update([Path(E['tool']),NATIVE,FROZEN/'verification.json',radial_src,
   SOURCES/'SupportedSlabFamily.lean',
   R.parent.parent/'parametric_compactification/HandleSlabIdentityExtension.lean'])
 tracked.update(R/f for f in source_hashes)
 save('prior-loader.json',prior);save('missing-native-source-paths.json',missing_sources)
 before=snapshot(tracked);save('hashes-before.json',before)
 old=json.loads((R/'previous-before.json').read_text())
 assert old==snapshot(old),'Previously frozen worker output changed before final gate'
 progress('fresh_whole_build',f'Native prerequisite loader resolved {len(prior)} modules, accepted radial prerequisite checked, {len(before)} source/object/config/cache SHA snapshots recorded; fresh two-source build starting')
 print('Before:',len(prior),'modules;',len(before),'hashes;',len(missing_sources),'without installed sources',flush=True)
 for m in MATH:
  run(m,R/(m+'.lean'))
  progress('fresh_whole_build','Fresh whole source compiled with zero diagnostics: '+m)
 run('AllDeclarations006',R/'AllDeclarations006.lean')
 census=json.loads((R/'compiled-declarations.json').read_text())
 assert census['all_pass']
 run('CensusClosure006',R/'census-closure-input.lean.txt',stdin=True)
 closure=json.loads((R/'infrastructure-census.json').read_text())
 assert {r['module'] for r in closure}==set(AUDIT)
 assert all(r['declaration_count']==0 and r['pass'] and Path(r['selected_path'])==OBJ/(r['module']+'.olean') for r in closure)
 actual={j['module']:{'selected_path':j['selected_path'],'resolved_path':str(Path(j['selected_path']).resolve())} for j in json.loads((R/'actual-loader-paths.json').read_text())}
 for m,d in actual.items():
  selected=Path(d['selected_path']);d['sha256']=sha(selected)
  if m in MATH+['PriorLoader006']:
   assert selected==OBJ/(m+'.olean'),(m,selected)
   runrow=next(row for row in runs if row['stage']==m)
   assert d['sha256']==runrow['object_sha256'],m
  else:
   assert m in prior,(m,selected)
   assert d['resolved_path']==prior[m]['resolved_path'],(m,d,prior[m])
   assert d['sha256']==prior[m]['sha256'],m
 assert set(actual)==set(prior)|set(MATH)|{'PriorLoader006'}
 assert {m['module'] for m in census['modules']}==set(MATH)|{'PriorLoader006'}
 save('actual-loader.json',actual)
 after=snapshot(tracked);save('hashes-after.json',after)
 assert before==after,'A tracked prerequisite, source, config, or native cache changed'
 new=snapshot(old);save('previous-after.json',new)
 assert old==new,'Previously frozen worker output changed during final gate'
 for f,h in source_hashes.items():assert sha(R/f)==h,f
 records=[d for m in census['modules'] for d in m['declarations']]
 stats={'all_owned_declaration_count':len(records),'module_counts':{m['module']:m['declaration_count'] for m in census['modules']},'private_count':sum(d['private'] for d in records),'internal_count':sum(d['internal'] for d in records),'public_noninternal_count':sum(not d['private'] and not d['internal'] for d in records),'axioms':sorted({a for d in records for a in d['axioms']})}
 summary={'pass':True,'mathematical_sources':MATH,'fresh_whole_source_count':2,'whole_mathematical_sources_zero_diagnostics':True,'all_compiled_owned_declarations_pass':True,**stats,'infrastructure_compiled_declaration_count':0,'target_modules_select_fresh_own_objects':True,'no_target_object_fallback':True,'prior_native_loader_module_count':len(prior),'actual_loader_module_count':len(actual),'all_reused_loader_selections_and_hashes_unchanged':True,'tracked_hash_count':len(before),'installed_native_source_count':len(prior)-len(missing_sources),'missing_installed_native_source_count':len(missing_sources),'source_object_config_cache_hashes_unchanged':True,'prior_worker_files_checked':len(old),'prior_worker_outputs_unchanged':True,'accepted_radial_source_and_object_match':True,'toolchain':version,'model':'gpt-6.1-sol','model_reasoning_effort':'max','original_poincare_theorem_complete':False,'runs':runs,'verified_at':datetime.now().astimezone().isoformat()}
 save('fresh-build-verification.json',summary)
 progress('verified_handoff_preparation',f'Fresh whole two-source build passed cleanly; all {len(records)} owned compiled declarations including {stats["private_count"]} private/{stats["internal_count"]} internal passed native std3/safety census; exact dependencies and prior worker files preserved')
 print('NATIVE FINAL GATE PASS:',json.dumps(stats),flush=True)
except Exception:
 save('fresh-build-verification.json',{'pass':False,'error':traceback.format_exc(),'runs':runs})
 progress('verification_error','Final gate error; inspect fresh-build-verification.json and stage logs')
 raise
