from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime
import hashlib,json,os,re,subprocess,time,traceback
R=Path(__file__).resolve().parent
ROOT=R.parents[3]
E=json.loads((R/'environment.json').read_text())
NATIVE=ROOT/'research/parallel_codex/edwards_kirby_periodization/cylinder-strip-development/environment.json'
OBJ=Path(E['own_objects'])
MATH=['ThreeSideDoubling','RelativeThreeSideTorus','IndexThreeModel','IndexThreeConjugatedFamily','IndexThreeTorusFamily','IndexThreeBoundedLift','IndexThreeSupportedFamily','OriginalIndexThreeDeformation']
AUDIT=['PriorLoader007','AllDeclarations007']
PREFIXES=[Path(p) for p in E['LEAN_PATH'].split(':')]
FROZEN=list(map(Path,E['frozen_prerequisite_prefixes']))
ENV=os.environ.copy()
ENV.pop('LEAN_SYSROOT',None);ENV.pop('LEAN_SRC_PATH',None)
ENV['LEAN_PATH']=E['LEAN_PATH']
ENV['PATH']=str(Path(E['tool']).parent)+':'+ENV.get('PATH','')
runs=[]
def save(name,x): (R/name).write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n')
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb') as f:
  for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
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
 if not stdin and p.returncode==0:row.update(object=str(OBJ/(stage+'.olean')),object_sha256=sha(OBJ/(stage+'.olean')))
 runs.append(row);save('runs.json',runs)
 print(stage,p.returncode,len(p.stdout.encode()),flush=True)
 if p.returncode:raise RuntimeError(p.stdout[-20000:])
 if stage in MATH or stage=='PriorLoader007':assert not p.stdout,p.stdout
 assert 'warning:' not in p.stdout,p.stdout
 return row
try:
 native=json.loads(NATIVE.read_text())
 assert E['tool']==native['tool']
 assert E['LEAN_PATH']==':'.join([str(OBJ),*map(str,FROZEN),native['LEAN_PATH']])
 assert all('/objects' in str(b) and ('independent' in str(b)) for b in FROZEN)
 assert PREFIXES[0]==OBJ
 for m in MATH+AUDIT:
  assert all(not (b/(m+'.olean')).exists() for b in PREFIXES[1:]),m
 version=subprocess.run([E['tool'],'--version'],check=True,capture_output=True,text=True).stdout.strip()
 assert 'version 4.35.0' in version
 (R/'lean-version.txt').write_text(version+'\n')
 source_hashes={m+'.lean':sha(R/(m+'.lean')) for m in MATH+AUDIT}
 source_hashes.update({f:sha(R/f) for f in ['compile.py','verify_final.py','census-closure-input.lean.txt','environment.json','SPEC.md']})
 save('source-sha256.json',source_hashes)
 for m in MATH:
  text=(R/(m+'.lean')).read_text()
  assert not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by|partial)\b',text),m
 run('PriorLoader007',R/'PriorLoader007.lean')
 prior={j['module']:{'selected_path':j['selected_path'],'resolved_path':str(Path(j['selected_path']).resolve())} for j in json.loads((R/'prior-loader-paths.json').read_text())}
 assert all(m not in prior for m in MATH+AUDIT)
 tracked=set()
 peerdata={}
 for b in FROZEN:
  verification=b.parent/'verification.json'
  v=json.loads(verification.read_text());assert v['pass'],verification
  tracked.add(verification)
  beforefile=b.parent/'hashes-before.json'
  before=json.loads(beforefile.read_text());tracked.add(beforefile)
  peerdata[b]={'verification':verification,'data':v,'old_hashes':before}
  for f in ['environment.json','SOURCE_FREEZE.json','REVIEW_SOURCE_FREEZE.json','FINAL_REVIEW_FREEZE.json','FINAL_FREEZE.json']:
   if (b.parent/f).is_file():tracked.add(b.parent/f)
 receipts=[
  ROOT/'research/parallel_codex/edwards_kirby_periodization/multi-coordinate-root-acceptance.json',
  ROOT/'research/parallel_codex/edwards_kirby_periodization/radial-fixed-root-acceptance.json',
  ROOT/'research/parallel_codex/edwards_kirby_multi_handle/root-acceptance.json',
  ROOT/'research/parallel_codex/edwards_kirby_relative_handle/relative-cylinder-root-acceptance.json',
  ROOT/'research/parallel_codex/edwards_kirby_relative_handle/root-acceptance.json',
  ROOT/'research/parallel_codex/edwards_kirby_periodization/original-local-root-acceptance.json']
 receipt_rows=[]
 for f in receipts:
  if not f.is_file():continue
  j=json.loads(f.read_text());tracked.add(f)
  # Receipts use several established field names for their independent gate.
  pair=next(((j[k],j[k+'_sha256']) for k in ['verification','independent_verification'] if k in j and k+'_sha256' in j),None)
  if pair:
   rel,h=pair;vf=ROOT/rel
   if not vf.is_file():vf=f.parent/rel
   assert vf.is_file() and sha(vf)==h,(f,rel)
  elif 'peer_verification' in j and 'peer_sha256' in j:
   vf=ROOT/j['peer_verification']
   if not vf.is_file():vf=f.parent/j['peer_verification']
   assert sha(vf)==j['peer_sha256'],f
  receipt_rows.append({'receipt':str(f),'sha256':sha(f),'pass':True})
 provenance={}
 for m,d in prior.items():
  f=Path(d['selected_path'])
  b=next((b for b in FROZEN if f.is_relative_to(b)),None)
  if b is None:continue
  peer=peerdata[b]
  row=next((j for j in peer['data']['runs'] if j.get('stage')==m and 'object_sha256' in j),None)
  assert row is not None,(m,b)
  assert sha(f)==row['object_sha256'],(m,'accepted object mismatch')
  src=next(Path(a) for a in row['command'] if a.endswith('.lean'))
  assert src.is_file(),src
  key=str(src.relative_to(ROOT)) if src.is_relative_to(ROOT) else str(src)
  accepted_source=peer['old_hashes'].get(str(src),peer['old_hashes'].get(key))
  # Some early peer gates identify targets through their source descriptor.
  if accepted_source is None:
   desc=peer['data'].get('sources',{}).get(m,{})
   accepted_source=desc.get('sha256')
  if accepted_source is None and peer['data'].get('source')==key:accepted_source=peer['data']['source_sha256']
  assert accepted_source is not None,(m,src,'No frozen source hash')
  assert sha(src)==accepted_source,(m,'accepted source mismatch',src)
  d['source']=str(src);d['source_sha256']=accepted_source
  provenance[m]={'source':str(src),'source_sha256':accepted_source,'selected_object':str(f),'object_sha256':row['object_sha256'],'accepted_verification':str(peer['verification']),'accepted_verification_sha256':sha(peer['verification']),'pass':True}
 save('accepted-peer-provenance.json',provenance);save('acceptance-receipts.json',receipt_rows)
 assert 'MultiCoordinateBlock' in provenance and 'MultiCoordinateSupportedFamily' in provenance
 assert Path(prior['MultiCoordinateSupportedFamily']['selected_path'])==FROZEN[0]/'MultiCoordinateSupportedFamily.olean'
 source_roots=[ROOT/'research/parallel_codex/edwards_kirby_periodization',ROOT/'research/parallel_codex/edwards_kirby_relative_handle',R.parent, R.parent.parent/'parametric_compactification',ROOT/'research/parallel_codex/edwards_kirby_multi_handle',R.parent/'resume-006',ROOT/'stable435/formal',ROOT/'stable435/formal/.lake/packages/mathlib',ROOT/'stable435/differential-geometry',ROOT/'toolchains/lean-4.35.0-darwin_aarch64/src/lean',ROOT/'toolchains/lean-4.35.0-darwin_aarch64/src/lean/lake']
 for b in PREFIXES[1+len(FROZEN):]:
  if '.lake' in b.parts:source_roots.append(b.parents[3])
 source_roots=list(dict.fromkeys(source_roots))
 missing=[]
 for m,d in prior.items():
  f=Path(d['selected_path'])
  assert any(f.is_relative_to(b) for b in PREFIXES[1:]),(m,f)
  tracked.add(f);tracked.update(g for g in f.parent.glob(f.stem+'.*') if g.is_file())
  d['sha256']=sha(f)
  if 'source' in d:src=Path(d['source'])
  else:
   rel=Path(*m.split('.')).with_suffix('.lean')
   src=next((root/rel for root in source_roots if (root/rel).is_file()),None)
  if src:
   tracked.add(src);d['source']=str(src);d['source_sha256']=sha(src)
  else:missing.append(m)
 for root in source_roots:
  for name in ['lean-toolchain','lakefile.lean','lakefile.toml','lake-manifest.json']:
   f=root/name
   if f.is_file():tracked.add(f)
 tracked.update([Path(E['tool']),NATIVE,
  ROOT/'research/parallel_codex/edwards_kirby_relative_handle/HandleAlphaThree.lean',
  ROOT/'research/parallel_codex/edwards_kirby_relative_handle/HandleConjugatedFamily.lean',
  ROOT/'research/parallel_codex/edwards_kirby_relative_handle/HandleTorusFamily.lean',
  ROOT/'research/parallel_codex/edwards_kirby_relative_handle/HandleBoundedLift.lean',
  ROOT/'research/parallel_codex/edwards_kirby_relative_handle/OriginalHandleDeformation.lean',
  ROOT/'research/parallel_codex/open_smoothing_source/sources/edwards_kirby_1971_powell.pdf'])
 tracked.update(R/f for f in source_hashes)
 save('prior-loader.json',prior);save('missing-native-source-paths.json',missing)
 before=snapshot(tracked);save('hashes-before.json',before)
 old=json.loads((R/'previous-before.json').read_text())
 assert old==snapshot(old),'Previously frozen worker output changed before final gate'
 progress('fresh_whole_build',f'Native loader resolved {len(prior)} prerequisites; {len(provenance)} accepted research source/object pairs checked; {len(before)} source/object/config/cache SHA snapshots recorded; fresh whole eight-source build starting')
 print('Before:',len(prior),'modules;',len(before),'hashes;',len(provenance),'accepted peer pairs;',len(missing),'missing sources',flush=True)
 for m in MATH:
  run(m,R/(m+'.lean'))
  progress('fresh_whole_build','Fresh whole source compiled cleanly: '+m)
 run('AllDeclarations007',R/'AllDeclarations007.lean')
 census=json.loads((R/'compiled-declarations.json').read_text());assert census['all_pass']
 run('CensusClosure007',R/'census-closure-input.lean.txt',stdin=True)
 closure=json.loads((R/'infrastructure-census.json').read_text())
 assert {j['module'] for j in closure}==set(AUDIT)
 assert all(j['declaration_count']==0 and j['pass'] and Path(j['selected_path'])==OBJ/(j['module']+'.olean') for j in closure)
 actual={j['module']:{'selected_path':j['selected_path'],'resolved_path':str(Path(j['selected_path']).resolve())} for j in json.loads((R/'actual-loader-paths.json').read_text())}
 for m,d in actual.items():
  selected=Path(d['selected_path']);d['sha256']=sha(selected)
  if m in MATH+['PriorLoader007']:
   assert selected==OBJ/(m+'.olean'),(m,selected)
   row=next(row for row in runs if row['stage']==m)
   assert d['sha256']==row['object_sha256'],m
  else:
   assert m in prior,(m,selected)
   assert d['resolved_path']==prior[m]['resolved_path'],(m,d,prior[m])
   assert d['sha256']==prior[m]['sha256'],m
 assert set(actual)==set(prior)|set(MATH)|{'PriorLoader007'}
 assert {m['module'] for m in census['modules']}==set(MATH)|{'PriorLoader007'}
 save('actual-loader.json',actual)
 after=snapshot(tracked);save('hashes-after.json',after)
 assert before==after,'A tracked source, prerequisite, configuration, or native cache changed'
 new=snapshot(old);save('previous-after.json',new)
 assert old==new,'Previously frozen worker output changed during final gate'
 assert all(sha(R/f)==h for f,h in source_hashes.items())
 records=[d for m in census['modules'] for d in m['declarations']]
 stats={'all_owned_declaration_count':len(records),'module_counts':{m['module']:m['declaration_count'] for m in census['modules']},'private_count':sum(d['private'] for d in records),'internal_count':sum(d['internal'] for d in records),'public_noninternal_count':sum(not d['private'] and not d['internal'] for d in records),'axioms':sorted({a for d in records for a in d['axioms']})}
 summary={'pass':True,'mathematical_sources':MATH,'fresh_whole_source_count':8,'whole_mathematical_sources_zero_diagnostics':True,'all_compiled_owned_declarations_pass':True,**stats,'infrastructure_compiled_declaration_count':0,'target_modules_select_fresh_own_objects':True,'no_author_or_old_target_fallback':True,'prior_native_loader_module_count':len(prior),'actual_loader_module_count':len(actual),'accepted_research_source_object_pairs_checked':len(provenance),'accepted_multi_coordinate_independent_prefix_verified':True,'all_reused_loader_selections_and_hashes_unchanged':True,'tracked_hash_count':len(before),'installed_native_source_count':len(prior)-len(missing),'missing_installed_native_source_count':len(missing),'source_object_config_cache_hashes_unchanged':True,'prior_worker_files_checked':len(old),'prior_worker_outputs_unchanged':True,'toolchain':version,'model':'gpt-6.1-sol','model_reasoning_effort':'max','bounded_index_three_theorem_complete':True,'original_poincare_theorem_complete':False,'runs':runs,'verified_at':datetime.now().astimezone().isoformat()}
 save('fresh-build-verification.json',summary)
 progress('verified_handoff_preparation',f'Fresh whole eight-source build clean; all {len(records)} owned compiled declarations ({stats["private_count"]} private, {stats["internal_count"]} internal, overlapping) passed native std3/safety census; exact accepted dependencies and frozen prior outputs preserved')
 print('NATIVE FINAL GATE PASS:',json.dumps(stats),flush=True)
except Exception:
 save('fresh-build-verification.json',{'pass':False,'error':traceback.format_exc(),'runs':runs})
 progress('verification_error','Final gate error; inspect fresh-build-verification.json and stage logs')
 raise
