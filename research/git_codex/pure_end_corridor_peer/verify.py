"""INDEPENDENT root whole-source single-corridor gate. All inherited input comes from exact frozen banks."""
from pathlib import Path
from datetime import datetime,timezone
import os,json,hashlib,re,subprocess,time,traceback
W=Path(__file__).resolve().parent;R=W.parent
E=W/'formal_02';O=E/'objects';OLD=W/'formal_01/old_objects';N='PureEndCorridor';A=R/'pure_end_corridor_consumer';S=A/'sources'/(N+'.lean')
B=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182');T=B/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
read=lambda p:json.loads(Path(p).read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert not E.exists();E.mkdir();O.mkdir();(E/'logs').mkdir()
save=lambda n,d:(E/n).write_text(json.dumps(d,indent=2)+'\n')
controls={};runs=[]
def pin(p,h=None):
 p=Path(p).resolve(strict=True)
 if str(p) in controls:
  assert h is None or controls[str(p)]==h;return
 a=sha(p);assert h is None or a==h,('hash drift',str(p),h,a);controls[str(p)]=a
base={k:v for k,v in os.environ.items()if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
base['PYTHONDONTWRITEBYTECODE']='1'
def run(label,p,env,out=None):
 cmd=[str(T),'-DautoImplicit=false','-DmaxHeartbeats=4000000']
 cmd+=['--root='+str(A/'sources'),str(p),'-o',str(out),'-i',str(out.with_suffix('.ilean'))]if out else ['--stdin']
 st=time.monotonic();r=subprocess.run(cmd,cwd=W,env=env,input=None if out else p.read_text(),text=True,capture_output=True,timeout=300)
 txt=r.stdout+r.stderr;log=E/'logs'/(label+'.log');log.write_text(txt)
 row={'label':label,'argv':cmd,'exit_code':r.returncode,'seconds':time.monotonic()-st,'source_sha256':sha(p),'object_sha256':sha(out)if out and out.exists()else None,'log_sha256':sha(log),'output_bytes':len(txt.encode()),'warnings':len(re.findall(r'\bwarning:',txt))};runs.append(row);save('runs.json',runs);print(label,r.returncode,len(txt),flush=True)
 assert r.returncode==0 and not re.search(r'\berror:|sorryAx|declaration uses .sorry.',txt),txt[-10000:]
 return txt
try:
 for p,h in read(W/'AUTHOR_FROZEN_BINDINGS.json').items():pin(p,h)
 pin(W/'AUTHOR_FROZEN_BINDINGS.json')
 expected=read(A/'formal_01/inherited-source-object-pairs.json')
 specs=[('centered_fresh_reference_gate','fresh_gate_02','FINAL_FREEZE.json','f897ab2101b1f2c43da136985982d81af26d8596ae6184c2f66a2462097aa51b'),('radial_cusp_producer_peer','evidence','FINAL_REVIEW_FREEZE.json','20622b284c27066152c207dcfa9da9101920af5aa1b1c5132935e4875bf5eb8d'),('cusp_in_open_ray_peer','gate_02','FINAL_REVIEW_FREEZE.json','dd89b5dadd71bdb83303d47a3e93164724285537cdd28b40eb7ed4ca1b6aa85f')]
 banks=[]
 for scope,sub,final,h in specs:
  p=R/scope;e=p/sub;pin(p/final,h);pf=read(p/final)['files'];pf={v['path']:v for v in pf}if isinstance(pf,list)else pf
  for n in ['environment.json','verification.json','inherited-source-object-pairs.json','fresh-source-object-pairs.json','hashes-before.json','hashes-after.json','native-family-bindings.json']:
   pin(e/n,pf[sub+'/'+n]['sha256'])
  ph=read(e/'hashes-before.json');assert ph==read(e/'hashes-after.json')
  bank=read(e/'inherited-source-object-pairs.json');bank.update(read(e/'fresh-source-object-pairs.json'))
  banks.append({'scope':p,'e':e,'pf':pf,'ph':ph,'bank':bank})
 selected={n:(r,banks[0])for n,r in banks[0]['bank'].items()}
 differences=[]
 for n in set(banks[0]['bank'])&set(banks[2]['bank']):
  a=banks[0]['bank'][n];b=banks[2]['bank'][n]
  if a['source_sha256']!=b['source_sha256'] or a['object_sha256']!=b['object_sha256']:
   assert a['source_sha256']==b['source_sha256']
   differences.append({'module':n,'source_sha256':a['source_sha256'],'centered_object_sha256':a['object_sha256'],'cusp_peer_object_sha256':b['object_sha256']})
 assert set(x['module']for x in differences)=={'Mathlib.Topology.Compactness.CompactlyCoherentSpace','Mathlib.Topology.Maps.Proper.CompactlyGenerated'}
 for n in ['Mathlib.Topology.Compactness.CompactlyCoherentSpace','Mathlib.Topology.Maps.Proper.CompactlyGenerated','RadialCuspProducer']:
  selected[n]=(banks[1]['bank'][n],banks[1])
 selected['CuspInOpenRay']=(banks[2]['bank']['CuspInOpenRay'],banks[2])
 assert len(selected)==6378 and N not in selected
 suffixes=['.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean']
 # A private complete namespace avoids first-prefix namespace shadowing. No object is copied or rebuilt.
 allaliases={}
 for n,(r,provider)in selected.items():
  obj=Path(r['physical_object']).resolve(strict=True);q=OLD/Path(*n.split('.')).with_suffix('.olean');q.parent.mkdir(parents=True,exist_ok=True)
  for suf in suffixes:
   p=obj.with_suffix(suf)
   if p.is_file():
    target=q.with_suffix(suf);assert target.is_symlink() and target.resolve(strict=True)==p;allaliases[str(target)]=str(p)
 save('bank-merge.json',{'available_old_modules':len(selected),'all_namespace_aliases':len(allaliases),'same_source_different_objects':differences,'selected_two_reference_versions':'accepted radial_cusp_producer_peer exact fresh objects','new_reference_builds':0})
 pin(T,'d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf');pin(S,read(W/'SOURCE_FREEZE.json')['sha256'])
 version=subprocess.check_output([str(T),'--version'],env=base,text=True).strip();assert 'version 4.35.0,'in version
 prior=E/'PriorLoader.input';prior.write_text(''.join(l+'\n'for l in S.read_text().splitlines()if l.startswith('import '))+'''import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
''')
 discovery=run('frozen-old-closure-discovery-only',prior,dict(base,LEAN_PATH=str(OLD)))
 loaded={}
 for l in discovery.splitlines():
  assert l.startswith('LOAD\t'),l
  _,n,p=l.split('\t');assert n not in loaded;loaded[n]=p
 assert N not in loaded and set(loaded)<=set(selected)
 assert set(loaded)==set(expected)
 for n,p in loaded.items():assert str(Path(p).resolve())==expected[n]['physical_object']
 pairs={};families={};aliases={};roles={}
 for n,p in loaded.items():
  r,b=selected[n];src=Path(r['source']).resolve(strict=True);obj=Path(r['physical_object']).resolve(strict=True);q=OLD/Path(*n.split('.')).with_suffix('.olean')
  assert p==str(q)and q.resolve(strict=True)==obj
  assert '/development/'not in str(obj)and '/deepseek/'not in str(obj)
  pin(src,r['source_sha256']);pin(obj,r['object_sha256']);rf=r.get('family',{})
  fh={x['physical']:x['sha256']for x in rf}if isinstance(rf,list)else rf;fam=[]
  for suf in suffixes:
   f=obj.with_suffix(suf)
   if not f.is_file():continue
   h=r['object_sha256']if suf=='.olean'else fh.get(str(f),b['ph'].get(str(f)))
   if h is None and f.is_relative_to(b['scope']):h=b['pf'][str(f.relative_to(b['scope']))]['sha256']
   assert h is not None,('unbound companion',n,str(f));pin(f,h);a=q.with_suffix(suf);assert a.resolve(strict=True)==f
   families[str(f)]=h;aliases[str(a)]=str(f);fam.append({'selected':str(a),'physical':str(f),'sha256':h})
  role=r.get('role',r.get('inherited_role','PRIOR_ACCEPTED_FROZEN_PAIR'));roles[role]=roles.get(role,0)+1
  pairs[n]={'source':str(src),'source_sha256':r['source_sha256'],'selected_object':p,'physical_object':str(obj),'object_sha256':r['object_sha256'],'family':fam,'provider':str(b['e']),'inherited_role':role,'old_not_rebuilt_or_newly_reviewed':True}
 new277=read(R/'ds006_inherited_rebuild/evidence/fresh-source-object-pairs.json');overlap=sorted(set(loaded)&set(new277))
 save('fresh277-overlap.json',{'actual_overlap':overlap,'count':len(overlap),'reference_disposition_commit':'06bb278bd2cff40305d0102037e7661876865b5c','uniform_old_strict_profile_claimed':False})
 env=dict(base,LEAN_PATH=str(O)+os.pathsep+str(OLD));assert not(O/(N+'.olean')).exists()
 save('environment.json',{'tool':str(T),'tool_sha256':sha(T),'version':version,'LEAN_PATH':env['LEAN_PATH'],'fresh_whole_sources':[N],'initial_target_slot_absent':True,'old_actual_pairs':len(pairs),'available_old_pairs':len(selected),'providers':specs,'old_roles':roles,'new_reference_builds':0,'no_live_development_target_fallback':True})
 save('inherited-source-object-pairs.json',pairs);save('native-family-bindings.json',families);save('namespace-aliases.json',aliases);save('source-order.json',[N])
 reader=E/'AllOwned.input';reader.write_text('''import PureEndCorridor
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 let mut stored : Array Name := #[]
 let mut indexed : Array Name := #[]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for idx in [:env.header.moduleNames.size] do
  if env.header.moduleNames[idx]! == `PureEndCorridor then
   for ci in env.header.moduleData[idx]!.constants do
    let n := ci.name
    stored := stored.push n
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected safety {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
 for (n, _) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   if env.header.moduleNames[i.toNat]! == `PureEndCorridor then
    indexed := indexed.push n
 unless stored.size == indexed.size && stored.all indexed.contains do
  throwError "Native declaration coverage mismatch"
 liftIO <| IO.println s!"COVERAGE\\t{stored.size}\\t{indexed.size}"
#check PureEndCorridor.exists_regular_in_radial_corridor
#check PureEndCorridor.small_ball_calibration
#print axioms PureEndCorridor.exists_regular_in_radial_corridor
#print axioms PureEndCorridor.small_ball_calibration
''')
 for p in [T,S,Path(__file__),W/'TARGET.md',W/'PROOF_ANALYSIS.md',W/'SOURCE_FREEZE.json',prior,reader,E/'environment.json',E/'inherited-source-object-pairs.json',E/'native-family-bindings.json',E/'namespace-aliases.json',E/'source-order.json',E/'bank-merge.json',E/'fresh277-overlap.json']:pin(p)
 save('hashes-before.json',controls)
 assert run('fresh-complete-source',S,env,O/(N+'.olean'))==''
 txt=run('native-all-owned-and-actual-signatures',reader,env);actual={};decl=[];coverage=None
 for l in txt.splitlines():
  if l.startswith('LOAD\t'):
   _,n,p=l.split('\t');assert n not in actual;actual[n]=p
  elif l.startswith('DECL\t'):
   _,n,i,p,a=l.split('\t');decl.append({'name':n,'internal':i=='true','private':p=='true','axioms':a})
  elif l.startswith('COVERAGE\t'):
   _,s,i=l.split('\t');coverage={'stored':int(s),'indexed':int(i)}
 assert not re.search(r'\bwarning:',txt)
 assert set(actual)==set(pairs)|{N}and actual[N]==str(O/(N+'.olean'))
 assert len(decl)==len({d['name']for d in decl})==coverage['stored']==coverage['indexed']
 for n,r in pairs.items():assert actual[n]==r['selected_object']and str(Path(actual[n]).resolve())==r['physical_object']
 for a,p in aliases.items():assert str(Path(a).resolve())==p
 after={p:sha(p)for p in controls};save('hashes-after.json',after);assert after==controls
 save('actual-loader.json',actual);save('all-owned.json',decl);save('coverage.json',coverage)
 obj=O/(N+'.olean');fp={N:{'source':str(S),'source_sha256':sha(S),'physical_object':str(obj),'selected_object':str(obj),'object_sha256':sha(obj),'role':'INDEPENDENT_FRESH_COMPLETE_SOURCE','family':{str(p):sha(p)for p in O.glob(N+'.*')if p.is_file()}}};save('fresh-source-object-pairs.json',fp);save('actual-source-object-pairs.json',pairs|fp)
 v={'status':'INDEPENDENT_SINGLE_RADIAL_CORRIDOR_FRESH_STRICT_STD3_PASS','at':datetime.now(timezone.utc).isoformat(),'source_sha256':sha(S),'source_lines':len(S.read_text().splitlines()),'target_object_sha256':sha(obj),'fresh_whole_sources':1,'new_reference_builds':0,'source_zero_diagnostics':True,'all_owned':len(decl),'public':sum(not d['internal']and not d['private']for d in decl),'internal_including_private':sum(d['internal']for d in decl),'private':sum(d['private']for d in decl),'stored_indexed_equal':True,'strict_safety':True,'standard_three_only':True,'actual_loader':len(actual),'old_actual_pairs':len(pairs),'old_roles':roles,'fresh277_overlap_count':len(overlap),'native_family_files':len(families),'controlled_hashes':len(controls),'before_after_fixed':True,'no_live_development_target_fallback':True,'actual_small_ball_calibration':True,'countable_family_compiled':False,'independent_review_claimed':True,'root_integration_claimed':False,'S2_claimed':False,'runs':runs};save('verification.json',v);print(json.dumps(v,indent=2),flush=True)
except BaseException as ex:
 save('failure.json',{'status':'FAILED_ATTEMPT_PRESERVED','exception':repr(ex),'traceback':traceback.format_exc()});raise
