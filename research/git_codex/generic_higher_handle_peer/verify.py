"""NONAUTHOR independent fresh adapter2; explicit older prerequisite author/reviewer roles."""
from pathlib import Path
import json,hashlib,os,re,subprocess,time,datetime
W=Path(__file__).resolve().parent;ROOT=W.parent;AUTHOR=ROOT/'generic_higher_handle'
MODS=['GenericIndexTwoHandle','GenericIndexThreeHandle'];SOURCES={m:AUTHOR/(m+'.lean') for m in MODS}
read=lambda p:json.loads(Path(p).read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
locks={}
def pin(p,h=None):
 p=Path(p).resolve(strict=True);v=sha(p)
 assert h is None or v==h,(str(p),v,h)
 assert str(p) not in locks or locks[str(p)]==v
 locks[str(p)]=v;return v
def freeze(d,n):
 p=d/n;pin(p);f=read(p)
 for q,r in f['files'].items():
  q=Path(q);pin(q if q.is_absolute() else d/q,r['sha256'] if isinstance(r,dict) else r)
 return len(f['files'])
peers=[('two_handle_full_binding_peer','FINAL_REVIEW_FREEZE.json'),('two_handle_original_restoration_peer','FINAL_REVIEW_FREEZE.json'),('three_handle_lifting_peer','FINAL_REVIEW_FREEZE.json'),('two_handle_model_self_compression_peer','FINAL_REVIEW_FREEZE.json'),('two_handle_stages_peer','FINAL_FREEZE.json'),('two_handle_finite_charts_peer','FINAL_FREEZE.json')]
fc={n:freeze(ROOT/n,f) for n,f in peers};fc[str(AUTHOR)]=freeze(AUTHOR,'FINAL_FREEZE.json')
sf=read(W/'SOURCE_FREEZE.json')
for m,p in SOURCES.items():pin(p,sf['sources'][m]['sha256'])
banks={};sourcebanks={}
def add(m,src,sh,obj,oh,role,bank):
 banks.setdefault(m,[]).append(dict(object=str(Path(obj).resolve()),sha256=oh,role=role,bank=str(bank)))
 if src:sourcebanks.setdefault(m,[]).append(dict(source=str(src),source_sha256=sh,object_sha256=oh,role=role,bank=str(bank)))
for rel in ['three_handle_lifting_peer/evidence/old-source-object-lock.json','two_handle_full_binding_peer/evidence/old-object-lock.json','two_handle_original_restoration_peer/evidence/inherited-source-object-pairs.json','two_handle_finite_charts_peer/evidence/old-source-object-lock.json','two_handle_stages_peer/evidence/direct-source-object-provenance.json','two_handle_model_self_compression_peer/evidence/direct-source-object-provenance.json']:
 p=ROOT/rel;pin(p)
 for m,r in read(p).items():
  oh=r.get('sha256_before',r.get('sha256',r.get('object_sha256',r.get('object_sha256_before'))));obj=r.get('physical_object',r.get('selected_object'))
  if not (oh and obj):
   assert 'template_no_import' in m,(m,p)
   continue
  add(m,r.get('source'),r.get('source_sha256',r.get('source_sha256_before')),obj,oh,'exact prior frozen bank; historical acceptance retained',p)
for n,_ in peers:
 d=ROOT/n;v=read(d/'evidence/verification.json');s=v.get('sources',{})
 if not s and isinstance(v.get('source'),str):s={v['source']:v['source_sha256']}
 if (d/'SOURCE_FREEZE.json').exists():
  f=read(d/'SOURCE_FREEZE.json');s=f.get('targets',f.get('sources',s))
 for key,r in s.items():
  if isinstance(r,dict):src=Path(r.get('source',r.get('path')));sh=r['sha256'];m=key
  else:src=Path(key);sh=r;m=src.stem
  obj=d/'evidence/objects'/(m+'.olean')
  if obj.exists():
   pin(src,sh);pin(obj);add(m,src,sh,obj,sha(obj),'independently fresh prior target module; not rebuilt now',d)
EV=W/'evidence';EV.mkdir(exist_ok=False);OBJ=EV/'objects';OBJ.mkdir()
cfg=read(AUTHOR/'evidence/environment.json');paths=[p for p in cfg['LEAN_PATH'].split(':') if not Path(p).is_relative_to(W) and not Path(p).is_relative_to(AUTHOR)]
assert all(Path(p).is_dir() and all(not (Path(p)/(m+'.olean')).exists() for m in MODS) for p in paths)
cfg.update(cwd=str(W),LEAN_PATH=':'.join([str(OBJ),*paths]),scope='NONAUTHOR independent generic-Q adapters2; disclosed older p2 restoration/generic grid-incoming author and p2-binding/p3-lifting reviewer roles; exact prior independent model/restoration/physical objects, inherited generic338 pending opposite retained',target_fallback=False,own_prefix_initially_empty=True,formal_prerequisites_all_accepted=False)
(EV/'environment.json').write_text(json.dumps(cfg,indent=2)+'\n');env={k:v for k,v in os.environ.items() if k in ['PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ']};env['LEAN_PATH']=cfg['LEAN_PATH'];tool=cfg['tool'];pin(tool);runs=[]
def save(n,v):(EV/n).write_text(json.dumps(v,indent=2)+'\n')
def run(n,p,o=None):
 argv=[tool,'-DautoImplicit=false','-DmaxHeartbeats=3000000'];argv+=['--root='+str(AUTHOR),str(p),'-o',str(o)] if o else ['--stdin']
 t=time.monotonic();r=subprocess.run(argv,cwd=W,env=env,input=None if o else p.read_text(),capture_output=True,text=True,timeout=300);s=r.stdout+r.stderr;(EV/(n+'.log')).write_text(s)
 runs.append(dict(label=n,argv=argv,exit_code=r.returncode,seconds=time.monotonic()-t,input_sha256=sha(p),log_sha256=sha(EV/(n+'.log')),output_bytes=len(s.encode()),object_sha256=sha(o) if o and o.exists() else None));save('runs.json',runs)
 print(n,r.returncode,len(s.encode()),flush=True);assert r.returncode==0 and not re.search(r'warning:|error:|sorryAx',s),s[-10000:]
 if o:assert not s
 return s
def loader(s):return dict(l.split('\t',2)[1:] for l in s.splitlines() if l.startswith('LOAD\t'))
imports=list(dict.fromkeys(m for p in SOURCES.values() for m in re.findall(r'^import (\S+)',p.read_text(),re.M) if m not in MODS))
priorinput=EV/'PriorLoader.input';priorinput.write_text(''.join('import '+m+'\n' for m in imports)+'''import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
''')
prior=loader(run('prior-loader',priorinput));assert all(m not in prior for m in MODS)
assert 'LashofHandleContract' in prior and not any(m.endswith('.LashofHandleContract') for m in prior)
for m,folder in [('TwoHandleGermTransport','two_handle_original_restoration_peer'),('OriginalCubicalTwoHandleRestoration','two_handle_original_restoration_peer'),('TwoHandleFiniteGridAssembly','two_handle_full_binding_peer'),('ThreeHandleGermTransport','three_handle_lifting_peer'),('OriginalCubicalThreeHandleRestoration','three_handle_lifting_peer'),('ThreeHandleFiniteGridAssembly','three_handle_lifting_peer')]:assert prior[m]==str(ROOT/folder/'evidence/objects'/(m+'.olean'))
pairs={}
for m,p in prior.items():
 oh=sha(p);physical=str(Path(p).resolve());matches=[r for r in banks.get(m,[]) if r['sha256']==oh];assert matches,('No frozen old main object',m,p,oh)
 exact=[r for r in matches if r['object']==physical];assert exact,('Prior physical path differs',m,p,matches)
 sb=[r for r in sourcebanks.get(m,[]) if r['object_sha256']==oh];assert sb,('No exact prior source snapshot',m,p)
 src=sb[0];pin(p,oh);pin(src['source'],src['source_sha256'])
 pairs[m]=dict(src,selected_object=p,physical_object=physical,object_sha256=oh,object_bank=exact[0]['bank'],exact_prior_physical_path=True)
save('inherited-source-object-pairs.json',pairs)
author_pairs_path=AUTHOR/'evidence/inherited-source-object-pairs.json';pin(author_pairs_path)
author_pairs=read(author_pairs_path);assert set(author_pairs)==set(pairs)
for m,row in pairs.items():
 for k in ['source','source_sha256','selected_object','physical_object','object_sha256']:
  assert row[k]==author_pairs[m][k],(m,k)

owned=EV/'AllOwned.input';owned.write_text(''.join('import '+m+'\n' for m in MODS)+'''import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`GenericIndexTwoHandle,`GenericIndexThreeHandle]
 let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let m := env.header.moduleNames[i.toNat]!
   if targets.contains m then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{m}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#check @LashofGenericIndexTwo.exists_original_cubical_handle_extension
#check @LashofGenericIndexThree.exists_original_cubical_handle_extension
#check LashofGenericIndexTwo.cubical_index_two_handle
#check LashofGenericIndexThree.cubical_index_three_handle
#check LashofGenericIndexTwo.physical_target_recovers_original
#check LashofGenericIndexThree.physical_target_recovers_original
''')
for p in [Path(__file__),W/'SOURCE_FREEZE.json',W/'SEMANTIC_REVIEW.md',AUTHOR/'SOURCE_FREEZE.json',EV/'environment.json',priorinput,owned]:pin(p)
save('hashes-before.json',locks)
for m,p in SOURCES.items():
 assert not any(t in p.read_text() for t in ['sorry','admit','axiom '])
 run(m,p,OBJ/(m+'.olean'))
s=run('all-owned',owned);actual=loader(s);decls=[]
for l in s.splitlines():
 if l.startswith('DECL\t'):
  _,m,n,i,p,ax=l.split('\t');decls.append(dict(module=m,name=n,internal=i=='true',private=p=='true',axioms=ax))
assert set(actual)==set(prior)|set(MODS)
for m in MODS:assert actual[m]==str(OBJ/(m+'.olean'))
for m,p in prior.items():assert actual[m]==p
assert len({d['name'] for d in decls})==len(decls);assert {p:sha(p) for p in locks}==locks
save('hashes-after.json',{p:sha(p) for p in locks});save('actual-loader.json',actual);save('all-owned.json',decls)
v=dict(status='NONAUTHOR_FRESH2_ALL_OWNED_PASS',sources=sf['sources'],source_order=MODS,fresh_whole_sources=2,whole_source_zero_diagnostics=True,all_owned_count=len(decls),owned_by_module={m:sum(d['module']==m for d in decls) for m in MODS},public_count=sum(not d['internal'] and not d['private'] for d in decls),private_count=sum(d['private'] for d in decls),standard_three_axioms_only=True,strict_safety=True,private_generated_included=True,tool_version=subprocess.check_output([tool,'--version'],env=env,text=True).strip(),runs=runs,actual_loader_count=len(actual),exact_read_only_old_source_main_pairs=len(prior),locked_source_object_control_files=len(locks),all_hashes_fixed=True,frozen_prior_peer_counts=fc,own_prefix_initially_empty=True,target_fallback=False,single_flat_contract_identity=True,model_and_germ_restoration_originally_Q_generic=True,desired_hmodel_target_chart_global_injection_input=False,same_original_U_f_g_whole_front_core_and_germ=True,only_TopologicalSpace_T2Space_on_target=True,source_compression_MapsTo_not_assumed_onto=True,physical_specializations_exact_old_Props=True,all_k_including_zero_identity_witness=True,old_library_rebuilt=False,all_old_companions_rehashed=False,old_generic338_or_other_pending_status_upgraded=False,Claude_or_external_opposite_acceptance_claimed=False,general_source_B_S2_Poincare_claimed=False,Git_commands=False,finished_utc=datetime.datetime.now(datetime.timezone.utc).isoformat());v.update(reviewer_authored_target_sources=False,reviewer_older_prerequisite_author_and_reviewer_roles_disclosed=True,internal_Codex_not_Claude_reciprocal=True,exact_author_source_main_loader_selections_match=True);v['pass']=True;save('verification.json',v)
print(json.dumps({k:v[k] for k in ['status','all_owned_count','owned_by_module','actual_loader_count','locked_source_object_control_files']},indent=2))
