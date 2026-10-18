"""Fresh CX010 target only over the exact nonauthor radial-cusp peer."""
from pathlib import Path
from datetime import datetime,timezone
import json,os,hashlib,subprocess,time,re,traceback
W=Path(__file__).resolve().parent;P=W.parent/'radial_cusp_producer_peer';E=W/'evidence';O=E/'objects';N='CuspInOpenRay';S=W/(N+'.lean')
L=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182');T=L/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();read=lambda p:json.loads(Path(p).read_text())
assert not E.exists(),'Preserve every formal attempt'
E.mkdir();O.mkdir();(E/'logs').mkdir();save=lambda n,v:(E/n).write_text(json.dumps(v,indent=2)+'\n')
controls={};runs=[]
def pin(p,h=None):
 p=Path(p).resolve(strict=True);v=sha(p);assert h is None or h==v,('Drift',str(p),h,v);assert str(p)not in controls or controls[str(p)]==v;controls[str(p)]=v
base={k:v for k,v in os.environ.items()if k in{'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}};base['PYTHONDONTWRITEBYTECODE']='1'
def run(label,p,env,out=None):
 cmd=[str(T),'-DautoImplicit=false','-DmaxHeartbeats=4000000']+(['--root='+str(W),str(p),'-o',str(out),'-i',str(out.with_suffix('.ilean'))]if out else['--stdin']);start=time.monotonic();r=subprocess.run(cmd,cwd=W,env=env,input=None if out else p.read_text(),text=True,capture_output=True,timeout=300);txt=r.stdout+r.stderr;log=E/'logs'/(label+'.log');log.write_text(txt);row={'label':label,'argv':cmd,'exit_code':r.returncode,'seconds':time.monotonic()-start,'source_sha256':sha(p),'object_sha256':sha(out)if out and out.exists()else None,'log':str(log),'log_sha256':sha(log),'diagnostic_bytes':len(txt.encode())};runs.append(row);save('runs.json',runs);print(label,r.returncode,len(txt.encode()),flush=True);assert r.returncode==0 and not re.search(r'warning:|error:|sorryAx',txt),txt[-10000:];return txt
try:
 pin(P/'FINAL_REVIEW_FREEZE.json','20622b284c27066152c207dcfa9da9101920af5aa1b1c5132935e4875bf5eb8d');pf=read(P/'FINAL_REVIEW_FREEZE.json')
 for rel,r in pf['files'].items():pin(P/rel,r['sha256'])
 pin(P/'verification.json','73c4c54ddae98540f481813850ce6349fbedc454b04c095280b5db3d1ca0aa10')
 oldbank=read(P/'evidence/inherited-source-object-pairs.json');oldbank.update(read(P/'evidence/fresh-source-object-pairs.json'));ph=read(P/'evidence/hashes-before.json');assert ph==read(P/'evidence/hashes-after.json')
 prior=E/'PriorLoader.input';prior.write_text(''.join(l+'\n'for l in S.read_text().splitlines()if l.startswith('import '))+'''import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
''')
 priorenv=dict(base,LEAN_PATH=str(P/'evidence/objects'));txt=run('prior-loader',prior,priorenv);loaded={}
 for ln in txt.splitlines():
  assert ln.startswith('LOAD\t');_,m,p=ln.split('\t');assert m not in loaded;loaded[m]=p
 assert N not in loaded and set(loaded)<=set(oldbank)
 pairs={};families={}
 for m,p in loaded.items():
  r=oldbank[m];obj=Path(p).resolve(strict=True);src=Path(r['source']).resolve(strict=True);assert p==str(P/'evidence/objects'/Path(*m.split('.')).with_suffix('.olean'));pin(src,r['source_sha256']);pin(obj,r['object_sha256']);fam=[]
  for suf in ['.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean']:
   f=obj.with_suffix(suf)
   if not f.is_file():continue
   h=r['object_sha256']if suf=='.olean'else ph.get(str(f))
   if h is None and f.is_relative_to(P):h=pf['files'][str(f.relative_to(P))]['sha256']
   assert h is not None,('Unbound family',m,str(f));pin(f,h);families[str(f)]=h;fam.append({'physical':str(f),'sha256':h})
  pairs[m]={'source':str(src),'source_sha256':r['source_sha256'],'physical_object':str(obj),'object_sha256':r['object_sha256'],'selected_object':p,'family':fam,'prior_ledger':str(P/'evidence/inherited-source-object-pairs.json')if m not in read(P/'evidence/fresh-source-object-pairs.json')else str(P/'evidence/fresh-source-object-pairs.json'),'old_not_recompiled_this_gate':True}
 assert all(not m.startswith(('DifferentialGeometry.','PoincareLib.','Poincare4D.'))for m in loaded)
 assert not(O/(N+'.olean')).exists()and not(O/(N+'.olean')).is_symlink()
 env=dict(base,LEAN_PATH=str(O)+os.pathsep+str(P/'evidence/objects'))
 save('environment.json',{'tool':str(T),'tool_sha256':sha(T),'tool_version':subprocess.check_output([str(T),'--version'],text=True,env=base).strip(),'LEAN_PATH':env['LEAN_PATH'],'fresh_targets':[N],'fresh_target_slot_initially_absent':True,'old_actual_prior_loader':len(pairs),'exact_nonauthor_peer':str(P),'peer_final_sha256':sha(P/'FINAL_REVIEW_FREEZE.json'),'DS006_or_development_fallback':False,'new_reference_modules':0,'old_reference_review_boundary_inherited_not_upgraded':True})
 save('inherited-source-object-pairs.json',pairs);save('native-family-bindings.json',families)
 reader=E/'AllOwned.input';reader.write_text('''import CuspInOpenRay
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for idx in [:env.header.moduleNames.size] do
  if env.header.moduleNames[idx]! == `CuspInOpenRay then
   for ci in env.header.moduleData[idx]!.constants do
    let n := ci.name
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected safety {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#check CuspInOpenRay.continuous_width
#check CuspInOpenRay.width_pos
#check CuspInOpenRay.cusp_range_subset
#print CuspInOpenRay.G
#print CuspInOpenRay.G_properties
#print axioms CuspInOpenRay.G_properties
#check CuspInOpenRay.positive_halfspace_calibration
example (V : Set (ℝ × EuclideanSpace ℝ (Fin 3))) (hV : IsOpen V)
    (h0 : (0,0) ∉ V) (hray : ∀ t, 3/4 ≤ t → (t,0) ∈ V) :
    Topology.IsOpenEmbedding (CuspInOpenRay.G V) ∧
    IsProperMap (fun x : {x : ℝ × EuclideanSpace ℝ (Fin 3) // 0 ≤ x.1} =>
      CuspInOpenRay.G V x.1) ∧
    Set.range (CuspInOpenRay.G V) ⊆ V ∧ CuspInOpenRay.G V (1,0) = (1,0) :=
  CuspInOpenRay.G_properties V hV h0 hray
''')
 for p in[T,S,Path(__file__),W/'TARGET.md',W/'SOURCE_FREEZE.json',prior,reader,E/'environment.json',E/'inherited-source-object-pairs.json',E/'native-family-bindings.json']:pin(p)
 assert read(W/'SOURCE_FREEZE.json')['sha256']==sha(S);assert sha(T)=='d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf'
 save('hashes-before.json',controls);txt=run('fresh-CuspInOpenRay',S,env,O/(N+'.olean'));assert txt==''
 txt=run('native-all-owned-and-literal-consumer',reader,env);actual={};decl=[]
 for ln in txt.splitlines():
  if ln.startswith('LOAD\t'):
   _,m,p=ln.split('\t');assert m not in actual;actual[m]=p
  elif ln.startswith('DECL\t'):
   _,n,i,pr,a=ln.split('\t');decl.append({'name':n,'internal':i=='true','private':pr=='true','axioms':a})
 assert set(actual)==set(pairs)|{N}and len({d['name']for d in decl})==len(decl)and decl
 assert actual[N]==str(O/(N+'.olean'))and not Path(actual[N]).is_symlink()
 for m,r in pairs.items():assert actual[m]==r['selected_object']and str(Path(actual[m]).resolve())==r['physical_object']and sha(actual[m])==r['object_sha256']
 for p,h in controls.items():assert sha(p)==h,('Readonly drift',p)
 save('hashes-after.json',{p:sha(p)for p in controls});save('actual-loader.json',actual);save('all-owned.json',decl)
 obj=O/(N+'.olean');fp={N:{'source':str(S),'source_sha256':sha(S),'physical_object':str(obj),'selected_object':str(obj),'object_sha256':sha(obj),'family':{str(f):sha(f)for f in O.glob(N+'.*')if f.is_file()and not f.is_symlink()}}};save('fresh-source-object-pairs.json',fp)
 v={'pass':True,'status':'AUTHOR_CX010_ACTUAL_WIDTH_AND_CUSP_IN_ORIGINAL_OPEN_NEIGHBORHOOD_PASS','at':datetime.now(timezone.utc).isoformat(),'source_sha256':sha(S),'source_lines':len(S.read_text().splitlines()),'fresh_whole_sources':1,'new_reference_builds':0,'source_diagnostics':0,'all_owned':len(decl),'public':sum(not d['internal']and not d['private']for d in decl),'private':sum(d['private']for d in decl),'internal':sum(d['internal']for d in decl),'all_private_generated_native_stored_included':True,'native_std3_only':True,'strict_safety':True,'actual_loader':len(actual),'old_actual_loader':len(pairs),'controlled_hashes':len(controls),'all_before_after_equal':True,'source_width_is_constructed_not_input':True,'whole_domain_range_in_original_V':True,'whole_closed_halfspace_proper':True,'exact_center_original_1_0':True,'no_desired_G_chart_or_positive_width_input':True,'old_peer_reused_not_recompiled_or_newly_semantically_reviewed':True,'no_full_tube_S2_original_poincare_claim':True,'independent_peer_or_root_acceptance_not_claimed':True,'runs':runs};save('verification.json',v);print(json.dumps(v,indent=2),flush=True)
except BaseException as ex:
 save('failure.json',{'pass':False,'exception':repr(ex),'traceback':traceback.format_exc()});raise
