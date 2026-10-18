"""Exact fresh12 downstream rebuild. No new reference search or old output mutation."""
from pathlib import Path
from datetime import datetime,timezone
from collections import Counter
import json,hashlib,re,os,subprocess,time,traceback
W=Path(__file__).resolve().parent;P=W.parent/'puncture_centered_tube_peer';R=W.parent/'ds006_inherited_rebuild';D=W.parent/'reference_generated_recursion_disposition';E=W/'fresh_gate_02';O=E/'objects';T=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean')
read=lambda p:json.loads(Path(p).read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();controls={}
def save(n,x):(E/n).write_text(json.dumps(x,indent=2)+'\n')
def pin(p,h=None):
 p=Path(p).resolve(strict=True);a=sha(p);assert h is None or a==h,('HASH_DRIFT',str(p),h,a);assert str(p)not in controls or controls[str(p)]==a;controls[str(p)]=a;return a
assert not E.exists(),'Never overwrite a previous fresh run';E.mkdir();O.mkdir();(E/'logs').mkdir()
try:
 af=read(W/'ANALYSIS_FREEZE.json');pin(W/'ANALYSIS_FREEZE.json','01062312eab58c6588d7e0f33fb0600a93a261f18733edcb76b519c0cdffcc01')
 for x in af['files']:pin(W/x['path'],x['sha256'])
 pin(P/'FINAL_REVIEW_FREEZE.json','204f5ba04920e9804ea8c462e939c6784ab087b4d3e258c3381ef00dfc31907b');pin(R/'FINAL_FREEZE.json','572a9eae38ffd51c1b42d1a8df59b30c02b46e1994b6819ef6b16085a75ff71e')
 for n in ['DISPOSITION.json','FINAL_DISPOSITION.json','REPORT.md']:pin(D/n)
 disposition=read(D/'DISPOSITION.json');assert disposition['original_strict_gate_pass']is False and disposition['new_authored_target_strict_profile_unchanged']is True
 fresh=read(R/'evidence/fresh-source-object-pairs.json');pin(R/'evidence/fresh-source-object-pairs.json',disposition['full277_fresh_pairs_sha256']);assert len(fresh)==277
 old=read(P/'evidence/inherited-source-object-pairs.json');old.update(read(P/'evidence/fresh-source-object-pairs.json'));assert len(old)==6376
 order=read(W/'recompile-topological-order.json');assert len(order)==12;rows=read(W/'affected-source-bindings.json');assert set(rows)==set(order)|set(fresh)
 selected={};aliases={};native={};counts=Counter()
 for m,row in old.items():
  if m in order:continue
  r=fresh[m]if m in fresh else row;origin='READ_ONLY_FRESH277_EXACT_REFERENCE_DISPOSITION'if m in fresh else 'READ_ONLY_UNAFFECTED_OLD_CENTERED_BANK'
  pin(r['source'],r['source_sha256']);obj=Path(r['physical_object']).resolve(strict=True);pin(obj,r['object_sha256'])
  family=([{'physical':p,'sha256':h}for p,h in r['family'].items()]if m in fresh else row['family'])
  fr=[]
  for f in family:
   p=Path(f['physical']).resolve(strict=True);pin(p,f['sha256']);suffix=''.join(p.suffixes)
   assert suffix in {'.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean'},(m,str(p),suffix)
   dest=O/Path(*m.split('.')).with_suffix(suffix);dest.parent.mkdir(parents=True,exist_ok=True);assert not dest.exists()and not dest.is_symlink();dest.symlink_to(p)
   aliases[str(dest)]=str(p);native[str(p)]=f['sha256'];fr.append({'selected':str(dest),'physical':str(p),'sha256':f['sha256']})
  target=O/Path(*m.split('.')).with_suffix('.olean');assert target.is_symlink()and target.resolve()==obj
  selected[m]={'source':r['source'],'source_sha256':r['source_sha256'],'physical_object':str(obj),'object_sha256':r['object_sha256'],'selected_object':str(target),'role':origin,'family':fr};counts[origin]+=1
 assert len(selected)==6364
 for m in order:
  for suffix in ['.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean']:
   p=O/Path(*m.split('.')).with_suffix(suffix);assert not p.exists()and not p.is_symlink(),('OLD_AFFECTED_SLOT_LEAKED',m,suffix)
  pin(rows[m]['source'],rows[m]['source_sha256']);pin(W/rows[m]['source_snapshot'],rows[m]['source_sha256']);assert all(d not in set(order[order.index(m)+1:])for d in rows[m]['affected_imports'])
 pin(T,'d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf');pin(__file__)
 reader=E/'AllOwned.input';reader.write_text(''.join('import '+m+'\n'for m in order)+'''import Lean
set_option maxRecDepth 10000
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #['''+','.join('`'+m for m in order)+''']
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in targets do
  unless env.header.moduleNames.contains m do throwError "Missing owned module {m}"
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 let mut seen : Std.HashMap Name ConstantInfo := {}
 for idx in [:env.header.moduleNames.size] do
  let owner := env.header.moduleNames[idx]!
  if targets.contains owner then
   for ci in env.header.moduleData[idx]!.constants do
    let n := ci.name
    if let some previous := seen[n]? then
     let eqInfo := previous == ci
     let eqType := reprStr previous.type == reprStr ci.type
     let eqValue := reprStr (previous.value? true) == reprStr (ci.value? true)
     liftIO <| IO.println s!"DUPLICATE\\t{n}\\t{eqInfo}\\t{eqType}\\t{eqValue}"
     unless eqInfo && eqType && eqValue do throwError "Nonidentical duplicate {n}"
    else seen := seen.insert n ci
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Strict target safety rejected {owner}: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#print Poincare4D.PunctureCenteredTube.exists_centered_puncture_chart
#print Poincare4D.PunctureCenteredTube.exists_original_point_omission
#print Poincare4D.PunctureCenteredTube.exists_original_neighborhood_omission
#print axioms Poincare4D.PunctureCenteredTube.exists_centered_puncture_chart
#print axioms Poincare4D.PunctureCenteredTube.exists_original_point_omission
#print axioms Poincare4D.PunctureCenteredTube.exists_original_neighborhood_omission
''');pin(reader)
 env={k:v for k,v in os.environ.items()if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}};env['LEAN_PATH']=str(O)
 version=subprocess.check_output([str(T),'--version'],env=env,text=True,timeout=30).strip();assert 'version 4.35.0,'in version
 save('environment.json',{'tool':str(T),'version':version,'LEAN_PATH':str(O),'fresh_targets':order,'all_twelve_old_families_excluded':True,'initial_twelve_target_slots_absent':True,'old_source_header_changed':False,'old_bank_roles':dict(counts),'new_reference_expansion':False,'reference_disposition_commit':'06bb278bd2cff40305d0102037e7661876865b5c','reference_strict_safety_pass':False,'new_target_strict_profile_unchanged':True});pin(E/'environment.json')
 save('inherited-source-object-pairs.json',selected);save('namespace-aliases.json',aliases);save('native-family-bindings.json',native);save('hashes-before.json',controls)
 runs=[]
 for m in order:
  src=W/rows[m]['source_snapshot'];out=O/Path(*m.split('.')).with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True)
  cmd=[str(T),'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(W/'source-snapshots'),str(src),'-o',str(out),'-i',str(out.with_suffix('.ilean'))];start=time.monotonic();log=E/'logs'/(m+'.log')
  with log.open('wb')as f:r=subprocess.run(cmd,cwd=W,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=300)
  text=log.read_text();warnings=re.findall(r'(?m)^.*warning(?:\([^)]*\))?:[^\n]*',text);warning_types=[('unusedVariables'if'not explicitly referenced'in x and'Variable name'in x else'OTHER_REQUIRES_ROOT_REVIEW')for x in warnings];runs.append({'module':m,'warning_count':len(warnings),'warning_types':warning_types,'warning_lines':warnings,'command':cmd,'source_sha256':sha(src),'exit_code':r.returncode,'seconds':time.monotonic()-start,'log':str(log),'log_sha256':sha(log),'diagnostic_bytes':len(text.encode()),'object_sha256':sha(out)if out.exists()else None});save('runs.json',runs);print('fresh',m,r.returncode,len(text.encode()),flush=True)
  assert r.returncode==0 and not re.search(r'error:|sorryAx|declaration uses .sorry.',text),('SOURCE_ERROR_OR_FAILURE',m,text[-4000:]);assert not out.is_symlink()
 cmd=[str(T),'-DautoImplicit=false','-DmaxHeartbeats=20000000','--stdin'];start=time.monotonic();log=E/'logs/native-all-twelve.log'
 with log.open('wb')as f:r=subprocess.run(cmd,cwd=W,env=env,input=reader.read_bytes(),stdout=f,stderr=subprocess.STDOUT,timeout=300)
 save('native-audit-run.json',{'command':cmd,'exit_code':r.returncode,'seconds':time.monotonic()-start,'source_sha256':sha(reader),'log_sha256':sha(log)});text=log.read_text();assert r.returncode==0 and not re.search(r'warning:|error:|sorryAx|declaration uses .sorry.',text),text[-8000:]
 actual={};decl=[];dups=[]
 for line in text.splitlines():
  if line.startswith('LOAD\t'):
   _,m,p=line.split('\t');assert m not in actual;actual[m]=p
  elif line.startswith('DECL\t'):
   _,m,n,internal,private,axs=line.split('\t');decl.append({'module':m,'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
  elif line.startswith('DUPLICATE\t'):dups.append(line)
 assert set(actual)==set(old),('LOADER_SET_CHANGED',set(actual)-set(old),set(old)-set(actual))
 assert all(p==str(O/Path(*m.split('.')).with_suffix('.olean'))for m,p in actual.items())
 own={}
 for m in order:
  out=O/Path(*m.split('.')).with_suffix('.olean');family={}
  for suffix in ['.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean']:
   f=out.with_suffix(suffix)
   if f.is_file():assert not f.is_symlink();family[str(f)]=sha(f)
  assert str(out)in family;own[m]={'source':str(W/rows[m]['source_snapshot']),'source_sha256':rows[m]['source_sha256'],'original_source':rows[m]['source'],'physical_object':str(out),'object_sha256':sha(out),'family':family,'credit':'VERBATIM_LEGACY_DG_REFERENCE'if m.startswith('DifferentialGeometry.')else('DeepSeek original proof, Codex guidance/independent gate'if m in {'Assembly','DS005','Growth','Nonvac','Fixed','OneStep'}else'Existing Codex-authored proof, no mathematical changes in this gate')}
 assert all(any(d['module']==m for d in decl)for m in order)
 for m,row in selected.items():assert sha(actual[m])==row['object_sha256']
 for dest,p in aliases.items():assert Path(dest).is_symlink()and str(Path(dest).resolve())==p
 after={p:sha(p)for p in controls};assert after==controls,('CONTROL_DRIFT',set(p for p,h in controls.items()if after[p]!=h))
 save('hashes-after.json',after);save('actual-loader.json',actual);save('all-owned.json',decl);save('duplicate-instances.json',dups);save('fresh-source-object-pairs.json',own)
 bymodule={m:sum(d['module']==m for d in decl)for m in order};refowned=sum(v for m,v in bymodule.items()if m.startswith('DifferentialGeometry.'))
 v={'status':'INDEPENDENT_FRESH12_AFFECTED_CLOSURE_STRICT_TARGET_GATE_PASS','source_files':12,'verbatim_reference_sources':4,'existing_project_sources':8,'source_diagnostics_zero':all(x['diagnostic_bytes']==0 for x in runs),'source_warning_count':sum(x['warning_count']for x in runs),'source_warning_types':dict(Counter(y for x in runs for y in x['warning_types'])),'source_warning_bytes':sum(x['diagnostic_bytes']for x in runs),'warning_classification_contract':'No linter disabled; all raw outputs retained; inherited warnings do not imply mathematical failure; unexpected kinds require root disposition','all_owned_instances':len(decl),'unique_owned_names':len({d['name']for d in decl}),'private_instances':sum(d['private']for d in decl),'internal_instances':sum(d['internal']for d in decl),'reference_owned':refowned,'project_owned':len(decl)-refowned,'per_module':bymodule,'std3_strict_target_flags_all_private_generated':True,'duplicate_stored_instances':len(dups),'actual_loader':len(actual),'fresh_reference277_reused':277,'unchanged_old_inputs':6087,'unpaired_current_only_modules':0,'new_reference_expansion':False,'controlled_input_hashes':len(controls),'input_hashes_fixed':True,'native_families_files':len(native),'all_twelve_old_families_excluded':True,'fallback_target_objects':False,'three_original_q_theorems_printed_with_axioms':True,'literal_original_source_headers_unchanged':True,'reference277_strict_gate_pass':False,'reference_disposition_commit':'06bb278bd2cff40305d0102037e7661876865b5c','new_original_mathematics_authored_here':False,'new_root_acceptance_claimed':False,'finished_utc':datetime.now(timezone.utc).isoformat()};save('verification.json',v);print(json.dumps(v,indent=2),flush=True)
except BaseException as e:
 save('FAILURE.json',{'status':'FAILED_STOP_NO_EXPANSION','exception':repr(e),'traceback':traceback.format_exc(),'reference_strict_fail_unchanged':True});raise
