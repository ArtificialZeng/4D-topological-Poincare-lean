"""Complete the saved fresh6 gate after fixing ONLY the runner's child PATH.
Do not rebuild completed fresh targets or overwrite first-run failure evidence.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,subprocess,time,re,traceback
R=Path(__file__).resolve().parent;ROOT=R.parents[3];EV=R/'evidence';OBJ=R/'objects'
A=R.parent.parent/'casson_whitehead_geometry/resume-010';P=R.parent.parent/'proper_flow_review/resume-004'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();load=lambda p:json.loads(Path(p).read_text());rel=lambda p:str(Path(p).relative_to(ROOT))
def full(p):return Path(p) if Path(p).is_absolute() else ROOT/p
def save(n,d):(EV/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
def progress(s,**kw):
 d=load(R/'progress.json');d.update(status='NATIVE_SAVED_GATE_COMPLETION',milestone=s,updated_utc=datetime.now(timezone.utc).isoformat(),**kw);(R/'progress.json').write_text(json.dumps(d,indent=2)+'\n')
cfg=load(EV/'environment.json');TOOL=Path(cfg['tool']);CWD=Path(cfg['cwd'])
assert TOOL==ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
env=os.environ.copy()
for n in ['LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(n,None)
env['LEAN_PATH']=cfg['LEAN_PATH'];env['PATH']=str(TOOL.parent)+':'+env.get('PATH','')
assert env['LEAN_PATH'].split(':')[0]==str(OBJ)
runs=load(EV/'runs.json');failed=runs[-1]
assert failed['stage']=='author-auditor-independent-run' and failed['exit_code']==1
assert 'could not execute external process' in (EV/'author-auditor-independent-run.log').read_text()
whole=[d for d in runs if 'object' in d]
assert len(whole)==6 and all(d['exit_code']==0 and d['output_bytes']==0 for d in whole)
assert next(d for d in runs if d['stage']=='all-owned')['exit_code']==0
mods=load(R/'SOURCE_FREEZE.json')['source_order'];fresh=load(EV/'fresh-object-identities.json');am=load(A/'artifact-sha256.json')
for m in mods:
 assert sha(A/(m+'.lean'))==fresh[m]['source']['sha256']
 assert sha(OBJ/(m+'.olean'))==fresh[m]['object']['sha256']==am['objects-final/'+m+'.olean']
def parse_decl(log):
 rows=[]
 for line in log.splitlines():
  if line.startswith('DECL\t'):
   _,m,n,internal,private,ax,u,partial,impl,a=line.split('\t');assert ax==u==partial==impl=='false'
   axs=[s.strip() for s in a.strip('[]').split(',') if s.strip()];assert set(axs)<={'propext','Classical.choice','Quot.sound'}
   rows.append(dict(module=m,name=n,internal=internal=='true',private=private=='true',own_axiom=False,unsafe=False,partial=False,implemented_by=False,axioms=axs))
 return rows
def native_loads(log):
 out={}
 for line in log.splitlines():
  if line.startswith('LOAD\t'):
   _,m,p=line.split('\t');assert m not in out;out[m]=p
 return out
log=(EV/'all-owned.log').read_text();rows=parse_decl(log);owners=load(EV/'module-census.json');actual=load(EV/'actual-loader.json')
key=lambda d:(d['module'],d['name'],d['internal'],d['private'],tuple(sorted(d['axioms'])))
assert rows==load(EV/'compiled-declarations.json')
assert sorted(map(key,rows))==sorted(map(key,load(A/'evidence/final/compiled-declarations.json')))
assert len(rows)==len({d['name'] for d in rows})==sum(owners.values())
assert all(owners[m]==sum(d['module']==m for d in rows) for m in mods)
assert native_loads(log)=={m:d['selected_path'] for m,d in actual.items()}
assert set(actual)==set(load(EV/'real-headers.json'))
# Re-execute the optional source-owned auditor; original failure is never overwritten.
newruns=[]
def run(stage,cmd,data=None):
 t=time.monotonic();q=subprocess.run(cmd,input=data,cwd=CWD,env=env,capture_output=True,text=True);log=q.stdout+q.stderr
 assert not (EV/(stage+'.log')).exists();(EV/(stage+'.log')).write_text(log)
 d=dict(stage=stage,command=cmd,exit_code=q.returncode,output_bytes=len(log.encode()),warning_count=log.count('warning:'),seconds=time.monotonic()-t,reader_emits_no_object=True)
 newruns.append(d);save('completion-runs.json',newruns);print(stage,q.returncode,len(log.encode()),flush=True)
 assert q.returncode==0 and d['warning_count']==0 and 'error:' not in log,log[-16000:]
 return log
progress('All203 independent native declarations passed; completing saved gate after child PATH repair. Prior failure/logs retained.',all_owned=len(rows))
try:
 native=run('author-auditor-path-fixed',[str(TOOL),'--root='+str(A),'--run',str(A/'Audit010.lean')])
 assert native_loads(native)==native_loads(log)
 assert sorted(map(key,parse_decl(native)))==sorted(map(key,rows))
 sig=run('signature',[str(TOOL),'--stdin'],(EV/'signature.input').read_text())
 helper=EV/'helper-census.input';helper.write_text('import Audit010\nopen Lean Elab Command in\nrun_cmd do\n  let env := (← getEnv).setExporting false\n  let names := env.constants.map₂.toList.map (·.1)\n  unless names.isEmpty do throwError "Unexpected reviewer reader declarations: {names}"\n  liftIO <| IO.println s!"REVIEWER_LOCAL_DECLARATIONS\\t{names.length}"\n')
 helperlog=run('helper-census',[str(TOOL),'--stdin'],helper.read_text())
 assert helperlog.strip()=='REVIEWER_LOCAL_DECLARATIONS\t0'
 before=load(EV/'hashes-before.json');after={n:sha(full(n)) for n in before}
 save('hashes-after.json',after);assert before==after
 completion_controls=[Path(__file__).resolve(),R/'semantic-reference-lock.json',R/'MATHEMATICAL_REVIEW.json',EV/'failed-gate.json',helper]
 c={rel(p):sha(p) for p in completion_controls};save('completion-controls.json',c)
 for label,n in [('author','author-before.json'),('prior-receipt','prior-receipt-before.json')]:
  old=load(R/n);now={p:sha(full(p)) for p in old};assert now==old;(R/(label+'-after.json')).write_text(json.dumps(now,indent=2)+'\n')
 version=subprocess.check_output([str(TOOL),'--version'],text=True).strip()
 assert version=='Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)'
 oldheaders=load(P/'evidence/source-resolution.json');matched=load(EV/'accepted-prerequisite-pairs.json')
 result=dict(status='INDEPENDENT_FRESH6_NATIVE_PASS_REPORT_PENDING',model='gpt-6.1-sol',model_reasoning_effort='max',toolchain=version,
  fresh_whole_sources=6,source_order=mods,all_owned=len(rows),mathematical=sum(d['module']!='Audit010' for d in rows),auditor=sum(d['module']=='Audit010' for d in rows),module_census=owners,
  private_count=sum(d['private'] for d in rows),internal_count=sum(d['internal'] for d in rows),private_or_internal_count=sum(d['private'] or d['internal'] for d in rows),
  actual_axioms=sorted({a for d in rows for a in d['axioms']}),std3=True,strict_native_safety=True,setExporting_false=True,
  all_owned_private_generated_public_auditor_checked=True,all_native_names_match_author=True,author_auditor_reexecuted_against_fresh_objects=True,
  actual_loader_count=len(actual),real_source_headers=len(actual),accepted_prerequisite_pairs=len(matched),excluded_accepted_module_names=sorted(set(oldheaders)-set(matched)),
  all_selected_physical_source_object_pairs_matched=True,binary_header_method='First min(4096,size) bytes plus full SHA for each actually selected olean; present artifact identities do not assert companion loading',
  tracked_hash_count=len(before),before_after_unchanged=True,author_fixed_files_preserved=len(load(R/'author-before.json')),prior_receipt_controls_preserved=len(load(R/'prior-receipt-before.json')),
  author_target_fallback=False,resume009_imported=False,old_proofs_rebuilt=False,old_declarations_recensused=False,unselected_manifest_trees_rehashed=False,
  reviewer_compiled_helper_objects=0,reviewer_local_declarations_measured=0,whole_sources_zero_diagnostics=True,all_fresh_objects_equal_author_final=True,
  first_attempt=dict(status='Auxiliary auditor execution failed after successful fresh6/independent all203',reason='Nested lean executable not on process PATH',evidence='evidence/failed-gate.json',preserved=True),
  completion='Reuse unchanged fresh6 objects and successful independent audit; only process PATH supplied for author auditor. No completed source build or old library repeated.',
  runs=runs,completion_runs=newruns,root_acceptance_claimed=False,original_poincare_complete=False)
 save('native-verification.json',result)
 progress('Saved fresh6 completed:203 native owned declarations,6982 measured loader,strict std3/safety,zero reviewer helper declarations. Report/freeze next.',all_owned=len(rows),actual_loader_count=len(actual))
 print('INDEPENDENT FRESH6 COMPLETE',len(rows),len(actual),len(before),flush=True)
except Exception:
 save('completion-failed.json',dict(status='FAILED',runs=newruns,error=traceback.format_exc()));raise
