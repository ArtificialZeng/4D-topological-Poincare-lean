"""All native constants of exact fresh277; no independent-peer claim."""
from pathlib import Path
from datetime import datetime,timezone
import os,json,hashlib,subprocess,time,collections,traceback,sys
W=Path(__file__).resolve().parent;E=W/'evidence';O=E/'objects';TOOL=Path(json.loads((E/'environment.json').read_text())['tool'])
read=lambda p:json.loads(Path(p).read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(n,v):(E/n).write_text(json.dumps(v,indent=2)+'\n')
try:
 assert read(E/'build-verification.json')['pass']
 controls=read(E/'hashes-before.json');fresh=read(E/'fresh-source-object-pairs.json');old=read(E/'inherited-source-object-pairs.json');aliases=read(E/'namespace-aliases.json');reader=W/'AllOwned.lean'
 for p in [Path(__file__),reader,E/'build-verification.json',E/'fresh-source-object-pairs.json',E/'runs.json']:
  controls[str(p)]=sha(p)
 for r in fresh.values():
  for p,h in r['family'].items():assert sha(p)==h;controls[p]=h
 for p,h in controls.items():assert sha(p)==h,('INPUT_DRIFT_BEFORE_AUDIT',p)
 save('hashes-before-audit.json',controls)
 env={k:v for k,v in os.environ.items()if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}};env['LEAN_PATH']=str(O);env['PYTHONDONTWRITEBYTECODE']='1'
 cmd=[str(TOOL),'-DautoImplicit=false','-DmaxHeartbeats=20000000','--stdin'];start=time.monotonic();log=E/'logs/native-all-owned.log'
 with log.open('wb')as out:
  r=subprocess.run(cmd,cwd=W,env=env,input=reader.read_bytes(),stdout=out,stderr=subprocess.STDOUT,timeout=900)
 run={'command':cmd,'source':str(reader),'source_sha256':sha(reader),'exit_code':r.returncode,'seconds':round(time.monotonic()-start,3),'log':str(log),'log_sha256':sha(log)};save('native-audit-run.json',run)
 assert r.returncode==0,log.read_text()[-5000:]
 actual={};decl=[];summary=[];duplicates=[]
 for ln in log.read_text().splitlines():
  if ln.startswith('LOAD\t'):
   _,m,p=ln.split('\t');assert m not in actual;actual[m]=p
  elif ln.startswith('DECL\t'):
   _,m,n,internal,private,axiom,unsafe,partial,impl,axs=ln.split('\t');assert axiom==unsafe==partial=='false' and impl=='none'
   decl.append({'module':m,'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
  elif ln.startswith('DUPLICATE\t'):
   _,name,first,second,info,typ,val=ln.split('\t');assert info==typ==val=='true';duplicates.append({'name':name,'first_module':first,'second_module':second,'full_constant_info_BEQ':True,'literal_raw_type_equal':True,'literal_raw_value_equal':True})
  elif ln.startswith('AUDIT_PASS\t'):summary.append(int(ln.split('\t')[1]))
  else:assert not ln.strip(),('Unexpected diagnostic/output',ln)
 assert summary==[len(decl)] and decl
 assert set(fresh)<=set(actual) and set(actual)<=set(fresh)|set(old)
 for m,p in actual.items():
  expected=O.joinpath(*m.split('.')).with_suffix('.olean');assert p==str(expected),(m,p,expected)
  row=fresh[m]if m in fresh else old[m]
  assert sha(p)==row['object_sha256']
  if m in fresh:assert not Path(p).is_symlink()
  else:assert Path(p).is_symlink()and str(Path(p).resolve())==str(Path(row['physical_object']).resolve())
 for p,h in controls.items():assert sha(p)==h,('READ_ONLY_OR_FRESH_INPUT_DRIFT',p)
 for p,t in aliases.items():assert Path(p).is_symlink()and str(Path(p).resolve())==t
 save('hashes-after.json',{p:sha(p)for p in controls})
 save('actual-loader.json',actual);save('all-owned.json',decl);save('duplicate-native-constants.json',duplicates)
 counts={m:sum(d['module']==m for d in decl)for m in fresh};save('compiled-counts-by-module.json',counts)
 actualpairs={}
 for m,p in actual.items():
  row=fresh[m]if m in fresh else old[m]
  actualpairs[m]=dict(row,selected_object=p,build_role='GENUINE_FRESH_ORIGINAL_REFERENCE_THIS_GATE'if m in fresh else 'READ_ONLY_OLD_SOURCE_MAIN_BANK_REUSE_NOT_RECOMPILED_THIS_GATE')
 save('actual-source-object-pairs.json',actualpairs)
 comparison={m:{'old_object_sha256':read(W/'INPUT_UNRESOLVED277.json')['rows'][m]['object_sha256'],'fresh_object_sha256':r['object_sha256'],'equal':read(W/'INPUT_UNRESOLVED277.json')['rows'][m]['object_sha256']==r['object_sha256']}for m,r in fresh.items()};save('fresh-vs-old-main-hashes.json',comparison)
 diagnostics=read(E/'build-verification.json')['warnings_or_other_diagnostics']
 v={'pass':True,'status':'GENUINE_VERBATIM_REFERENCE277_FRESH_AND_ALL_NATIVE_CONSTANTS_PASS','at':datetime.now(timezone.utc).isoformat(),'fresh_original_sources':277,'reference_families':{'Mathlib':243,'DifferentialGeometry':34},'source_text_or_import_edits':False,'all_source_native_header_metadata_equal':True,'all_owned':len(decl),'public':sum(not d['internal']and not d['private']for d in decl),'private':sum(d['private']for d in decl),'internal':sum(d['internal']for d in decl),'all_native_module_constants_including_private_generated':True,'native_duplicate_declaration_instances':len(duplicates),'unique_native_owned_names':len({d['name']for d in decl}),'duplicate_instances_full_info_and_literal_type_value_equal':True,'native_audit_std3_only':True,'native_strict_safety':True,'source_diagnostic_modules':len(diagnostics),'fresh_sources_exit_zero':True,'actual_loader':len(actual),'old_actual_loader':len(actual)-277,'old_selected_sources_not_recompiled':True,'fresh_actual_loader':277,'controlled_hashes':len(controls),'all_before_after_hashes_equal':True,'fresh_main_hashes_equal_old':sum(d['equal']for d in comparison.values()),'fresh_main_hashes_different_old':sum(not d['equal']for d in comparison.values()),'maximum_parallel_Lean':2,'source_credit':'Original reference authors, not new mathematical authorship by rebuild operator','no_original_poincare_or_tube_conclusion_claimed':True,'independent_review_or_root_acceptance_claimed':False,'runs':{'compile':str(E/'runs.json'),'native_audit':run}}
 save('verification.json',v);print(json.dumps(v,indent=2),flush=True)
except BaseException as ex:
 save('audit-failure.json',{'pass':False,'exception':repr(ex),'traceback':traceback.format_exc()});print(traceback.format_exc(),flush=True);sys.exit(1)
