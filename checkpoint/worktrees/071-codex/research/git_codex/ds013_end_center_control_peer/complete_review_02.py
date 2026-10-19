"""Finish the existing fresh DS013 object after correcting only diagnostic-header counting."""
from pathlib import Path
from datetime import datetime,timezone
import json,hashlib,os,re,subprocess,time,traceback
W=Path(__file__).resolve().parent; F=W/'evidence'; E=W/'completion_02'; O=F/'objects'
A=Path('/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-013-end-center-control'); AF=A/'dev/run002/final'
N='EndCenterControl';S=W/'sources'/f'{N}.lean';obj=O/(N+'.olean')
assert not E.exists();E.mkdir();(E/'logs').mkdir()
read=lambda p:json.loads(Path(p).read_text());save=lambda n,v:(E/n).write_text(json.dumps(v,indent=2)+'\n')
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb') as f:
  for c in iter(lambda:f.read(1048576),b''):h.update(c)
 return h.hexdigest()
try:
 old=read(F/'hashes-before.json')
 for p,h in old.items():assert sha(p)==h,('original controlled input drift',p)
 er=read(F/'runs.json');assert len(er)==2 and all(r['exit_code']==0 for r in er)
 assert sha(S)==er[1]['source_sha256']=='ae948aa61ff0511667edcc83c470cf2b997e40e1058e8a2826afd4c76f870a5b'
 assert sha(obj)==er[1]['object_sha256']=='02dc4b02cffcf6099a4864143a0427d038bb63d48280691528cde5a2ad2da616'
 srclog=F/'logs/fresh-complete-source.log';assert sha(srclog)==er[1]['log_sha256']
 headers=[l for l in srclog.read_text().splitlines() if re.search(r':\d+:\d+: warning:',l)]
 assert len(headers)==3
 save('source-warning-census.json',{'count':3,'headers':headers,'old_naive_substring_count':4,'cause':'The unused-variable hint contains the text silence this warning:','source_warnings_suppressed':False,'source_recompiled_for_reader_fix':False})
 pairs=read(F/'inherited-source-object-pairs.json');families=read(F/'native-family-bindings.json');aliases=read(F/'namespace-aliases.json')
 reader=F/'AllOwned.input';envinfo=read(F/'environment.json');T=Path(envinfo['tool'])
 base={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
 base['PYTHONDONTWRITEBYTECODE']='1';env=dict(base,LEAN_PATH=envinfo['LEAN_PATH'])
 save('environment.json',dict(envinfo,phase='AUDIT_EXISTING_SUCCESSFULLY_FRESH_COMPILED_OBJECT',original_compile_runs=str(F/'runs.json'),new_source_compiles_in_this_phase=0))
 fresh_locks={str(p):sha(p) for p in O.iterdir() if p.is_file() and not p.is_symlink()};save('fresh-native-before-audit.json',fresh_locks)
 controls=dict(old)
 for p in [Path(__file__),F/'runs.json',F/'failed-runs.json',F/'failure.txt',srclog,E/'environment.json',E/'source-warning-census.json',*map(Path,fresh_locks)]:controls[str(p.resolve())]=sha(p)
 save('hashes-before.json',controls);print('PINNED',len(controls),'including successful existing fresh target',flush=True)
 cmd=[str(T),'-DautoImplicit=false','-DmaxHeartbeats=4000000','--stdin'];st=time.monotonic()
 p=subprocess.run(cmd,cwd=W,env=env,input=reader.read_text(),text=True,capture_output=True,timeout=300)
 txt=p.stdout+p.stderr;log=E/'logs/native-all-owned-and-literal-consumers.log';log.write_text(txt)
 rr={'label':'native-all-owned-and-literal-consumers','argv':cmd,'exit_code':p.returncode,'seconds':time.monotonic()-st,'reader_sha256':sha(reader),'target_object_sha256':sha(obj),'log_sha256':sha(log),'output_bytes':len(txt.encode()),'diagnostic_warning_headers':len(re.findall(r':\d+:\d+: warning:',txt)),'diagnostic_error_headers':len(re.findall(r':\d+:\d+: error:',txt))}
 save('runs.json',[rr]);print('native audit',p.returncode,len(txt.encode()),round(rr['seconds'],2),flush=True)
 assert p.returncode==0 and not re.search(r'\berror:|sorryAx|declaration uses .sorry.',txt),txt[-14000:]
 actual={};decl=[];coverage=None
 for l in txt.splitlines():
  if l.startswith('LOAD\t'):
   _,m,p0=l.split('\t');assert m not in actual;actual[m]=p0
  elif l.startswith('DECL\t'):
   _,n,internal,private,axs=l.split('\t');decl.append({'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
  elif l.startswith('COVERAGE\t'):
   _,a,b=l.split('\t');coverage={'stored':int(a),'indexed':int(b)}
 assert set(actual)==set(pairs)|{N} and actual[N]==str(obj)
 for m,r in pairs.items():assert actual[m]==r['selected_object'] and str(Path(actual[m]).resolve(strict=True))==r['physical_object']
 assert len(decl)==len({d['name'] for d in decl})==coverage['stored']==coverage['indexed']==21
 assert {d['name'] for d in decl}=={d['name'] for d in read(AF/'all-owned.json')}
 assert sum(d['internal'] for d in decl)==5 and not any(d['private'] for d in decl)
 for q,p0 in aliases.items():assert str(Path(q).resolve(strict=True))==p0
 after={p0:sha(p0) for p0 in controls};save('hashes-after.json',after);assert after==controls
 fresh_after={p0:sha(p0) for p0 in fresh_locks};save('fresh-native-after-audit.json',fresh_after);assert fresh_locks==fresh_after
 fresh={N:{'source':str(S),'source_sha256':sha(S),'original_source':str(A/S.name),'selected_object':str(obj),'physical_object':str(obj),'object_sha256':sha(obj),'role':'INDEPENDENT_PEER_FRESH_COMPLETE_SOURCE','family':fresh_locks}}
 save('actual-loader.json',actual);save('all-owned.json',decl);save('coverage.json',coverage);save('fresh-source-object-pairs.json',fresh);save('actual-source-object-pairs.json',pairs|fresh)
 av=read(A/'FINAL_FREEZE.json');overlap=read(F/'old277-overlap.json')['actual_overlap'];assert overlap==[]
 v={'status':'DS013_INDEPENDENT_FRESH_SOURCE_AND_CORRECTED_READER_STRICT_STD3_PASS','at':datetime.now(timezone.utc).isoformat(),'source_sha256':sha(S),'source_lines':341,'target_object_sha256':sha(obj),'object_matches_author':sha(obj)==av['target_family']['main_sha256'],'author_object_sha256':av['target_family']['main_sha256'],'compile_options_differ_from_author':'peer maxHeartbeats4000000 versus author8000000; source bytes identical; no byte-identity claim','fresh_whole_sources':1,'source_recompiled_after_metadata_failure':False,'new_reference_builds':0,'all_owned':21,'noninternal_nonprivate':16,'internal_including_private':5,'private':0,'stored_indexed_sets_equal':True,'strict_safety':True,'standard_three_only':True,'source_errors':0,'source_warnings':3,'reader_warnings':rr['diagnostic_warning_headers'],'reader_errors':rr['diagnostic_error_headers'],'actual_loader':len(actual),'old_selected_modules':len(pairs),'native_family_files':len(families),'original_precompile_controlled_hashes':len(old),'completion_controlled_hashes_including_fresh':len(controls),'original_precompile_inputs_unchanged_through_final_audit':True,'fresh_native_fixed_through_audit':True,'author_regular_artifacts_verified':len(read(W/'AUTHOR_INTAKE_FREEZE.json')['files']),'historical_index_mismatch_preserved_with_root_qualification':True,'literal_generic_consumers':True,'actual_chart_parametric_Fin2_and_Empty':True,'original_u_f_retained':True,'no_supplied_q_or_properness_or_Newman':True,'actual_old277_overlap':overlap,'author_development_fallback':False,'old_library_rebuilt_or_strictly_reaudited':False,'reviewer_drafted_contract_not_proof':True,'root_integration_claimed':False,'tube_or_S2_claimed':False,'original_compile_runs':er,'completion_runs':[rr]}
 save('verification.json',v);print(json.dumps({k:v[k] for k in ['status','all_owned','actual_loader','source_warnings','reader_warnings','original_precompile_controlled_hashes','completion_controlled_hashes_including_fresh']}),flush=True)
except Exception:
 (E/'failure.txt').write_text(traceback.format_exc());raise
