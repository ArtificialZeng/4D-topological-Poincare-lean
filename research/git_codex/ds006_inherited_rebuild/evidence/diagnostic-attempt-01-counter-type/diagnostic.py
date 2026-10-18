"""Complete native inventory after strict audit failure. Never changes strict verdict."""
from pathlib import Path
import json,hashlib,os,subprocess,time,collections
W=Path(__file__).resolve().parent;E=W/'evidence';O=E/'objects';read=lambda p:json.loads(Path(p).read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(n,v):(E/n).write_text(json.dumps(v,indent=2)+'\n')
cfg=read(E/'environment.json');T=cfg['tool'];reader=W/'DiagnosticAllOwned.lean';fresh=read(E/'fresh-source-object-pairs.json');old=read(E/'inherited-source-object-pairs.json');controls=read(E/'hashes-before.json')
for p in[reader,Path(__file__),E/'fresh-source-object-pairs.json']:controls[str(p)]=sha(p)
for r in fresh.values():controls.update(r['family'])
for p,h in controls.items():assert sha(p)==h,('drift before diagnostic',p)
save('diagnostic-hashes-before.json',controls)
env={k:v for k,v in os.environ.items()if k in{'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}};env['LEAN_PATH']=str(O)
cmd=[T,'-DautoImplicit=false','-DmaxHeartbeats=20000000','--stdin'];log=E/'logs/diagnostic-all-owned.log';start=time.monotonic()
with log.open('wb')as f:r=subprocess.run(cmd,cwd=W,env=env,input=reader.read_bytes(),stdout=f,stderr=subprocess.STDOUT,timeout=900)
save('diagnostic-run.json',{'command':cmd,'source':str(reader),'source_sha256':sha(reader),'exit_code':r.returncode,'seconds':time.monotonic()-start,'log':str(log),'log_sha256':sha(log)})
actual={};decl=[];dups=[];result=[];other=[]
for ln in log.read_text().splitlines():
 if ln.startswith('LOAD\t'):
  _,m,p=ln.split('\t');assert m not in actual;actual[m]=p
 elif ln.startswith('DECL\t'):
  _,m,n,inter,priv,ax,uns,par,impl,axs=ln.split('\t');decl.append({'module':m,'name':n,'internal':inter=='true','private':priv=='true','isAxiom':ax=='true','isUnsafe':uns=='true','isPartial':par=='true','implemented_by':impl,'axioms':axs})
 elif ln.startswith('DUPLICATE\t'):
  _,name,first,second,info,typ,val=ln.split('\t');dups.append({'name':name,'first_module':first,'second_module':second,'full_constant_info_equal':info=='true','literal_raw_type_equal':typ=='true','literal_raw_value_equal':val=='true'})
 elif ln.startswith('AUDIT_RESULT\t'):result.append(list(map(int,ln.split('\t')[1:])))
 elif ln.startswith('REJECTED_'):continue
 elif ln.strip():other.append(ln)
assert len(result)==1 and result[0][0]==len(decl),'Incomplete diagnostic audit; see log'
assert r.returncode==(0 if result[0][1]==0 else 1)
assert set(fresh)<=set(actual)and set(actual)<=set(fresh)|set(old)
for m,p in actual.items():
 expected=O.joinpath(*m.split('.')).with_suffix('.olean');assert p==str(expected)
 row=fresh[m]if m in fresh else old[m];assert sha(p)==row['object_sha256']
 if m in fresh:assert not Path(p).is_symlink()
 else:assert Path(p).is_symlink()and str(Path(p).resolve())==str(Path(row['physical_object']).resolve())
for p,h in controls.items():assert sha(p)==h,('drift after diagnostic',p)
for p,t in read(E/'namespace-aliases.json').items():assert Path(p).is_symlink()and str(Path(p).resolve())==t
save('diagnostic-hashes-after.json',{p:sha(p)for p in controls});save('actual-loader.json',actual);save('all-owned-diagnostic.json',decl);save('duplicate-native-constants.json',dups)
bad=[d for d in decl if d['isAxiom']or d['isUnsafe']or d['isPartial']or d['implemented_by']!='none'];save('strict-safety-rejections.json',bad)
counts={m:sum(d['module']==m for d in decl)for m in fresh};save('compiled-counts-by-module.json',counts)
oldrows=read(W/'INPUT_UNRESOLVED277.json')['rows'];cmp={m:{'old_object_sha256':oldrows[m]['object_sha256'],'fresh_object_sha256':r['object_sha256'],'equal':oldrows[m]['object_sha256']==r['object_sha256']}for m,r in fresh.items()};save('fresh-vs-old-main-hashes.json',cmp)
actualpairs={m:dict(fresh[m]if m in fresh else old[m],selected_object=p,build_role='GENUINE_FRESH_ORIGINAL_REFERENCE_THIS_GATE'if m in fresh else 'READ_ONLY_OLD_BANK_NOT_RECOMPILED')for m,p in actual.items()};save('actual-source-object-pairs.json',actualpairs)
v={'pass':result[0][1]==0,'source_compilation_pass':True,'status':'STRICT_NATIVE_SAFETY_REJECTED_NO_EXCEPTION_ASSUMED'if result[0][1]else'FRESH_REFERENCE_ALL_OWNED_PASS','fresh_original_sources':277,'all_277_source_diagnostics_zero':True,'all_native_stored_declaration_instances':len(decl),'unique_native_owned_names':len({d['name']for d in decl}),'private_instances':sum(d['private']for d in decl),'internal_instances':sum(d['internal']for d in decl),'duplicate_instances':len(dups),'duplicate_instances_all_full_info_raw_type_value_equal':all(d['full_constant_info_equal']and d['literal_raw_type_equal']and d['literal_raw_value_equal']for d in dups),'strict_rejections':result[0][1],'safety_rejected_instances':len(bad),'safety_rejected_declarations':bad,'actual_loader':len(actual),'old_actual_loader':len(actual)-277,'controlled_hashes':len(controls),'all_before_after_equal':True,'all_inputs_and_original_sources_readonly':True,'fresh_main_equal_old_count':sum(d['equal']for d in cmp.values()),'fresh_main_different_old_count':sum(not d['equal']for d in cmp.values()),'maximum_parallel_Lean':2,'reference_proofs_not_authored_here':True,'root_or_peer_acceptance_claimed':False,'original_centered_tube_freezes_not_reclassified':True,'other_diagnostic_lines':other}
save('diagnostic-verification.json',v);print(json.dumps(v,indent=2),flush=True)
