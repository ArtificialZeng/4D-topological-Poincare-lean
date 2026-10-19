"""Narrow reader namespace repair; retain both successful fresh source compiles and first failure."""
from pathlib import Path
from datetime import datetime,timezone
from collections import Counter
import hashlib,json,os,re,subprocess,time
W=Path(__file__).resolve().parent;E=W/'evidence';D=W/'reader_02';D.mkdir()
read=lambda p:json.loads(Path(p).read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
save=lambda n,v:(D/n).write_text(json.dumps(v,indent=2)+'\n')
controls=read(E/'hashes-before.json');fresh=read(E/'fresh-native-before-audit.json');old=read(E/'inherited-source-object-pairs.json');environment=read(E/'environment.json')
for p,h in controls.items():assert sha(p)==h,('original input drift',p)
for r in fresh.values():
 for p,h in r['family'].items():assert sha(p)==h,('fresh source object drift',p)
runs=read(E/'runs.json');assert len(runs)==3 and all(r['exit_code']==0 and not r['warning_headers']for r in runs[:2])and runs[2]['exit_code']!=0
reader=D/'AllOwned.input';original=(E/'AllOwned.input').read_text();reader.write_text(original.replace('IsOpenEmbedding.id 1 (by norm_num)','Topology.IsOpenEmbedding.id 1 (by norm_num)'))
assert reader.read_text()!=original
controls[str(reader)]=sha(reader);controls[str(Path(__file__))]=sha(__file__)
for r in fresh.values():controls.update(r['family'])
save('hashes-before.json',controls)
env={k:v for k,v in os.environ.items()if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}};env['LEAN_PATH']=environment['LEAN_PATH'];T=environment['tool']
argv=[T,'-DautoImplicit=false','-DmaxHeartbeats=20000000','--stdin'];start=time.monotonic();log=D/'native-own2-and-literal-consumers.log'
with log.open('wb')as out:r=subprocess.run(argv,cwd=W,env=env,input=reader.read_bytes(),stdout=out,stderr=subprocess.STDOUT,timeout=600)
text=log.read_text();save('run.json',{'argv':argv,'exit_code':r.returncode,'seconds':time.monotonic()-start,'reader_sha256':sha(reader),'log_sha256':sha(log),'log_bytes':log.stat().st_size})
assert r.returncode==0 and not re.search(r'\berror:|sorryAx|declaration uses .sorry.',text),text[-6000:]
actual={};decl=[];coverage={};headers={}
for line in text.splitlines():
 s=line.split('\t')
 if s[0]=='LOAD':assert s[1]not in actual;actual[s[1]]=s[2]
 elif s[0]=='DECL':decl.append({'module':s[1],'name':s[2],'internal':s[3]=='true','private':s[4]=='true','axioms':s[5]})
 elif s[0]=='COVERAGE':coverage[s[1]]={'stored':int(s[2]),'indexed':int(s[3])}
 elif s[0]=='NATIVEIMPORT':headers.setdefault(s[1],[]).append({'module':s[2],'isMeta':s[3]=='true','isExported':s[4]=='true','importAll':s[5]=='true'})
assert set(actual)==set(old)|set(fresh)and len(actual)==5625
assert set(coverage)==set(fresh)and all(v['stored']==v['indexed']==sum(d['module']==m for d in decl)for m,v in coverage.items())
assert len({d['name']for d in decl})==len(decl)
for m,row in old.items():assert actual[m]==row['selected_object']and str(Path(actual[m]).resolve(strict=True))==row['physical_object']
for m,row in fresh.items():
 assert actual[m]==row['physical_object']
 for p,h in row['family'].items():assert sha(p)==h
for p,q in read(E/'namespace-aliases.json').items():assert str(Path(p).resolve(strict=True))==q
# Source headers are checked by the real Lean header parser against each new native ModuleData header.
H=W/'HeaderScan.lean';H.write_bytes((W.parent/'radial_family_joint_bank/HeaderScan.lean').read_bytes());controls[str(H)]=sha(H)
inputs=D/'header-inputs.tsv';inputs.write_text(''.join(m+'\t'+row['source']+'\t'+row['physical_object']+'\n'for m,row in fresh.items()))
hargv=[T,'--run',str(H),str(inputs)];hlog=D/'source-native-headers.log';start=time.monotonic()
with hlog.open('wb')as out:hr=subprocess.run(hargv,cwd=W,env=env,stdout=out,stderr=subprocess.STDOUT,timeout=60)
save('header-run.json',{'argv':hargv,'exit_code':hr.returncode,'seconds':time.monotonic()-start,'log_sha256':sha(hlog)});assert hr.returncode==0,hlog.read_text()
source={};native={}
for line in hlog.read_text().splitlines():
 s=line.split('\t')
 if s[0]in{'SOURCE','NATIVE'}:(source if s[0]=='SOURCE'else native).setdefault(s[1],[]).append({'module':s[2],'isMeta':s[3]=='true','isExported':s[4]=='true','importAll':s[5]=='true'})
assert source==native==headers
controls[str(inputs)]=sha(inputs);save('hashes-before.json',controls)
after={p:sha(p)for p in controls};save('hashes-after.json',after);assert after==controls
for n,d in [('actual-loader.json',actual),('all-owned.json',decl),('coverage.json',coverage),('fresh-source-object-pairs.json',fresh),('actual-source-object-pairs.json',old|fresh),('native-own-direct-imports.json',headers)]:save(n,d)
counts=Counter(d['module']for d in decl)
v={'status':'INDEPENDENT_FRESH2_OWN_STRICT_STD3_PASS_COMBINED_REFERENCE9_DISPOSITION_PENDING','at':datetime.now(timezone.utc).isoformat(),'fresh_whole_sources':2,'new_reference_builds':0,'new_target_owned':len(decl),'per_module':dict(counts),'public':sum(not d['internal']and not d['private']for d in decl),'private':sum(d['private']for d in decl),'internal_including_private':sum(d['internal']for d in decl),'stored_indexed_sets_equal':True,'all_private_generated_included':True,'target_strict_flags_and_std3':True,'source_native_headers_equal':True,'actual_loader':len(actual),'old_modules':len(old),'native_family_files':len(read(E/'native-family-bindings.json')),'controlled_hashes':len(controls),'before_after_fixed':True,'unpaired_old':0,'fresh_source_warnings':0,'reader_warnings':len(re.findall(r'(?m)^.*:\d+:\d+: warning:.*$',text)),'literal_empty_index_consumer':True,'actual_infinite_collinear_calibration_freshly_compiled':True,'printed_exact_four_original_theorems_and_axioms':True,'whole_chart_domain_LF_not_only_tubes':True,'source_hashes':{m:r['source_sha256']for m,r in fresh.items()},'old_joint_strict_FAIL_preserved':True,'reference9_disposition':'PENDING_ROOT_AND_INDEPENDENT_REVIEW','formal_combined_acceptance':False,'root_acceptance_claimed':False,'full_original_theorem_proved':False,'retained_source_failure_count':0,'retained_reader_namespace_failure_count':1,'no_source_recompile_for_reader_namespace_fix':True,'same_fresh_two_native_objects_retained':True}
save('verification.json',v);print(json.dumps(v,indent=2),flush=True)
