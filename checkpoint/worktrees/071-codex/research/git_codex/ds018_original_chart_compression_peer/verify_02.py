from pathlib import Path
from datetime import datetime,timezone
import json,hashlib,os,subprocess,time,re,traceback,collections
W=Path(__file__).resolve().parent;C=W.parent;L=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182');T=L/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
I=Path('/Users/zeng/Lean4D-worktrees/integration');B=I/'coord/milestones/CX-ORIGINAL-CENTER-COMPRESSION-INTEGRATION';BE=B/'prepared-20261018T174419Z-e172413e';A=Path('/Users/zeng/Lean4D-worktrees/deepseek-6/research/git_deepseek/DS-018-original-chart-compression')
N='OriginalChartCompression';S=W/'sources'/f'{N}.lean';E=W/'evidence_02';O=E/'objects';assert not E.exists();E.mkdir();O.mkdir();(E/'logs').mkdir()
read=lambda p:json.loads(Path(p).read_text())
def sha(p):
 h=hashlib.sha256()
 with Path(p).open('rb') as f:
  for b in iter(lambda:f.read(1048576),b''):h.update(b)
 return h.hexdigest()
save=lambda n,v:(E/n).write_text(json.dumps(v,indent=2)+'\n')
controls={};runs=[];aliases={};native={}
def pin(p,h=None):
 p=Path(p).resolve(strict=True);s=str(p)
 if s in controls: assert h is None or controls[s]==h;return
 a=sha(p);assert h is None or a==h,('INPUT_DRIFT',s,h,a);controls[s]=a
base={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}};base['PYTHONDONTWRITEBYTECODE']='1'
def run(label,src,env,out=None,runargs=None):
 cmd=[str(T),'-DautoImplicit=false','-DmaxHeartbeats=8000000']
 if out:cmd+=['--root='+str(W/'sources'),str(src),'-o',str(out),'-i',str(out.with_suffix('.ilean'))]
 elif runargs is not None:cmd+=['--run',str(src)]+runargs
 else:cmd+=['--stdin']
 st=time.monotonic();p=subprocess.run(cmd,input=src.read_text() if not out and runargs is None else None,cwd=W,env=env,text=True,capture_output=True,timeout=600);txt=p.stdout+p.stderr;log=E/'logs'/(label+'.log');log.write_text(txt)
 r={'label':label,'command':cmd,'exit_code':p.returncode,'seconds':time.monotonic()-st,'source_sha256':sha(src),'log_sha256':sha(log),'warnings':len(re.findall(r'^.*?:\d+:\d+: warning:',txt,re.M)),'errors':len(re.findall(r'\berror:',txt))};runs.append(r);save('runs.json',runs);print(label,p.returncode,len(txt),round(r['seconds'],1),flush=True)
 assert p.returncode==0 and not re.search(r'\berror:|sorryAx|declaration uses .sorry.',txt),txt[-14000:]
 return txt
try:
 intake=read(W/'AUTHOR_INTAKE_FREEZE.json')
 for rel,r in intake['files'].items():pin(A/rel,r['sha256'])
 assert sha(S)==sha(A/S.name)=='117af672955d128faa2f758e8938127e613f03da93b15057c5b8742518c8e373'
 pin(S);pin(T,'d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf')
 acceptance=read(B/'L1_ACCEPTED.json');assert acceptance['level']=='L1' and acceptance['target_strict_std3'] and acceptance['all_owned']==10
 pin(B/'L1_ACCEPTED.json');pin(I/acceptance['kernel_receipt'],acceptance['kernel_receipt_sha256']);pin(I/acceptance['ready_receipt'],acceptance['ready_receipt_sha256'])
 for n in ['actual-source-object-pairs.json','fresh-source-object-pairs.json','native-family-bindings.json','actual-loader.json','KERNEL_SOURCE_POSTCHECK.json','HEAD_INDEX_STATE_PRESERVED.json']:pin(BE/n)
 peer=C/'original_center_compression_peer';pin(peer/'FINAL_REVIEW_FREEZE.json',acceptance['peer_final_sha256'])
 for r in read(peer/'FINAL_REVIEW_FREEZE.json')['files']:pin(peer/r['path'],r['sha256'])
 disp=C/'reference_generated_recursion_disposition'
 for n in ['DISPOSITION.json','FINAL_DISPOSITION.json','REPORT.md']:pin(disp/n)
 pairs=read(BE/'actual-source-object-pairs.json');recorded_loader=read(BE/'actual-loader.json');expected={m:r['selected_object'] for m,r in pairs.items()};assert len(pairs)==len(expected)==len(recorded_loader)==6369 and N not in pairs
 for m,p in recorded_loader.items():assert Path(p).resolve(strict=True)==Path(pairs[m]['physical_object']).resolve(strict=True)
 save('accepted-integration-loader-alias-normalization.json',{'recorded_loader_sha256':sha(BE/'actual-loader.json'),'selected_pair_loader':expected,'alias_path_differences':sum(recorded_loader[m]!=p for m,p in expected.items()),'same_physical_objects':True,'new_objects_introduced':False})
 authorlog=(A/'evidence/logs/all-owned.log').read_text();authorload={x.split('\t')[1]:x.split('\t')[2] for x in authorlog.splitlines() if x.startswith('LOAD\t')};assert len(authorload)==6370
 assert {m:p for m,p in authorload.items() if m!=N}==expected
 oldprefixes=[Path(read(B/'20261018T174438Z/verification.json')['objects'])]+[Path(p) for p in read(BE/'environment.json')['LEAN_PATH'].split(os.pathsep)]
 suffixes=['.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean']
 for m,r in pairs.items():
  pin(r['source'],r['source_sha256']);pin(r['physical_object'],r['object_sha256']);assert expected[m]==r['selected_object'];obj=Path(r['physical_object']);selected=Path(r['selected_object']);assert selected.resolve(strict=True)==obj.resolve(strict=True)
  rows=r['family'];fh={str(Path(z['physical']).resolve()):z['sha256'] for z in rows} if isinstance(rows,list) else {str(Path(p).resolve()):h for p,h in rows.items()}
  fam=[]
  for suf in suffixes:
   p=obj.with_suffix(suf);q=selected.with_suffix(suf)
   if not p.is_file():assert not q.exists();continue
   assert q.resolve(strict=True)==p.resolve(strict=True)
   h=r['object_sha256'] if suf=='.olean' else fh.get(str(p.resolve()));assert h is not None,('unbound native',m,str(p))
   pin(p,h);native[str(p.resolve())]=h;aliases[str(q)]=str(p.resolve());fam.append({'selected':str(q),'physical':str(p.resolve()),'sha256':h})
  r['family']=fam;r['old_not_rebuilt_or_reaudited']=True
 for pref in [O]+oldprefixes:
  for suf in suffixes:assert not (pref/(N+suf)).exists(),('target fallback',pref,suf)
 version=subprocess.check_output([str(T),'--version'],text=True,env=base).strip();assert 'version 4.35.0,' in version
 env=dict(base,LEAN_PATH=os.pathsep.join(map(str,[O]+oldprefixes)));priorenv=dict(base,LEAN_PATH=os.pathsep.join(map(str,oldprefixes)))
 prior=E/'PriorLoader.input';prior.write_text('''import OriginalCenterCompression
import Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
''')
 reader=E/'AllOwned.input';reader.write_text('''import OriginalChartCompression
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
  if env.header.moduleNames[idx]! == `OriginalChartCompression then
   for ci in env.header.moduleData[idx]!.constants do
    let n := ci.name
    let some k := env.checked.get.find? n | throwError "Missing checked constant {n}"
    unless k == ci do throwError "Stored/checked constant mismatch {n}"
    stored := stored.push n
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected safety {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
 for (n, _) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   if env.header.moduleNames[i.toNat]! == `OriginalChartCompression then indexed := indexed.push n
 unless stored.size == indexed.size && stored.all indexed.contains do throwError "Ownership mismatch"
 liftIO <| IO.println s!"COVERAGE\\t{stored.size}\\t{indexed.size}"
open DSOriginalChartCompression
#check @exists_original_chart_compression
#check @identity_chart_singleton_calibration
#check @empty_index_calibration
#check @all_centers_good_calibration
#print axioms exists_original_chart_compression
#print axioms identity_chart_singleton_calibration
#print axioms empty_index_calibration
#print axioms all_centers_good_calibration
''')
 scan=C/'radial_family_joint_bank/HeaderScan.lean';pin(scan)
 save('environment.json',{'tool':str(T),'tool_sha256':sha(T),'version':version,'LEAN_PATH':env['LEAN_PATH'],'old_prefixes':list(map(str,oldprefixes)),'initial_target_prefix_empty':True,'target_absent_all_old_prefixes':True,'author_development_target_fallback':False,'reference_rebuilds':0,'source_rebuilds':[N],'accepted_old_receipt':str(B/'L1_ACCEPTED.json'),'old_exact_reference_disposition':'06bb278bd2cff40305d0102037e7661876865b5c'})
 save('inherited-source-object-pairs.json',pairs);save('native-family-bindings.json',native);save('namespace-aliases.json',aliases)
 for p in [W/'SOURCE_FREEZE.json',W/'AUTHOR_INTAKE_FREEZE.json',W/'CONTRACT.md',Path(__file__),prior,reader,E/'environment.json',E/'inherited-source-object-pairs.json',E/'native-family-bindings.json',E/'namespace-aliases.json']:pin(p)
 save('hashes-before.json',controls);print('PROSPECTIVE_BOUND',len(controls),'native',len(native),flush=True)
 oldlog=run('accepted-old-loader',prior,priorenv);assert {x.split('\t')[1]:x.split('\t')[2] for x in oldlog.splitlines()}==expected
 sourcelog=run('fresh-complete-source',S,env,O/(N+'.olean'));assert sourcelog==''
 freshlocks={str(p):sha(p) for p in O.rglob('*') if p.is_file()};save('fresh-native-before-audit.json',freshlocks)
 audit=run('native-all-owned',reader,env);actual={};decl=[];coverage=[]
 for x in audit.splitlines():
  parts=x.split('\t')
  if parts[0]=='LOAD':actual[parts[1]]=parts[2]
  elif parts[0]=='DECL':decl.append({'name':parts[1],'internal':parts[2]=='true','private':parts[3]=='true','axioms':parts[4]})
  elif parts[0]=='COVERAGE':coverage=list(map(int,parts[1:]))
 assert len(actual)==6370 and {m:p for m,p in actual.items() if m!=N}==expected
 obj=O/(N+'.olean');assert actual[N]==str(obj) and not obj.is_symlink()
 assert len(decl)==len({r['name'] for r in decl})==21 and coverage==[21,21] and sum(x['internal'] for x in decl)==1 and not any(x['private'] for x in decl)
 assert {r['name'] for r in decl}=={x.split('\t')[2] for x in authorlog.splitlines() if x.startswith('DECL\t')}
 fresh={N:{'source':str(S),'source_sha256':sha(S),'original_source':str(A/S.name),'selected_object':str(obj),'physical_object':str(obj),'object_sha256':sha(obj),'family':freshlocks,'role':'INDEPENDENT_FULL_SOURCE_PEER_FRESH'}}
 allpairs=pairs|fresh;scaninput=E/'native-headers.tsv';scaninput.write_text(''.join(f'{m}\t{r["source"]}\t{r["selected_object"]}\n' for m,r in allpairs.items()))
 headerlog=run('native-source-import-closures',scan,env,runargs=[str(scaninput)]);sourceimports=collections.defaultdict(list);nativeimports=collections.defaultdict(list)
 for x in headerlog.splitlines():
  p=x.split('\t')
  if p[0]=='SOURCE':sourceimports[p[1]].append(p[2:])
  elif p[0]=='NATIVE':nativeimports[p[1]].append(p[2:])
 assert N in nativeimports and any(r[0]=='OriginalCenterCompression' for r in nativeimports[N])
 seen=set();todo=[N]
 while todo:
  m=todo.pop()
  if m in seen:continue
  assert m in actual;seen.add(m);todo.extend(r[0] for r in nativeimports[m])
 auditonly=sorted(set(actual)-seen)
 save('native-source-imports.json',{'source':dict(sourceimports),'native':dict(nativeimports)})
 save('dependency-scope.json',{'mathematical_source_module_import_closure':sorted(seen),'module_import_closure_count':len(seen),'audit_import_Lean_only':auditonly,'audit_only_count':len(auditonly),'all_actual_loader_count':len(actual),'note':'Native module-import closure from full target; not theorem-expression closure. Import Lean reader extras are separately identified and fully hash-bound.'})
 for q,p in aliases.items():assert str(Path(q).resolve(strict=True))==p
 after={p:sha(p) for p in controls};save('hashes-after.json',after);assert after==controls
 freshafter={p:sha(p) for p in freshlocks};save('fresh-native-after-audit.json',freshafter);assert freshafter==freshlocks
 save('actual-loader.json',actual);save('all-owned.json',decl);save('coverage.json',{'stored':21,'indexed':21,'checked_identical':True});save('fresh-source-object-pairs.json',fresh);save('actual-source-object-pairs.json',allpairs)
 v={'status':'DS018_INDEPENDENT_FRESH_FULL_SOURCE_ALL_OWNED_STRICT_STD3_PASS','at':datetime.now(timezone.utc).isoformat(),'source_sha256':sha(S),'source_lines':291,'target_object_sha256':sha(obj),'author_target_object_sha256':sha(A/'objects'/obj.name),'object_matches_author':sha(obj)==sha(A/'objects'/obj.name),'fresh_sources':1,'new_reference_rebuilds':0,'all_owned':21,'public_noninternal':20,'generated_internal':1,'private':0,'native_stored_indexed_checked_equal':True,'strict_safety':True,'std3_only':True,'source_warnings':0,'source_errors':0,'reader_warnings':runs[2]['warnings'],'actual_loader':len(actual),'source_import_module_closure_count':len(seen),'audit_only_module_count':len(auditonly),'old_modules':len(pairs),'old_native_family_files':len(native),'controlled_hashes':len(controls),'before_after_fixed':True,'fresh_native_fixed':True,'author_development_target_fallback':False,'old_reference_disposition':'06bb278bd2cff40305d0102037e7661876865b5c','old_whole_library_strict_pass_claimed':False,'author_final_manufactured':False,'geometric_scope':'Original chart center compression with literal full carrier image transport, not whole carriers into E or S2','root_integration_claimed':False,'runs':runs}
 save('verification.json',v);print(json.dumps(v,indent=2),flush=True)
except Exception:
 (E/'failure.txt').write_text(traceback.format_exc());save('failed-runs.json',runs);raise
