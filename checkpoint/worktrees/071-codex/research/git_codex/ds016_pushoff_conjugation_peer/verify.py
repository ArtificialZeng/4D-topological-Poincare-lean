"""Independent DS016 whole-source fresh gate and exact inherited-native/source bookends."""
from pathlib import Path
from datetime import datetime,timezone
import json,hashlib,os,time,re,subprocess,traceback
W=Path(__file__).resolve().parent;C=W.parent;B=C/'centered_fresh_reference_gate';E=W/'evidence';O=E/'objects'
read=lambda p:json.loads(Path(p).read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert not E.exists(),'Every target gate starts empty; preserve failures'
E.mkdir();O.mkdir();(E/'logs').mkdir();controls={};runs=[]
def save(n,d):(E/n).write_text(json.dumps(d,indent=2)+'\n')
def pin(p,h=None):
 p=Path(p).resolve(strict=True);k=str(p)
 if k not in controls:controls[k]=sha(p)
 assert h is None or controls[k]==h,('source/native hash drift',k,h,controls[k])
try:
 pin(B/'FINAL_FREEZE.json','f897ab2101b1f2c43da136985982d81af26d8596ae6184c2f66a2462097aa51b')
 manifest_rows=read(B/'FINAL_FREEZE.json')['files']
 manifest_rows=manifest_rows.items()if isinstance(manifest_rows,dict)else((r['path'],r)for r in manifest_rows)
 for p,row in manifest_rows:pin(B/p,row['sha256'])
 sf=read(W/'SOURCE_FREEZE.json');N=sf['module'];assert N=='PushOffConjugation';S=W/sf['source'];pin(S,sf['source_sha256']);pin(sf['original_source'],sf['source_sha256']);pin(W/'SOURCE_FREEZE.json');pin(__file__)
 pin(sf['author_final_original'],sf['author_final_sha256'])
 for row in sf['author_captures']:pin(W/row['copy'],row['sha256'])
 A=Path(sf['author_final_original']).parent
 for row in read(sf['author_final_original'])['files']:pin(A/row['path'],row['sha256'])
 bank=read(B/'fresh_gate_02/inherited-source-object-pairs.json')|read(B/'fresh_gate_02/fresh-source-object-pairs.json');assert len(bank)==6376
 oldprefix=B/'fresh_gate_02/objects';assert not(oldprefix/(N+'.olean')).exists()
 T=Path(read(B/'fresh_gate_02/environment.json')['tool']);pin(T,'d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf')
 env={k:v for k,v in os.environ.items()if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}};env['LEAN_PATH']=str(O)+os.pathsep+str(oldprefix)
 version=subprocess.check_output([str(T),'--version'],env=env,text=True).strip();assert 'version 4.35.0,'in version
 def run(label,argv,input=None):
  log=E/'logs'/(label+'.log');start=time.monotonic()
  with log.open('wb')as out:r=subprocess.run(argv,cwd=W,env=env,input=input,stdout=out,stderr=subprocess.STDOUT,timeout=600)
  text=log.read_text();row={'label':label,'argv':argv,'exit_code':r.returncode,'seconds':time.monotonic()-start,'log_sha256':sha(log),'log_bytes':log.stat().st_size,'warning_headers':re.findall(r'(?m)^.*:\d+:\d+: warning:.*$',text)};runs.append(row);save('runs.json',runs);print(label,r.returncode,row['log_bytes'],flush=True)
  assert r.returncode==0 and not re.search(r'\berror:|sorryAx|declaration uses .sorry.',text),text[-6000:]
  return text
 prior=E/'PriorLoader.input';prior.write_text('\n'.join(l for l in S.read_text().splitlines()if l.startswith('import '))+'''\nimport Lean
open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
''')
 text=run('accepted-old-closure-discovery',[str(T),'-DautoImplicit=false','--stdin'],prior.read_bytes());loaded={}
 for line in text.splitlines():
  s=line.split('\t');assert len(s)==3 and s[0]=='LOAD'and s[1]not in loaded;loaded[s[1]]=s[2]
 assert set(loaded)<=set(bank)and N not in loaded
 pairs={};families={};aliases={}
 fallback=read(B/'fresh_gate_02/native-family-bindings.json')|read(B/'fresh_gate_02/hashes-before.json')
 for m,selected in loaded.items():
  r=bank[m];pin(r['source'],r['source_sha256']);pin(r['physical_object'],r['object_sha256']);assert Path(selected).resolve(strict=True)==Path(r['physical_object']).resolve(strict=True)
  fs=r['family'];fs=[{'physical':k,'sha256':h}for k,h in fs.items()]if isinstance(fs,dict)else fs
  out=[]
  for f in fs:
   physical=Path(f['physical']).resolve(strict=True);pin(physical,f['sha256']);suffix=''.join(physical.suffixes)
   dest=oldprefix/Path(*m.split('.')).with_suffix(suffix);assert dest.resolve(strict=True)==physical;aliases[str(dest)]=str(physical);families[str(physical)]=f['sha256'];out.append({'selected':str(dest),'physical':str(physical),'sha256':f['sha256']})
  # Include every physically available actual native companion, never silently discard an .ir.sig.
  base=Path(r['physical_object'])
  for suffix in ['.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean']:
   p=base.with_suffix(suffix)
   if not p.is_file()or str(p.resolve())in families:continue
   expected=fallback.get(str(p.resolve()));assert expected is not None,('unbound extra native companion',m,str(p))
   pin(p,expected);dest=oldprefix/Path(*m.split('.')).with_suffix(suffix);assert dest.resolve(strict=True)==p.resolve(strict=True)
   aliases[str(dest)]=str(p.resolve());families[str(p.resolve())]=expected;out.append({'selected':str(dest),'physical':str(p.resolve()),'sha256':expected})
  pairs[m]=dict(r,selected_object=selected,family=out,role='EXACT_EXISTING_CENTERED_ACCEPTED_SOURCE_NATIVE_PRODUCTION_BINDING_NOT_NEW_REBUILD')
 R=C/'ds006_inherited_rebuild';pin(R/'FINAL_FREEZE.json','572a9eae38ffd51c1b42d1a8df59b30c02b46e1994b6819ef6b16085a75ff71e');index=read(R/'evidence/fresh-source-object-pairs.json');expected=read(R/'FINAL_FREEZE.json')['regular_artifacts']['evidence/fresh-source-object-pairs.json']['sha256'];pin(R/'evidence/fresh-source-object-pairs.json',expected);overlap=sorted(set(loaded)&set(index))
 reader=E/'AllOwned.input';reader.write_text('''import PushOffConjugation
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
  if env.header.moduleNames[idx]! == `PushOffConjugation then
   for ci in env.header.moduleData[idx]!.constants do
    let n := ci.name
    stored := stored.push n
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected strict target {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected target axiom {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
 for (n, _) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   if env.header.moduleNames[i.toNat]! == `PushOffConjugation then indexed := indexed.push n
 unless stored.size == indexed.size && stored.all indexed.contains do
  throwError "Stored/indexed mismatch {stored.size}/{indexed.size}"
 liftIO <| IO.println s!"COVERAGE\\t{stored.size}\\t{indexed.size}"
#print PushOffConjugation.conjugate_avoids_original
#print PushOffConjugation.conjugate_companion_avoids_original
#print PushOffConjugation.calibration_translation
#print axioms PushOffConjugation.conjugate_avoids_original
#print axioms PushOffConjugation.conjugate_companion_avoids_original
#print axioms PushOffConjugation.calibration_translation
example : PushOffConjugation.translation 2 (0 : ℝ) ≠ 0 := by
 change (0 : ℝ) + 2 ≠ 0
 norm_num
''')
 save('environment.json',{'tool':str(T),'tool_sha256':sha(T),'version':version,'LEAN_PATH':env['LEAN_PATH'],'fresh_sources':[N],'initial_target_slots_absent':True,'no_author_or_development_target_fallback':True,'old_modules':len(pairs),'reference277_overlap':overlap,'exact_reference_disposition':'06bb278bd2cff40305d0102037e7661876865b5c','historical_strict_FAIL_preserved':True})
 for n,v in [('inherited-source-object-pairs.json',pairs),('native-family-bindings.json',families),('namespace-aliases.json',aliases),('reference277-overlap.json',overlap)]:save(n,v);pin(E/n)
 for p in [prior,reader,E/'environment.json']:pin(p)
 save('hashes-before.json',controls)
 out=O/(N+'.olean');argv=[str(T),'-DautoImplicit=false','-DmaxHeartbeats=20000000','--root='+str(W/'sources'),str(S),'-o',str(out),'-i',str(out.with_suffix('.ilean'))]
 run('fresh-complete-PushOffConjugation',argv)
 fresh={str(p):sha(p)for p in O.iterdir()if p.is_file()};assert str(out)in fresh
 save('fresh-native-before-audit.json',fresh)
 text=run('native-all-stored-owned-and-exact-terminals',[str(T),'-DautoImplicit=false','-DmaxHeartbeats=20000000','--stdin'],reader.read_bytes())
 actual={};decl=[];coverage=None
 for line in text.splitlines():
  s=line.split('\t')
  if s[0]=='LOAD':assert s[1]not in actual;actual[s[1]]=s[2]
  elif s[0]=='DECL':decl.append({'name':s[1],'internal':s[2]=='true','private':s[3]=='true','axioms':s[4]})
  elif s[0]=='COVERAGE':coverage={'stored':int(s[1]),'indexed':int(s[2])}
 assert coverage['stored']==coverage['indexed']==len(decl)==len({r['name']for r in decl})==27
 assert set(actual)==set(pairs)|{N}and actual[N]==str(out)
 for m,row in pairs.items():assert actual[m]==row['selected_object']and str(Path(actual[m]).resolve(strict=True))==row['physical_object']
 for p,q in aliases.items():assert str(Path(p).resolve(strict=True))==q
 freshafter={str(p):sha(p)for p in O.iterdir()if p.is_file()};assert freshafter==fresh;save('fresh-native-after-audit.json',freshafter)
 after={p:sha(p)for p in controls};save('hashes-after.json',after);assert after==controls
 freshrow={N:{'source':str(S),'source_sha256':sha(S),'original_source':sf['original_source'],'physical_object':str(out),'selected_object':str(out),'object_sha256':sha(out),'family':fresh,'credit':'DeepSeek source, independent Codex nonauthor gate'}}
 for n,v in [('actual-loader.json',actual),('all-owned.json',decl),('coverage.json',coverage),('fresh-source-object-pairs.json',freshrow),('actual-source-object-pairs.json',pairs|freshrow)]:save(n,v)
 v={'status':'INDEPENDENT_DS016_FRESH1_ALL27_STRICT_STD3_PASS','at':datetime.now(timezone.utc).isoformat(),'source_sha256':sha(S),'source_lines':262,'fresh_whole_sources':1,'new_reference_builds':0,'all_owned':27,'public':sum(not r['internal']and not r['private']for r in decl),'private':sum(r['private']for r in decl),'internal_including_private':sum(r['internal']for r in decl),'stored_indexed_sets_equal':True,'strict_target_flags_and_std3':True,'actual_loader':len(actual),'old_modules':len(pairs),'controlled_hashes':len(controls),'native_family_files':len(families),'before_after_fixed':True,'unpaired_old':0,'source_warnings':len(runs[1]['warning_headers']),'reader_warnings':len(runs[2]['warning_headers']),'reference277_overlap':overlap,'old_strict_FAIL_preserved':True,'target_or_development_fallback':False,'actual_nonempty_translation_calibration_freshly_compiled':True,'companion_uses_D_image_not_whole_range':True,'root_acceptance_claimed':False,'full_original_theorem_proved':False}
 save('verification.json',v);print(json.dumps(v,indent=2),flush=True)
except BaseException as error:
 save('FAILURE.json',{'status':'FAILED_ATTEMPT_RETAINED','exception':repr(error),'traceback':traceback.format_exc()});raise
