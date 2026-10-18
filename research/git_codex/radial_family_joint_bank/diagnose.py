"""Read-only exhaustive native diagnosis after strict rejection. Does not change the gate."""
from pathlib import Path
from datetime import datetime,timezone
from collections import Counter
import hashlib,json,os,re,subprocess,time
W=Path(__file__).resolve().parent;E=W/'fresh_gate_02';D=W/'diagnostic_01';D.mkdir()
read=lambda p:json.loads(Path(p).read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
save=lambda n,x:(D/n).write_text(json.dumps(x,indent=2)+'\n')
environment=read(E/'environment.json');T=Path(environment['tool']);order=environment['fresh_sources']
base={k:v for k,v in os.environ.items()if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}};base['LEAN_PATH']=environment['LEAN_PATH']
controls=read(E/'hashes-before.json');fresh=read(E/'fresh-source-object-pairs-before-audit.json');old=read(E/'inherited-source-object-pairs.json')
for row in fresh.values():controls.update(row['family'])
for p,h in controls.items():assert sha(p)==h,('pre-diagnostic drift',p)
reader=(E/'AllOwned.input').read_text();reader=reader.replace('''    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Strict fresh target safety rejected {owner}: {n}"
''','''    liftIO <| IO.println s!"FLAGS\\t{owner}\\t{n}\\t{ci.isAxiom}\\t{ci.isUnsafe}\\t{ci.isPartial}\\t{(Lean.Compiler.getImplementedBy? env n).isSome}"
''')
reader=reader.replace('    unless axs.all allowed.contains do throwError "Forbidden target axioms {owner}: {n}: {axs}"','''    unless axs.all allowed.contains do
     liftIO <| IO.println s!"AXIOM_VIOLATION\\t{owner}\\t{n}\\t{axs.toList}"''')
point=reader.index('#check @DSTubeModel')
reader=reader[:point]+''' for root in #[`DSTubeModel.exists_ambient_radialization_gen, `GenericPuncturedRayFamily.exists_regular_ray_family, `PunctureClosedMargin.transportRegularRayChart] do
  let mut todo : Array Name := #[root]
  let mut visited : Std.HashSet Name := {}
  while !todo.isEmpty do
   let n := todo.back!
   todo := todo.pop
   if !visited.contains n then
    visited := visited.insert n
    if visited.size > 200000 then throwError "Dependency search bound exceeded"
    if let some ci := env.checked.get.find? n then
     if ci.isPartial || ci.isUnsafe || (Lean.Compiler.getImplementedBy? env n).isSome then
      liftIO <| IO.println s!"ROOTFLAG\\t{root}\\t{n}\\t{ci.isPartial}\\t{ci.isUnsafe}\\t{(Lean.Compiler.getImplementedBy? env n).isSome}"
     todo := todo ++ ci.type.getUsedConstants
     if let some value := ci.value? true then todo := todo ++ value.getUsedConstants
     if let .inductInfo v := ci then todo := todo ++ v.ctors
  liftIO <| IO.println s!"ROOTCOUNT\\t{root}\\t{visited.size}"
'''+reader[point:]
assert 'Strict fresh target safety rejected' not in reader
(D/'AllOwnedDiagnostic.input').write_text(reader)
controls[str(D/'AllOwnedDiagnostic.input')]=sha(D/'AllOwnedDiagnostic.input');controls[str(Path(__file__))]=sha(__file__)
save('hashes-before.json',controls)
def run(label,argv,input=None):
 p=D/(label+'.log');start=time.monotonic()
 with p.open('wb')as f:r=subprocess.run(argv,cwd=W,env=base,input=input,stdout=f,stderr=subprocess.STDOUT,timeout=600)
 save(label+'-run.json',{'argv':argv,'exit_code':r.returncode,'seconds':time.monotonic()-start,'log_sha256':sha(p)})
 assert r.returncode==0,p.read_text()[-6000:]
 return p.read_text()
text=run('native-all-owned-diagnostic',[str(T),'-DautoImplicit=false','-DmaxHeartbeats=20000000','--stdin'],reader.encode())
flags=[];decl=[];actual={};dups=[];axiombad=[];rootflags=[];rootcounts={};counts={}
for line in text.splitlines():
 s=line.split('\t')
 if s[0]=='FLAGS':flags.append({'module':s[1],'name':s[2],'isAxiom':s[3]=='true','isUnsafe':s[4]=='true','isPartial':s[5]=='true','implemented_by':s[6]=='true'})
 elif s[0]=='DECL':decl.append({'module':s[1],'name':s[2],'internal':s[3]=='true','private':s[4]=='true','axioms':s[5]})
 elif s[0]=='LOAD':assert s[1]not in actual;actual[s[1]]=s[2]
 elif s[0]=='DUPLICATE':dups.append(line)
 elif s[0]=='AXIOM_VIOLATION':axiombad.append(line)
 elif s[0]=='ROOTFLAG':rootflags.append(line)
 elif s[0]=='ROOTCOUNT':rootcounts[s[1]]=int(s[2])
 elif s[0]=='MODULECOUNT':counts[s[1]]=int(s[2])
assert len(flags)==len(decl)==sum(counts.values())and set(counts)==set(order)
assert set(actual)==set(old)|set(fresh)
for m,row in old.items():assert actual[m]==row['selected_object']and sha(actual[m])==row['object_sha256']
for m,row in fresh.items():assert actual[m]==row['physical_object']and sha(actual[m])==row['object_sha256']
rejects=[r for r in flags if any(r[k]for k in ['isAxiom','isUnsafe','isPartial','implemented_by'])]
byname={r['name']:r for r in decl}
for r in rejects:r['axioms']=byname[r['name']]['axioms']
save('all-owned.json',decl);save('all-owned-flags.json',flags);save('strict-rejections.json',rejects);save('duplicate-native-instances.json',dups);save('actual-loader.json',actual);save('axiom-violations.json',axiombad);save('terminal-expression-closure-flags.json',{'roots':rootcounts,'flagged_logical_dependencies':rootflags,'method':'Exact checked kernel ConstantInfo type/value constants plus inductive constructors, matching collectAxioms logical traversal; runtime implementation fields are not followed.'})
# Verify fresh source imports and actual fresh native headers after the successful build.
path=D/'fresh-headers.tsv';path.write_text(''.join(m+'\t'+r['source']+'\t'+r['physical_object']+'\n'for m,r in fresh.items()))
headertext=run('fresh-source-native-headers',[str(T),'--run',str(W/'HeaderScan.lean'),str(path)])
src={};nat={}
for line in headertext.splitlines():
 s=line.split('\t')
 if s[0]in{'SOURCE','NATIVE'}:(src if s[0]=='SOURCE'else nat).setdefault(s[1],[]).append({'module':s[2],'isMeta':s[3]=='true','isExported':s[4]=='true','importAll':s[5]=='true'})
plan=read(W/'native-direct-imports.json');assert all(src.get(m,[])==nat.get(m,[])==plan[m]for m in order)
save('fresh-source-native-direct-imports.json',nat)
after={p:sha(p)for p in controls};save('hashes-after.json',after);assert after==controls
save('fresh-source-object-pairs.json',fresh);save('actual-source-object-pairs.json',old|fresh)
result={'status':'SOURCE_FRESH35_PASS_STRICT_NATIVE_FAIL_PRESERVED','at':datetime.now(timezone.utc).isoformat(),'fresh_sources':len(order),'all_owned_instances':len(decl),'unique_names':len({r['name']for r in decl}),'private_instances':sum(r['private']for r in decl),'internal_instances':sum(r['internal']for r in decl),'per_module':counts,'strict_safety_rejections':rejects,'all_owned_std3':not axiombad,'nonidentical_duplicates':False,'identical_duplicate_instances':len(dups),'terminal_logical_dependency_flags':rootflags,'terminal_logical_dependency_counts':rootcounts,'actual_loader':len(actual),'source_native_fresh_headers_equal_to_plan':True,'controlled_hashes':len(controls),'input_and_fresh_hashes_fixed':True,'no_reference_disposition_added':True,'new_target_strict_profile_unchanged':True,'no_joint_strict_PASS':True,'no_source_recompiled_in_diagnosis':True}
save('verification.json',result);print(json.dumps(result,indent=2),flush=True)
