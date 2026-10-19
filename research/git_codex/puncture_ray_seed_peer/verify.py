"""Independent fresh1/native-all-owned review of the frozen actual puncture seed.
Every old main/source/family is selected from the frozen author record and
independently checked against its declared prior receipt where available.
No author or development target object can be selected.
"""
from pathlib import Path
from datetime import datetime, timezone
import os, json, hashlib, subprocess, time, re
W=Path(__file__).resolve().parent;A=W.parent/'puncture_ray_seed';E=W/'evidence';O=E/'objects'
L=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
C=L/'research/terminal_codex_wave_20261018/proper_flow_review/resume-007'
N=W.parent/'newman_reference_build/build-01'
S=A/'PunctureRaySeed.lean';MOD='PunctureRaySeed'
read=lambda p:json.loads(Path(p).read_text())
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
controls={}
def pin(p,expected=None):
 p=Path(p).resolve(strict=True);h=sha(p)
 assert expected is None or h==expected,('Hash drift',str(p),h,expected)
 assert str(p) not in controls or controls[str(p)]==h
 controls[str(p)]=h
lock=read(W/'AUTHOR_LOCK.json')
pin(A/'FINAL_FREEZE.json',lock['author_final_sha256'])
fm=read(A/'FINAL_FREEZE.json');frozen=fm.get('files',fm.get('regular_artifacts'))
assert isinstance(frozen,dict) and frozen
for rel,row in frozen.items():
 assert not Path(rel).is_absolute() and '..' not in Path(rel).parts
 pin(A/rel,row['sha256'] if isinstance(row,dict) else row)
pin(A/'evidence/verification.json',lock['author_verification_sha256'])
av=read(A/'evidence/verification.json');assert av['pass'] and av['status']=='AUTHOR_FRESH_ACTUAL_PUNCTURE_RAY_SEED_PASS'
pin(S,lock['source_sha256']);assert len(S.read_text().splitlines())==190
ah=read(A/'evidence/hashes-before.json');assert ah==read(A/'evidence/hashes-after.json')
aold=read(A/'evidence/inherited-source-object-pairs.json');aloader=read(A/'evidence/actual-loader.json')
assert set(aloader)==set(aold)|{MOD} and MOD not in aold
# Exact old source/main receipt comparisons, without rebuilding that history.
canon=read(C/'canonical-unchanged-inputs.json');csrc=read(C/'root-completion/canonical-source-hashes.json')
nbank=read(N/'actual-source-object-pairs.json')
for p in [C/'root-acceptance.json',C/'canonical-verification.json',C/'canonical-unchanged-inputs.json',C/'root-completion/canonical-source-hashes.json',N/'verification.json',N.parent/'FINAL_FREEZE.json']:
 pin(p,ah[str(p.resolve(strict=True))])
nf=read(N.parent/'FINAL_FREEZE.json')
nr={r['path']:r['sha256'] for r in nf['artifacts']}
pin(N/'actual-source-object-pairs.json',nr['build-01/actual-source-object-pairs.json'])
assert not E.exists(),'Preserve earlier attempts rather than overwrite'
E.mkdir();O.mkdir();(E/'logs').mkdir()
save=lambda n,d:(E/n).write_text(json.dumps(d,indent=2)+'\n')
pairs={};aliases={};familybindings={};roles={}
for m,row in aold.items():
 assert re.fullmatch(r'[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*',m),m
 src=Path(row['source']).resolve(strict=True);obj=Path(row['physical_object']).resolve(strict=True)
 sh=row['source_sha256'];oh=row['object_sha256']
 pin(src,sh);pin(obj,oh);assert ah[str(src)]==sh and ah[str(obj)]==oh
 role=row['role']
 if role=='EXACT_ACCEPTED_CANONICAL860_SOURCE_AND_NATIVE_MAIN_REUSE':
  rel=str(src.relative_to(L));expected=csrc.get(rel,canon.get(str(src)))
  assert expected==sh and canon.get(str(obj))==oh,('Canonical pair not matched',m)
 elif role=='EXACT_NEW_REFERENCE_OR_INHERITED_SOURCE_MAIN_PAIR_REUSE':
  nr=nbank[m];assert nr['source_sha256']==sh and nr['object_sha256']==oh,('Newman bank mismatch',m)
  assert str(Path(nr['source']).resolve())==str(src) and str(Path(nr['physical_object']).resolve())==str(obj)
 else:
  assert role=='CURRENT_READONLY_NATIVE_SOURCE_MAIN_SNAPSHOT_NOT_RECOMPILED'
 roles[role]=roles.get(role,0)+1
 dest=O/Path(*m.split('.')).with_suffix('.olean');dest.parent.mkdir(parents=True,exist_ok=True)
 fam=[]
 for f in row['family']:
  p=Path(f['physical']).resolve(strict=True);h=f['sha256'];pin(p,h);assert ah[str(p)]==h
  assert p.parent==obj.parent and p.name.startswith(obj.stem+'.')
  q=dest.parent/p.name;assert not q.exists() and not q.is_symlink();q.symlink_to(p)
  aliases[str(q)]=str(p);familybindings[str(p)]=h
  fam.append({'selected':str(q),'physical':str(p),'sha256':h})
 assert dest.is_symlink() and dest.resolve()==obj
 # Do not silently drop a native companion present at the selected frozen main.
 expected_fam={str(obj.with_suffix(s).resolve()) for s in ['.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean'] if obj.with_suffix(s).is_file()}
 assert expected_fam=={f['physical'] for f in fam},('Incomplete native family',m)
 pairs[m]={**row,'selected_object':str(dest),'family':fam,'provenance':str(A/'evidence/inherited-source-object-pairs.json'),'old_not_rebuilt':True,'inherited_status_not_upgraded':True}
assert not (O/(MOD+'.olean')).exists()
acfg=read(A/'evidence/environment.json');T=Path(acfg['tool']).resolve(strict=True)
pin(T,'d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf')
base={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
env=dict(base,LEAN_PATH=str(O),PYTHONDONTWRITEBYTECODE='1')
version=subprocess.check_output([str(T),'--version'],env=env,text=True,timeout=30).strip()
assert 'version 4.35.0,' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
cfg={'tool':str(T),'tool_version':version,'LEAN_PATH':str(O),'target_source':str(S),'source_sha256':sha(S),'fresh_targets':[MOD],'fresh_target_slots_initially_absent':True,'author_development_DS_target_fallback':False,'old_source_main_pairs':len(pairs),'inherited_roles':roles,'scope':'Nonauthor actual original puncture initial seed fresh1; old source/native inputs reused frozen with inherited acceptance boundaries, not newly re-proved.'}
save('environment.json',cfg);save('inherited-source-object-pairs.json',pairs);save('namespace-aliases.json',aliases);save('native-family-bindings.json',familybindings)
reader=E/'AllOwned.input';reader.write_text('''import PunctureRaySeed
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if owner == `PunctureRaySeed then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#print Poincare4D.PunctureRaySeed.exists_puncture_seed
#print Poincare4D.PunctureRaySeed.exists_puncture_ray_seed
#print axioms Poincare4D.PunctureRaySeed.exists_puncture_ray_seed
''')
for p in [Path(__file__),W/'AUTHOR_LOCK.json',W/'TARGET.md',W/'SEMANTIC_REVIEW.md',reader,E/'environment.json']:
 pin(p)
save('hashes-before.json',controls);runs=[]
def run(label,p,out=None):
 cmd=[str(T),'-DautoImplicit=false','-DmaxHeartbeats=8000000']+(['--root='+str(A),str(p),'-o',str(out)] if out else ['--stdin'])
 st=time.monotonic();r=subprocess.run(cmd,cwd=W,env=env,input=None if out else p.read_text(),capture_output=True,text=True,timeout=300)
 txt=r.stdout+r.stderr;lp=E/'logs'/(label+'.log');lp.write_text(txt)
 runs.append({'label':label,'command':cmd,'exit_code':r.returncode,'seconds':time.monotonic()-st,'source_sha256':sha(p),'object_sha256':sha(out) if out and out.exists() else None,'log_sha256':sha(lp),'diagnostic_bytes':len(txt.encode())})
 save('runs.json',runs);print(label,r.returncode,len(txt.encode()),flush=True)
 assert r.returncode==0 and not re.search(r'warning:|error:|sorryAx|declaration uses .sorry.',txt),txt[-16000:]
 if out:assert not txt
 return txt
run('fresh-PunctureRaySeed',S,O/(MOD+'.olean'))
text=run('native-all-owned',reader);actual={};decl=[]
for ln in text.splitlines():
 if ln.startswith('LOAD\t'):
  _,m,p=ln.split('\t');assert m not in actual;actual[m]=p
 elif ln.startswith('DECL\t'):
  _,m,n,internal,private,axs=ln.split('\t');decl.append({'module':m,'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
assert set(actual)==set(aold)|{MOD}
for m,p in actual.items():assert p==str(O/Path(*m.split('.')).with_suffix('.olean'))
assert decl and len({d['name'] for d in decl})==len(decl)
for p,t in aliases.items():assert Path(p).is_symlink() and str(Path(p).resolve(strict=True))==t
after={p:sha(p) for p in controls};save('hashes-after.json',after);assert after==controls
save('actual-loader.json',actual);save('all-owned.json',decl)
save('fresh-source-object-pairs.json',{MOD:{'source':str(S),'source_sha256':sha(S),'selected_object':actual[MOD],'physical_object':str(Path(actual[MOD]).resolve()),'object_sha256':sha(actual[MOD]),'fresh':True}})
v={'status':'INDEPENDENT_NONAUTHOR_ACTUAL_PUNCTURE_SEED_FRESH1_ALL_OWNED_PASS','reviewer_author_of_source':False,'source':str(S),'source_sha256':sha(S),'source_lines':190,'author_final_sha256':sha(A/'FINAL_FREEZE.json'),'author_frozen_regular_artifacts_checked':len(frozen),'fresh_sources':1,'zero_source_diagnostics':True,'all_owned':len(decl),'ordinary_public':sum(not x['internal'] and not x['private'] for x in decl),'internal':sum(x['internal'] for x in decl),'private':sum(x['private'] for x in decl),'all_private_generated_included':True,'strict_safety_std3_only':True,'actual_loader':len(actual),'old_source_main_pairs':len(pairs),'native_family_files':len(familybindings),'stable_hash_controls':len(controls),'namespace_aliases':len(aliases),'inherited_roles':roles,'all_input_hashes_fixed':True,'author_target_fallback':False,'old_libraries_rebuilt':False,'old_snapshot_acceptance_upgraded':False,'general_arbitrary_rays_tubes_claimed':False,'root_or_opposite_acceptance_claimed':False,'finished_utc':datetime.now(timezone.utc).isoformat(),'runs':runs}
save('verification.json',v);print(json.dumps(v,indent=2),flush=True)
