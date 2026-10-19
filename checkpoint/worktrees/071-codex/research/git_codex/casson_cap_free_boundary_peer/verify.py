"""Independent nonauthor emptyfresh14 and all-module-owner audit.
Adapted plumbing from frozen author runner, independently inspected.
Only outputs in this peer directory; old inputs read-only, no author targets.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,re,subprocess,time
W=Path(__file__).resolve().parent
AUTHOR=W.parent/'casson_cap_free_boundary'
L=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
DG=L/'stable435/differential-geometry'; CAN=L/'stable435/formal'
TOOL=L/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
C=L/'research/terminal_codex_wave_20261018/proper_flow_review/resume-007'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
OWN=['CapFreeBoundary','ConeProductCoordinates','BidiskDifference','ProductBoundaryDegree','BidiskMeridianFilling','ActualCapMeridianFilling']
REF=['DifferentialGeometry.Topology.LocalDegree.SphereSuspension.Geometry','DifferentialGeometry.Topology.LocalDegree.Product.Geometry','DifferentialGeometry.Topology.LocalDegree.SphereSuspension','DifferentialGeometry.Topology.LocalDegree.SphereMapParameter','DifferentialGeometry.Topology.LocalDegree.AffineCoordinate','DifferentialGeometry.Topology.LocalDegree.Product','DifferentialGeometry.Topology.Sphere.SphereHigherConnectivity','DifferentialGeometry.Topology.ClosedBall.NullhomotopyExtension']
MODS=REF+OWN
SOURCES={m:DG/(m.replace('.','/')+'.lean') for m in REF}
SOURCES.update({m:AUTHOR/(m+'.lean') for m in OWN})
controls={}
def pin(p,h=None):
 p=Path(p).resolve(strict=True);v=sha(p)
 assert h is None or v==h,('Drift',str(p),v,h)
 assert str(p) not in controls or controls[str(p)]==v
 controls[str(p)]=v
freeze=read(AUTHOR/'SOURCE_FREEZE.json');assert freeze['sources']=={str(p):sha(p) for p in SOURCES.values()}
for p in SOURCES.values():pin(p)
for m in OWN:assert not re.search(r'\b(sorry|admit|axiom)\b',SOURCES[m].read_text()),m
authorlock=read(W/'AUTHOR_LOCK.json')
pin(AUTHOR/'FINAL_FREEZE.json',authorlock['final_sha256'])
for rel,h in authorlock['files'].items():pin(AUTHOR/rel,h)
pin(W/'AUTHOR_LOCK.json')
# Independently revalidate inherited physical bytes against the frozen author's
# controls, not merely their receipt label. Fresh outputs below are our own.
for p,h in read(AUTHOR/'evidence/hashes-before.json').items():pin(p,h)
EV=W/'evidence';OBJ=EV/'objects';OVER=EV/'loader-overlay'
EV.mkdir(exist_ok=False);OBJ.mkdir();OVER.mkdir()
save=lambda n,d:(EV/n).write_text(json.dumps(d,indent=2)+'\n')
links={}
oldDG=DG/'.lake/build/lib/lean'
for src in sorted((oldDG/'DifferentialGeometry').rglob('*')):
 if not src.is_file():continue
 module=str(src.relative_to(oldDG)).split('.olean')[0].replace('/','.')
 if module in REF:continue
 dst=OVER/src.relative_to(oldDG);dst.parent.mkdir(parents=True,exist_ok=True);dst.symlink_to(src)
 links[str(dst)]={'target':str(src.resolve()),'sha256':sha(src)}
# The new outputs stay in a genuinely empty objects prefix. The loader contains
# future links only, so it cannot select any development/author target object.
for m in MODS:
 rel=Path(m.replace('.','/'))
 for suffix in ['.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean']:
  dst=(OVER/rel).with_suffix(suffix);dst.parent.mkdir(parents=True,exist_ok=True)
  assert not dst.exists() and not dst.is_symlink()
  dst.symlink_to((OBJ/rel).with_suffix(suffix))
paths=[OVER,CAN/'.lake/build/lib/lean',oldDG]
paths+=sorted((CAN/'.lake/packages').glob('*/.lake/build/lib/lean'))
for m in MODS:
 for p in paths[1:]:assert not (p/(m.replace('.','/')+'.olean')).exists(),('Target fallback',m,p)
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
env['LEAN_PATH']=':'.join(map(str,paths));env['PYTHONDONTWRITEBYTECODE']='1'
cfg={'tool':str(TOOL),'LEAN_PATH':env['LEAN_PATH'],'cwd':str(W),'fresh_object_prefix':str(OBJ),'scope':'INDEPENDENT NONAUTHOR fresh6 target + fresh8 verbatim reference; exact old accepted source/main reuse, inspection-only official extras snapshots; not design or standardness','target_fallback':False,'objects_initially_empty':not list(OBJ.iterdir())}
save('environment.json',cfg);save('readonly-loader-overlay.json',links)
version=subprocess.check_output([str(TOOL),'--version'],text=True,env=env).strip()
assert 'version 4.35.0,' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
runs=[]
def run(label,p,out=None):
 argv=[str(TOOL),'-DmaxHeartbeats=8000000','-DautoImplicit=false']
 if out:
  out.parent.mkdir(parents=True,exist_ok=True)
  root=DG if label in REF else AUTHOR
  argv+=['--root='+str(root),str(p),'-o',str(out)]
 else:argv+=['--stdin']
 log=EV/(label+'.log');start=time.monotonic()
 with log.open('w') as f:r=subprocess.run(argv,cwd=W,env=env,input=None if out else p.read_text(),text=True,stdout=f,stderr=subprocess.STDOUT,timeout=300)
 s=log.read_text();runs.append({'label':label,'command':argv,'exit_code':r.returncode,'seconds':time.monotonic()-start,'input_sha256':sha(p),'log_sha256':sha(log),'object_sha256':sha(out) if out and out.is_file() else None})
 save('runs.json',runs);print(label,r.returncode,len(s.encode()),flush=True)
 assert r.returncode==0 and not re.search(r'warning:|error:|sorryAx',s),s[-12000:]
 if out:assert s==''
 return s
roots=set()
for p in SOURCES.values():
 for m in re.findall(r'^\s*(?:public |private )?import\s+([A-Za-z0-9_.]+)',p.read_text(),re.M):
  if m not in MODS:roots.add(m)
roots.add('Lean')
prior=EV/'prior-reader.txt'
prior.write_text(''.join('import '+m+'\n' for m in sorted(roots))+'''open Lean Elab Command in
run_cmd do
 for m in (← getEnv).header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
''')
plog=run('prior-loader',prior)
old=dict(l.split('\t')[1:] for l in plog.splitlines() if l.startswith('LOAD\t'))
assert not set(old).intersection(MODS)
bank=read(C/'canonical-actual-loader.json');frozen=read(C/'canonical-unchanged-inputs.json')
receipt=read(C/'root-acceptance.json');assert receipt['status']=='ROOT_ACCEPTED'
for p in [C/'canonical-actual-loader.json',C/'canonical-unchanged-inputs.json',C/'root-acceptance.json']:pin(p)
def source_for(m,obj):
 rel=m.replace('.','/')+'.lean'
 marker='/.lake/build/lib/lean/'
 if marker in str(obj):src=Path(str(obj).split(marker)[0])/rel
 else:
  choices=[TOOL.parents[1]/'src/lean'/rel,TOOL.parents[1]/'src/lean/lake'/rel]
  src=next((p for p in choices if p.is_file()),choices[0])
 if not src.is_file():raise RuntimeError(('No actual source',m,str(src),str(obj)))
 return src
pairs={};unreconfirmed=[]
for m,sel in old.items():
 obj=Path(sel).resolve(strict=True);src=source_for(m,obj)
 row={'selected_object':sel,'physical_object':str(obj),'object_sha256':sha(obj),'source':str(src),'source_sha256':sha(src)}
 if m in bank:
  assert str(obj)==bank[m]['physical_object'] and sha(obj)==bank[m]['sha256'],('Old object drift',m)
  expected=frozen.get(str(src),frozen.get(str(src.resolve())))
  assert expected is not None and sha(src)==expected,('Old source drift',m,str(src))
  row['provenance']='EXACT_ACCEPTED860_SOURCE_MAIN_REUSE_NOT_REBUILT'
 else:
  row['provenance']='CURRENT_NATIVE_SOURCE_MAIN_SNAPSHOT_NOT_PREVIOUSLY_RECONFIRMED'
  unreconfirmed.append(m)
 pin(obj);pin(src)
 # Capture every physically present loader/compiler companion of actual main.
 for suffix in ['.olean.private','.olean.server','.ir','.ir.sig','.ilean']:
  q=obj.with_suffix(suffix)
  if q.is_file():pin(q)
 pairs[m]=row
save('inherited-source-object-pairs.json',pairs);save('native-current-only-provenance.json',{m:pairs[m] for m in unreconfirmed})
reader=EV/'audit-reader.txt'
reader.write_text(''.join('import '+m+'\n' for m in MODS)+'''import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #['''+','.join('`'+m for m in MODS)+''']
 let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if targets.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Unsafe or axiom {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axiom {n}: {axs}"
    liftIO <| IO.println s!"DECL\t{owner}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
#print Poincare4D.CassonCapFreeBoundary.exists_actual_cap_meridian_filling
#print Poincare4D.CassonCapFreeBoundary.cap_free_boundary_iff
#print axioms Poincare4D.CassonCapFreeBoundary.exists_single_kink_meridian_filling
''')
for p in [Path(__file__),AUTHOR/'SOURCE_FREEZE.json',AUTHOR/'TARGET.md',AUTHOR/'DEGREE_BRIDGE_NOTES.md',TOOL,prior,reader,EV/'environment.json',EV/'readonly-loader-overlay.json']:pin(p)
# Monitor each selected old DG companion link too; no mutation of old prefix.
for r in links.values():pin(r['target'],r['sha256'])
save('hashes-before.json',controls)
for m,p in SOURCES.items():run(m,p,OBJ/(m.replace('.','/')+'.olean'))
audit=run('native-all-owned',reader);actual={};decls=[]
for l in audit.splitlines():
 if l.startswith('LOAD\t'):
  _,m,p=l.split('\t');assert m not in actual;actual[m]=p
 elif l.startswith('DECL\t'):
  _,m,n,internal,private,axs=l.split('\t');decls.append({'module':m,'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
assert set(actual)==set(old)|set(MODS)
for m in MODS:assert Path(actual[m]).resolve()==OBJ/(m.replace('.','/')+'.olean'),m
for m,p in old.items():assert actual[m]==p,m
counts={m:sum(d['module']==m for d in decls) for m in MODS};assert all(counts.values())
assert len({d['name'] for d in decls})==len(decls)
after={p:sha(p) for p in controls};save('hashes-after.json',after);assert after==controls
for p,r in links.items():assert Path(p).is_symlink() and str(Path(p).resolve())==r['target'] and sha(p)==r['sha256']
save('actual-loader.json',actual);save('all-owned.json',decls)
objects={m:{'source':str(SOURCES[m]),'source_sha256':sha(SOURCES[m]),'path':str(OBJ/(m.replace('.','/')+'.olean')),'sha256':sha(OBJ/(m.replace('.','/')+'.olean'))} for m in MODS}
v={'status':'INDEPENDENT_FRESH14_ALL_OWNED_PRIMARY_PASS','finished_utc':datetime.now(timezone.utc).isoformat(),'tool_version':version,'source_order':MODS,'sources':freeze['sources'],'objects':objects,'fresh_whole_sources':14,'fresh_own_mathematical_sources':6,'fresh_verbatim_reference_sources':8,'external_reference_proofs_not_new_original_results':True,'whole_source_zero_diagnostics':True,'all_owned_count':len(decls),'own_count':sum(d['module'] in OWN for d in decls),'reference_count':sum(d['module'] in REF for d in decls),'per_module':counts,'ordinary_public':sum(not d['internal'] and not d['private'] for d in decls),'private':sum(d['private'] for d in decls),'internal_including_private':sum(d['internal'] for d in decls),'standard_three_axioms_only':True,'strict_safety':True,'all_private_generated_included':True,'actual_loader_count':len(actual),'old_source_main_pairs':len(old),'accepted860_old_pairs':len(old)-len(unreconfirmed),'current_native_not_reconfirmed':unreconfirmed,'all_hashes_fixed':True,'hash_controls':len(controls),'target_prefix_initially_empty':True,'target_fallback':False,'old_closure_rebuilt':False,'old_all_owned_reaudited':False,'actual_same_cap_filling':True,'Whitehead_design_Thm5_1_Casson_standardness_claimed':False,'runs':runs}
save('verification.json',v)
print(json.dumps({k:v[k] for k in ['status','all_owned_count','own_count','per_module','actual_loader_count','hash_controls','current_native_not_reconfirmed']},indent=2),flush=True)

# A second same-object reader excludes import Lean, distinguishing the actual
# mathematical closure from inspection-only official Lean/Std helpers.
minimal=EV/'math-only-audit-reader.txt'
minimal.write_text(reader.read_text().replace('import Lean\n',''))
mlog=run('math-only-native-all-owned',minimal)
ma={};md=[]
for line in mlog.splitlines():
 if line.startswith('LOAD\t'):
  _,m,p=line.split('\t');assert m not in ma;ma[m]=p
 elif line.startswith('DECL\t'):
  _,m,n,internal,private,axs=line.split('\t')
  md.append({'module':m,'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
assert sorted(md,key=lambda x:x['name'])==sorted(decls,key=lambda x:x['name'])
assert set(ma)<=set(actual)
for m,p in ma.items():assert p==actual[m]
mathold=set(ma)-set(MODS)
assert len(mathold)==6879
assert all(pairs[m]['provenance']=='EXACT_ACCEPTED860_SOURCE_MAIN_REUSE_NOT_REBUILT' for m in mathold)
extras=set(actual)-set(ma)
assert len(extras)==721 and all(m.startswith(('Lean.','Std.')) or m in ['Lean','Std'] for m in extras)
assert len(decls)==321 and v['own_count']==142 and v['reference_count']==179
assert counts==read(AUTHOR/'evidence/verification.json')['per_module']
for rel,h in authorlock['files'].items():assert sha(AUTHOR/rel)==h,('Author final drift',rel)
finalcontrols={p:sha(p) for p in controls};assert finalcontrols==controls
save('hashes-after.json',finalcontrols)
save('math-only-actual-loader.json',ma)
save('math-only-audit-verification.json',{'status':'INDEPENDENT_MINIMAL_MATHEMATICAL_CLOSURE_PASS','same_fresh14_objects':True,'all321_identical':True,'actual_loader':len(ma),'fresh_modules':14,'old_accepted860_source_main_pairs':len(mathold),'inspection_only_extras':len(extras),'no_unreconfirmed_mathematical_dependencies':True,'all_controls_fixed':True,'reader_sha256':sha(minimal),'log_sha256':sha(EV/'math-only-native-all-owned.log')})
v.update(status='INDEPENDENT_NONAUTHOR_FRESH14_ALL321_PASS',actual_math_loader_count=len(ma),math_old_accepted860_source_main_pairs=len(mathold),inspection_only_extra_count=len(extras),math_declarations_identical=True,author65_unchanged=True,author_final_sha256=sha(AUTHOR/'FINAL_FREEZE.json'),hash_controls=len(controls),finished_utc=datetime.now(timezone.utc).isoformat())
save('verification.json',v)
print('FINAL INDEPENDENT PASS',len(decls),len(ma),len(controls),flush=True)
