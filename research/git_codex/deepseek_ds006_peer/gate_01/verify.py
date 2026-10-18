"""Fresh whole-source DS006 gate, including all unbound DS001 imports."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,os,re,subprocess,time
W=Path(__file__).resolve().parent
OLD=W.parents[1]/'deepseek_ds005_peer/public_gate_01'
I=W.parent/'intake_01'
BASE=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
TOOL=BASE/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
read=lambda p:json.loads(Path(p).read_text())
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
controls={}
def pin(p,h=None):
 p=Path(p).resolve(strict=True)
 if str(p) in controls:
  assert h is None or controls[str(p)]==h
  return
 got=sha(p);assert h is None or got==h,('hash mismatch',str(p),h,got)
 controls[str(p)]=got
pin(OLD/'FINAL_REVIEW_FREEZE.json','bedeecf16472508034e07610a67b4269a2a2bca512e44c23978bea5ad393b537')
of=read(OLD/'FINAL_REVIEW_FREEZE.json')
known={}
for n,r in of['files'].items():
 pin(OLD/n,r['sha256']);known[str((OLD/n).resolve())]=r['sha256']
before=read(OLD/'evidence02/hashes-before.json')
assert before==read(OLD/'evidence02/hashes-after.json')
known.update(before)
pin(I/'INTAKE_FREEZE.json','ff1f6ce2e00f773db2863a7b696ff2965891c24a0343e7c4c877063a3fb96914')
for n,r in read(I/'INTAKE_FREEZE.json')['files'].items():pin(I/n,r['sha256'])
for p in [TOOL,Path(__file__),W/'SOURCE_CAPTURE.json',W/'DS003_PROVENANCE.json']:pin(p)
ds003=read(W/'DS003_PROVENANCE.json')
pin(ds003['peer_freeze'],ds003['peer_freeze_sha256'])
bank=read(OLD/'evidence02/actual-source-object-pairs.json')
capture=read(W/'SOURCE_CAPTURE.json');order=list(capture)
assert order==['TubeAssembly','DS003CorridorsReview','DifferentialGeometry.Topology.ClosedCover','AnchoredTubeGeometry','Growth','Nonvac']
assert all(m not in bank for m in order)
E=W/'evidence';E.mkdir(exist_ok=False);O=E/'objects';O.mkdir()
save=lambda n,x:(E/n).write_text(json.dumps(x,indent=2)+'\n')
pairs,aliases,companions={},{},{}
for m,r in bank.items():
 rel=Path(*m.split('.'));source=Path(r['source']);main=Path(r['physical_object'])
 pin(source,r['source_sha256']);pin(main,r['object_sha256'])
 assert '/deepseek/' not in str(main) and '/development/' not in str(main)
 a=O/rel.with_suffix('.olean');a.parent.mkdir(parents=True,exist_ok=True);a.symlink_to(main)
 aliases[str(a)]=str(main.resolve(strict=True))
 pairs[m]=dict(r,selected_object=str(a),physical_object=str(main.resolve(strict=True)),provenance='Frozen DS005 independent peer actual source/main bank; inherited unchanged, not newly reviewed here')
 for suffix in ['.olean.private','.olean.server','.ir','.ir.sig','.ilean']:
  cp=main.with_suffix(suffix)
  if cp.is_file():
   h=known.get(str(cp.resolve(strict=True)));assert h is not None,('unbound companion',cp)
   pin(cp,h);companions[str(cp.resolve(strict=True))]=h
   a=O/rel.with_suffix(suffix);a.symlink_to(cp);aliases[str(a)]=str(cp.resolve(strict=True))
for m,r in capture.items():
 pin(r['source'],r['sha256']);pin(r['original_source'],r['sha256'])
 assert not (O/Path(*m.split('.')).with_suffix('.olean')).exists()
save('source-order.json',order);save('inherited-source-object-pairs.json',pairs)
save('native-companion-bindings.json',companions);save('namespace-aliases.json',aliases)
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
env.update(LEAN_PATH=str(O),PYTHONDONTWRITEBYTECODE='1')
version=subprocess.check_output([str(TOOL),'--version'],env=env,text=True).strip()
assert 'version 4.35.0,' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
save('environment.json',{'tool':str(TOOL),'tool_version':version,'cwd':str(W/'sources'),'LEAN_PATH':str(O),'fresh_whole_sources':order,'fresh_targets':['Growth','Nonvac'],'fresh_dependency_sources':order[:4],'whole_DS001_sources_not_narrowed':True,'old_source_main_bank':str(OLD),'old_pairs':len(pairs),'mains_initially_absent':True,'DS_live_mixed_cache_or_author_target_fallback':False,'reviewer_authored_core_dependency':True,'own_core_has_separate_nonauthor_peer':True})
reader=E/'all-owned-reader.txt'
reader.write_text('import Nonvac\nimport Lean\nopen Lean Elab Command in\nrun_cmd do\n let env := (← getEnv).setExporting false\n let targets : Array Name := #['+', '.join('`'+m for m in order)+''']
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if targets.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#check DSInteriorGrowth.exists_interior_tube_growth
#check DSInteriorGrowth.growth_nonidentity
#print axioms DSInteriorGrowth.exists_interior_tube_growth
#print axioms DSInteriorGrowth.growth_nonidentity
''')
pin(reader);pin(E/'environment.json');save('hashes-before.json',controls)
runs=[]
def run(label,p,out=None):
 argv=[str(TOOL),'-DautoImplicit=false','-DmaxHeartbeats=8000000']+(['--root='+str(W/'sources'),str(p),'-o',str(out)] if out else ['--stdin'])
 t=time.monotonic();r=subprocess.run(argv,cwd=W/'sources',env=env,input=None if out else p.read_text(),capture_output=True,text=True,timeout=300)
 output=r.stdout+r.stderr;log=E/(label+'.log');log.write_text(output)
 runs.append({'label':label,'argv':argv,'exit_code':r.returncode,'seconds':time.monotonic()-t,'source_sha256':sha(p),'object_sha256':sha(out) if out and out.exists() else None,'log_sha256':sha(log),'diagnostic_bytes':len(output.encode()),'warning_headers':len(re.findall(r'\bwarning:',output))})
 save('runs.json',runs);print(label,r.returncode,len(output.encode()),round(time.monotonic()-t,2),flush=True)
 assert r.returncode==0 and not re.search(r'error:|sorryAx|declaration uses .sorry.',output),output[-18000:]
 return output
for m,r in capture.items():
 out=O/Path(*m.split('.')).with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True)
 run('fresh-'+m,Path(r['source']),out)
audit=run('native-all-owned',reader)
actual,decls={},[]
for line in audit.splitlines():
 if line.startswith('LOAD\t'):
  _,m,p=line.split('\t');assert m not in actual;actual[m]=p
 elif line.startswith('DECL\t'):
  _,m,n,internal,private,axs=line.split('\t');decls.append({'module':m,'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
assert set(actual).issubset(set(bank)|set(order)) and set(order).issubset(actual)
for m,p in actual.items():
 assert p==str(O/Path(*m.split('.')).with_suffix('.olean'))
 if m in bank:assert Path(p).is_symlink() and str(Path(p).resolve(strict=True))==pairs[m]['physical_object']
 else:assert not Path(p).is_symlink()
assert len(set(d['name'] for d in decls))==len(decls)
counts={m:sum(d['module']==m for d in decls) for m in order}
assert counts['Growth']==7 and counts['Nonvac']==16 and all(counts.values()),counts
for a,p in aliases.items():assert Path(a).is_symlink() and str(Path(a).resolve(strict=True))==p
after={p:sha(p) for p in controls};save('hashes-after.json',after);assert after==controls
save('actual-loader.json',actual);save('all-owned.json',decls)
fresh={m:{'source':r['source'],'original_source':r['original_source'],'source_sha256':r['sha256'],'selected_object':actual[m],'physical_object':actual[m],'object_sha256':sha(actual[m]),'source_commit':r['commit'],'role':r['role']} for m,r in capture.items()}
save('fresh-source-object-pairs.json',fresh)
save('actual-source-object-pairs.json',{m:(fresh[m] if m in fresh else pairs[m]) for m in actual})
v={'status':'INDEPENDENT_DS006_FRESH6_ALL_OWNED_STRICT_PASS','finished_utc':datetime.now(timezone.utc).isoformat(),'fresh_modules':6,'fresh_targets':2,'target_owned':23,'dependency_owned':len(decls)-23,'all_owned':len(decls),'counts':counts,'ordinary_public':sum(not d['internal'] and not d['private'] for d in decls),'internal_including_private':sum(d['internal'] for d in decls),'private':sum(d['private'] for d in decls),'all_private_generated_included':True,'strict_safety':True,'standard_three_transitive_axioms_only':True,'actual_loader_count':len(actual),'actual_inherited_imports':len(actual)-6,'available_inherited_pairs':len(bank),'native_companion_bindings':len(companions),'alias_count':len(aliases),'hash_controls':len(controls),'hashes_fixed':True,'fresh_mains_initially_absent':True,'no_DS_live_mixed_cache_or_author_target_fallback':True,'reviewer_authored_core_and_uses_distinct_core_peer':True,'whole_library_rebuild':False,'source_warning_headers':{r['label']:r['warning_headers'] for r in runs[:6]},'source_runs_with_diagnostics':[r['label'] for r in runs[:6] if r['diagnostic_bytes']],'concrete_second_vertex_specialization_pending':True,'global_tube_producer_semantically_accepted':False,'runs':runs}
save('verification.json',v)
print(json.dumps({k:v[k] for k in ['status','counts','actual_loader_count','hash_controls','source_warning_headers']},indent=2),flush=True)
