"""Independent selected-DS source plus three tiny verbatim Mathlib references.
No DS/development/new author objects are loaded; all other slots alias frozen
corepeer source/main pairs. Only this new scope receives outputs.
"""
from pathlib import Path
import os,json,re,hashlib,subprocess,time
W=Path(__file__).resolve().parent;E=W/'evidence';C=W.parent/'contractible_enclosing_core_peer'
BASE=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
MR=BASE/'stable435/formal/.lake/packages/mathlib';TOOL=BASE/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
read=lambda p:json.loads(Path(p).read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
controls={}
def pin(p,expected=None):
 p=Path(p).resolve(strict=True);got=sha(p);assert expected is None or got==expected,(str(p),got,expected)
 assert str(p) not in controls or controls[str(p)]==got
 controls[str(p)]=got
pin(C/'FINAL_REVIEW_FREEZE.json','b9284ef55f966f7fe9107093bcf4a6cfa056f89dd250c82aa275e437ae3ebebd')
cf=read(C/'FINAL_REVIEW_FREEZE.json')
for n in ['evidence/verification.json','evidence/actual-loader.json','evidence/hashes-before.json','evidence/hashes-after.json','evidence/fresh-source-object-pairs.json','evidence/inherited-source-object-pairs.json']:
 pin(C/n,cf['files'][n]['sha256'])
assert read(C/'evidence/hashes-before.json')==read(C/'evidence/hashes-after.json')
ch=read(C/'evidence/hashes-before.json');new=read(C/'evidence/fresh-source-object-pairs.json');old=read(C/'evidence/inherited-source-object-pairs.json');header=read(C/'evidence/actual-loader.json')
I=W/'intake/coord/milestones/DS-005-CALIBRATION/20261018T135817Z';prior=dict(read(I/'actual-loader.json'))
fresh=['Mathlib.Combinatorics.SimpleGraph.Init','Mathlib.Combinatorics.SimpleGraph.Basic','Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion','Calibration']
assert set(prior)-set(header)==set(fresh)
SOURCES={m:W/'Calibration.lean' if m=='Calibration' else MR/Path(*m.split('.')).with_suffix('.lean') for m in fresh}
assert sha(SOURCES['Calibration'])=='0e8c7413c0368c616410acedc57c0269ac622473ba19ebac42c5113ba1b91a3d'
assert sha(SOURCES[fresh[2]])=='25cc6534f133ece2fc0c628bebc047b173e49324113a322280a5413b57fdaf6a'
E.mkdir(exist_ok=False);O=E/'objects';O.mkdir();save=lambda n,x:(E/n).write_text(json.dumps(x,indent=2)+'\n')
pairs={};aliases={};companions={}
for m in prior:
 if m in fresh:continue
 rel=Path(*m.split('.'))
 if m in new:
  row=new[m];source=Path(row['source']);sourceh=row['source_sha256'];main=Path(row['physical_object']);mainh=row['object_sha256'];bank=C/'evidence/fresh-source-object-pairs.json'
 else:
  row=old[m];source=Path(row['source']);sourceh=row['source_sha256'];main=Path(row['physical_object']);mainh=row['sha256_before'];bank=C/'evidence/inherited-source-object-pairs.json'
 pin(source,sourceh);pin(main,mainh)
 a=O/rel.with_suffix('.olean');a.parent.mkdir(parents=True,exist_ok=True);a.symlink_to(main);aliases[str(a)]=str(main)
 pairs[m]={'source':str(source),'source_sha256':sourceh,'physical_object':str(main),'sha256_before':mainh,'selected_object':str(a),'bank':str(bank),'old_not_rebuilt':True}
 for suffix in ['.olean.private','.olean.server','.ir','.ir.sig','.ilean']:
  cp=main.with_suffix(suffix)
  if cp.is_file():
   expected=ch.get(str(cp))
   if expected is None and cp.is_relative_to(C): expected=cf['files'][str(cp.relative_to(C))]['sha256']
   assert expected is not None,('unbound companion',str(cp))
   pin(cp,expected);companions[str(cp)]=expected
   a=O/rel.with_suffix(suffix);a.symlink_to(cp);aliases[str(a)]=str(cp)
for file in W.joinpath('intake').rglob('*'):
 if file.is_file():pin(file)
for p in [*SOURCES.values(),Path(__file__),W/'SOURCE_FREEZE.json',W/'ROLE_CHANGE.json',W/'TARGET.md']:pin(p)
pin(TOOL,'d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf')
assert all(not (O/Path(*m.split('.')).with_suffix('.olean')).exists() for m in fresh)
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}};env.update(LEAN_PATH=str(O),PYTHONDONTWRITEBYTECODE='1')
version=subprocess.check_output([str(TOOL),'--version'],env=env,text=True).strip();assert 'version 4.35.0,' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
save('environment.json',{'tool':str(TOOL),'tool_version':version,'LEAN_PATH':str(O),'fresh_sources':fresh,'initially_no_fresh_outputs':True,'old_source_main_pairs':len(pairs),'old_bank':str(C),'scope':'Fresh exact selected DS source plus3 unchanged Mathlib; other actual dependencies read-only exact frozen corepeer pairs; no DS mixed/development/new author object fallback.'})
save('source-order.json',fresh);save('sources-before.json',{m:{'source':str(p),'sha256':sha(p)} for m,p in SOURCES.items()});save('inherited-source-object-pairs.json',pairs);save('native-companion-bindings.json',companions);save('namespace-aliases.json',aliases)
reader=E/'audit-reader.txt';reader.write_text('import Calibration\nimport Lean\nopen Lean Elab Command in\nrun_cmd do\n let env := (← getEnv).setExporting false\n let targets : Array Name := #['+', '.join('`'+m for m in fresh)+''']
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
    unless axs.all allowed.contains do throwError "Bad axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#check DSCalibration.edgeComplex_faces_finite
#check DSCalibration.edgeComplex_card_le_two
#check DSCalibration.two_e0_mem_edgeComplex_space
#check DSCalibration.calibration_nonidentity
''')
for p in [reader,E/'environment.json']:pin(p)
save('hashes-before.json',controls);runs=[]
def run(label,p,out=None,root=None):
 argv=[str(TOOL),'-DautoImplicit=false','-DmaxHeartbeats=8000000']+(['--root='+str(root),str(p),'-o',str(out)] if out else ['--stdin'])
 t=time.monotonic();r=subprocess.run(argv,cwd=W,env=env,input=p.read_text() if out is None else None,capture_output=True,text=True,timeout=180);text=r.stdout+r.stderr;log=E/(label+'.txt');log.write_text(text)
 rows={'label':label,'argv':argv,'exit_code':r.returncode,'seconds':time.monotonic()-t,'source_sha256':sha(p),'object_sha256':sha(out) if out and out.exists() else None,'log_sha256':sha(log),'warning_count':len(re.findall(r'warning:',text)),'diagnostic_bytes':len(text.encode())};runs.append(rows);save('runs.json',runs)
 print(label,r.returncode,len(text.encode()),rows['warning_count'],flush=True)
 assert r.returncode==0 and not re.search(r'error:|sorryAx|declaration uses .sorry.',text),text[-12000:]
 return text
for m,p in SOURCES.items():
 out=O/Path(*m.split('.')).with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True);run('fresh-'+m,p,out,W if m=='Calibration' else MR)
audit=run('native-all-owned',reader);actual={};decls=[]
for line in audit.splitlines():
 if line.startswith('LOAD\t'):
  _,m,p=line.split('\t');assert m not in actual;actual[m]=p
 elif line.startswith('DECL\t'):
  _,m,n,internal,private,axs=line.split('\t');decls.append({'module':m,'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
assert set(actual)==set(prior),(set(actual)-set(prior),set(prior)-set(actual))
assert all(path==str(O/Path(*m.split('.')).with_suffix('.olean')) for m,path in actual.items())
assert len({x['name'] for x in decls})==len(decls)
counts={m:sum(x['module']==m for x in decls) for m in fresh};assert counts['Calibration']==36 and all(counts.values()),counts
assert all(Path(a).is_symlink() and str(Path(a).resolve(strict=True))==str(Path(t).resolve(strict=True)) for a,t in aliases.items())
after={p:sha(p) for p in controls};save('hashes-after.json',after);assert after==controls
save('actual-loader.json',actual);save('all-owned.json',decls);save('fresh-source-object-pairs.json',{m:{'source':str(p),'source_sha256':sha(p),'selected_object':actual[m],'physical_object':str(Path(actual[m]).resolve(strict=True)),'object_sha256':sha(actual[m]),'role':'SELECTED_DS_SOURCE' if m=='Calibration' else 'VERBATIM_MATHLIB_REFERENCE'} for m,p in SOURCES.items()})
v={'status':'INDEPENDENT_FRESH_SELECTED_DS1_MATHLIB3_ALL_OWNED_PASS','selected_proof_commit':'9e8bf6153fedf6a0033a1d589bafb7d92d1aeeb1','selected_source_sha256':sha(W/'Calibration.lean'),'source_author':'DeepSeek only','reviewer_author_of_selected_source':False,'prior_codex_draft_withdrawn_not_used':True,'tool_version':version,'fresh_modules':4,'selected_ds_owned':counts['Calibration'],'combined_owned':len(decls),'per_module_ownership':counts,'ordinary_public':sum(not x['internal'] and not x['private'] for x in decls),'internal':sum(x['internal'] for x in decls),'private':sum(x['private'] for x in decls),'strict_safety_std3_all_private_generated':True,'actual_loader':len(actual),'old_source_main_pairs':len(pairs),'native_companions':len(companions),'hash_controls':len(controls),'hashes_fixed':True,'namespace_aliases':len(aliases),'no_ds_mixed_development_author_object_fallback':True,'target_warnings':next(x['warning_count'] for x in runs if x['label']=='fresh-Calibration'),'reference_warnings':sum(x['warning_count'] for x in runs if x['label'].startswith('fresh-Mathlib')),'root_or_opposite_owner_acceptance_claimed':False,'actual_H_existence_claimed':False,'runs':runs};save('verification.json',v);print(json.dumps(v,indent=2),flush=True)
