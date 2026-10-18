"""Read-only import-only plan for two accepted generic handle consumers."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,importlib.util,json,re,sys
sys.dont_write_bytecode=True
ROOT=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
EV=Path(__file__).resolve().parent;FORMAL=ROOT/'stable435/formal';NATIVE=FORMAL/'.lake/build/lib/lean'
PREV=ROOT/'research/parallel_codex/edwards_kirby_index_three_four_integration'
PEER=ROOT/'research/terminal_codex_wave_20261018/parametric_compactification/resume-009'
NAMES=['HandleImageConstancy','HandleSourceReparametrization'];EXCLUDED=['IndexTwoSourceReparametrization','IndexTwoHandleAddition']
PREFIX='Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.'
MAP={n:PREFIX+n for n in NAMES+['CompactEmbeddingFamily']}
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def save(n,d):(EV/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
def family(p):return {p,*p.parent.glob(p.name+'.*'),*p.parent.glob(p.stem+'.ir*'),*p.parent.glob(p.stem+'.ilean')}
assert not (EV/'PREFLIGHT_FREEZE.json').exists()
a=load(PREV/'root-acceptance.json');v=load(PREV/'integration-verification.json')
assert a['status']=='ROOT_ACCEPTED_CANONICAL_INDEX_THREE_FOUR_IMPORT_ONLY_INTEGRATION'
assert a['accepted_canonical_sources']==777 and a['accepted_names_and_owners']==18857
assert a['integration_verification_sha256']==sha(PREV/'integration-verification.json') and v['pass'] and v['all_required_gates_pass']
assert a['final_promotion_freeze_sha256']==sha(PREV/'FINAL_PROMOTION_FREEZE.json')
assert all(sha(PREV/p)==h for p,h in load(PREV/'FINAL_PROMOTION_FREEZE.json')['files'].items())
old=load(PREV/'old768-canonical-source-hashes.json');old.update({r['destination']:r['rewritten_sha256'] for r in load(PREV/'promotion.json')['sources']})
actual={str(p.relative_to(ROOT)):sha(p) for p in sorted((FORMAL/'Poincare4D').rglob('*.lean'))}
assert len(old)==777 and actual==old
objects={str(p.resolve()):sha(p) for rel in old for p in family(NATIVE/Path(rel).relative_to('stable435/formal').with_suffix('.olean')) if p.is_file()}
expected=load(PREV/'old768-native-object-hashes.json');expected.update({p:h for p,h in load(PREV/'default-native-new-object-hashes.json').items() if Path(p).is_relative_to(NATIVE/'Poincare4D')})
assert len(objects)==2331 and objects==expected
owners=load(PREV/'default-native-census.json');assert len(owners)==18857
save('old777-canonical-source-hashes.json',old);save('old777-native-object-hashes.json',objects);save('old18857-name-owners.json',owners)
safety=load(PREV/'native-all-owned-metadata.json');assert set(safety)==set(owners)
save('baseline-native-metadata-provenance.json',dict(path=str((PREV/'native-all-owned-metadata.json').relative_to(ROOT)),sha256=sha(PREV/'native-all-owned-metadata.json'),all_owned_count=len(safety),old_generated_partial_helpers=[n for n,d in safety.items() if d['partial']],old_flags_to_preserve=True,not_claimed_all_old_implementations_nonpartial=True))
controls={str(FORMAL/'Poincare4D.lean'):sha(FORMAL/'Poincare4D.lean')}
for d in [FORMAL,ROOT/'stable435/differential-geometry',*sorted((FORMAL/'.lake/packages').iterdir())]:
 if d.is_dir():
  for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
   if (d/n).is_file():controls[str((d/n).resolve())]=sha(d/n)
save('baseline-config-and-umbrella-hashes.json',controls)
ra=load(PEER/'root-acceptance.json');pv=load(PEER/'verification.json');freeze=load(PEER/'SOURCE_FREEZE.json')
assert ra['status']=='ROOT_ACCEPTED_BOUNDED_FOUR_SOURCE_HANDLE_REPARAMETRIZATION'
assert ra['verification_sha256']==sha(PEER/'verification.json') and ra['final_freeze_sha256']==sha(PEER/'FINAL_FREEZE.json')
assert pv['pass'] and pv['independent_mathematical_review'] and not pv['reviewer_authored_targets']
assert pv['whole_sources_zero_diagnostics'] and pv['hashes_unchanged'] and not pv['target_fallbacks']
assert pv['fresh_modules']==NAMES+EXCLUDED and pv['all_compiled_declaration_count']==86
assert set(pv['observed_axioms'])<={'propext','Classical.choice','Quot.sound'}
assert pv['source_freeze_sha256']==sha(PEER/'SOURCE_FREEZE.json')
for p,h in load(PEER/'FINAL_FREEZE.json')['artifacts'].items():assert sha(PEER/p)==h['sha256']
decl=load(PEER/'evidence/all-compiled-declarations.json');rawloader=load(PEER/'evidence/actual-loader.json')
locks={str(PEER/p):sha(PEER/p) for p in ['root-acceptance.json','verification.json','SOURCE_FREEZE.json','FINAL_FREEZE.json','evidence/all-compiled-declarations.json','evidence/actual-loader.json']}
locks.update({str(PREV/'root-acceptance.json'):sha(PREV/'root-acceptance.json'),str(PREV/'FINAL_PROMOTION_FREEZE.json'):sha(PREV/'FINAL_PROMOTION_FREEZE.json'),str(PREV/'integration-verification.json'):sha(PREV/'integration-verification.json')})
pat=re.compile(r'^(\s*(?:(?:public|private|meta)\s+)*import\s+)([\w.]+)(\s*)$',re.M);rev={v:k for k,v in MAP.items()}
rows=[];records=[];anon=[]
for n in NAMES:
 d=freeze['sources'][n];source=Path(d['source']);assert sha(source)==d['sha256']==pv['source_sha256'][n]
 o=PEER/'objects'/(n+'.olean');assert rawloader[n]['physical_path']==str(o) and sha(o)==rawloader[n]['sha256']
 assert pv['fresh_source_objects'][n][str(o)]==sha(o)
 locks[str(source)]=d['sha256'];locks[str(o)]=sha(o)
 dest=FORMAL/Path(*MAP[n].split('.')).with_suffix('.lean');assert not dest.exists() and not list((FORMAL/'Poincare4D').rglob(n+'.lean'))
 raw=source.read_text();text=pat.sub(lambda m:m[1]+MAP.get(m[2],m[2])+m[3],raw)
 assert pat.sub(lambda m:m[1]+rev.get(m[2],m[2])+m[3],text)==raw
 assert len(raw.splitlines(keepends=True))==len(text.splitlines(keepends=True))
 changes=[]
 for i,(x,y) in enumerate(zip(raw.splitlines(keepends=True),text.splitlines(keepends=True)),1):
  if x!=y:
   m=pat.fullmatch(x);assert m and y==m[1]+MAP[m[2]]+m[3]
   changes.append(dict(line=i,before=x.rstrip('\n'),after=y.rstrip('\n')))
 p=EV/'preview-sources'/Path(*MAP[n].split('.')).with_suffix('.lean');p.parent.mkdir(parents=True,exist_ok=True);p.write_text(text)
 own=[x for x in decl if x['module']==n];assert len(own)==pv['compiled_counts'][n]
 records.extend({**x,'standalone_name':x['name'],'name':x['name'].replace('_private.'+n+'.','_private.'+MAP[n]+'.',1),'module':MAP[n]} for x in own)
 local=[dict(line=i,text=l) for i,l in enumerate(raw.splitlines(),1) if re.match(r'^(?:local\s+)?instance\s*:',l)]
 anon.append(dict(module=n,source_declarations=local,standalone_instance_names=[x['name'] for x in own if '.inst' in x['name'] and not(x['internal'] or x['private'])]))
 rows.append(dict(original_module=n,source=str(source.relative_to(ROOT)),source_sha256=d['sha256'],module=MAP[n],destination=str(dest.relative_to(ROOT)),preview=str(p.relative_to(EV)),rewritten_sha256=sha(p),import_changes=changes,proof_body_unchanged=True,source_lines=len(raw.splitlines()),compiled_standalone=len(own),public_standalone=sum(not(x['internal'] or x['private']) for x in own),peer=str((PEER/'verification.json').relative_to(ROOT)),peer_sha256=sha(PEER/'verification.json'),root_acceptance=str((PEER/'root-acceptance.json').relative_to(ROOT)),root_acceptance_sha256=sha(PEER/'root-acceptance.json'),accepted_object=str(o.relative_to(ROOT)),accepted_object_sha256=sha(o)))
assert len(records)==44 and len({x['name'] for x in records})==44
overlap=[{**x,'accepted_old_owner':owners[x['name']]} for x in records if x['name'] in owners]
save('ownership-precheck.json',dict(standalone_prediction_only=44,public_prediction_only=11,known_old_name_overlap=overlap,anonymous_instance_inventory=anon,actual_canonical_counts_must_be_measured=True,records=records))
assert not overlap,('Actual old ownership overlap requires full metadata comparison before authorization',[(x['name'],x['accepted_old_owner']) for x in overlap])
assert sum(len(r['import_changes']) for r in rows)==2 and [len(r['import_changes']) for r in rows]==[0,2]
save('mapping.json',MAP);save('accepted-input-locks.json',locks)
spec=importlib.util.spec_from_file_location('accepted_parser',ROOT/'research/build435stable/verify-current.py');parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
def imports(p):
 result=[];prelude=False
 for l in parser.without_comments(p.read_text()).splitlines():
  l=l.strip()
  if not l or l=='module':continue
  if l=='prelude':prelude=True;continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',l)
  if not m:break
  result.extend(m[1].split())
 if not prelude and 'Init' not in result:result.insert(0,'Init')
 return result
tool=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
search=[EV/'preview-sources',FORMAL,ROOT/'stable435/differential-geometry',*sorted(p for p in (FORMAL/'.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')),tool.parent.parent/'src/lean',tool.parent.parent/'src/lean/lake']
resolved={};edges={};order=[]
def resolve(m):
 if m in resolved:return
 rel=Path(*m.split('.')).with_suffix('.lean');p=next((r/rel for r in search if (r/rel).is_file()),None);assert p,('Missing source',m)
 resolved[m]=p.resolve();edges[m]=imports(p)
 for d in edges[m]:resolve(d)
 order.append(m)
root=MAP[NAMES[-1]];resolve(root);targetset=set(resolved);targetorder=list(order)
oldmods={str(Path(p).relative_to('stable435/formal').with_suffix('')).replace('/','.') for p in old}
for m in ['Poincare4D',*sorted(oldmods)]:resolve(m)
assert not set(MAP).intersection(resolved) and not set(EXCLUDED).intersection(resolved)
base=list(map(Path,load(PREV/'fresh-environment.json')['LEAN_PATH'].split(':')[1:]));assert all('/research/' not in str(p) for p in base)
cache={};sourcehash={}
for m,p in resolved.items():
 sourcehash[str(p)]=sha(p)
 if m in {MAP[n] for n in NAMES}:continue
 rel=Path(*m.split('.')).with_suffix('.olean');o=next((r/rel for r in base if (r/rel).is_file()),None);assert o and '/research/' not in str(o.resolve()),(m,o)
 cache[m]=dict(source=str(p),source_sha256=sha(p),object=str(o.resolve()),object_sha256=sha(o))
for n in NAMES:assert all(not(r/Path(*MAP[n].split('.')).with_suffix('.olean')).exists() and not(r/(n+'.olean')).exists() for r in base)
family_module=MAP['CompactEmbeddingFamily'];f=cache[family_module]
assert f['source']==str((FORMAL/Path(*family_module.split('.')).with_suffix('.lean')).resolve())
assert f['object']==str((NATIVE/Path(*family_module.split('.')).with_suffix('.olean')).resolve())
save('canonical-family-identity.json',dict(module=family_module,**f,already_accepted_in777_baseline=True,selected_by_actual_rewritten_import=True,no_raw_CompactEmbeddingFamily_module_in_proposed_closure=True,source_and_native_object_match_accepted_old_hashes=f['source_sha256']==old[str(Path(f['source']).relative_to(ROOT))] and f['object_sha256']==objects[f['object']]))
save('actual-source-headers.json',{m:str(p) for m,p in resolved.items()});save('actual-import-edges.json',edges);save('actual-source-dependency-order.json',order);save('target-source-dependency-order.json',targetorder);save('actual-source-hashes.json',sourcehash);save('native-dependency-cache-index.json',cache)
plan=dict(status='PREPARATION_ONLY_WAIT_ROOT_AUTHORIZATION',recorded_utc=datetime.now(timezone.utc).isoformat(),canonical_writes_performed=False,target_compilation_performed=False,old_canonical_sources=777,old_native_artifacts=2331,old_name_owners=18857,added_source_count=2,projected_canonical_source_count_only=779,standalone_new_declaration_prediction_only=44,projected_total_owner_prediction_only=18901,exact_import_only_line_changes=2,sources=rows,root_modules=[root],planned_umbrella_imports=['import '+root],target_source_header_count=len(targetset),joined_project_source_header_count=len(resolved),source_traversal_not_new_Lean_loader_observation=True,no_duplicate_canonical_module=True,excluded_reviewed_sources_not_promoted=EXCLUDED,root_execution_authorization_received=False,integrator_authored_targets=[],integrator_does_not_repeat_already_accepted_mathematical_review=True)
save('preview-manifest.json',plan)
assert {str(p.relative_to(ROOT)):sha(p) for p in (FORMAL/'Poincare4D').rglob('*.lean')}==old
assert all(sha(p)==h for p,h in objects.items()) and all(sha(p)==h for p,h in controls.items()) and all(sha(p)==h for p,h in locks.items())
receipt=dict(pass_=True,stage='READ_ONLY_PREFLIGHT',canonical_writes_performed=False,target_compilation_performed=False,baseline_sources=777,baseline_native_artifacts=2331,baseline_name_owners=18857,selected_independent_rootaccepted_sources=2,selected_standalone_owned=44,whole_accepted_four_source_gate_not_rerun=True,exact_import_only_changes=2,known_existing_name_overlap_count=0,anonymous_instance_count=1,actual_canonical_counts_must_be_measured=True,canonical_CompactEmbeddingFamily_identity_exact=True,all_baseline_sources_artifacts_owners_configs_unchanged=True,execution_authorization_received=False)
receipt['pass']=receipt.pop('pass_');save('verification.json',receipt)
print('READONLY PREFLIGHT PASS2 / 2import rewrites / one root / baseline777/18857 / standalone44only',flush=True)
