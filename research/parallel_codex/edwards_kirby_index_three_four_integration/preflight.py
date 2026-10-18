"""Read-only import-only preflight for accepted index3 eight + index4 one.

This file cannot promote or compile canonical sources.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,importlib.util,json,re,sys
sys.dont_write_bytecode=True
ROOT=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
EV=Path(__file__).resolve().parent;FORMAL=ROOT/'stable435/formal';NATIVE=FORMAL/'.lake/build/lib/lean'
PREV=ROOT/'research/parallel_codex/edwards_kirby_multi_handle/integration-index-two'
P3=ROOT/'research/parallel_codex/edwards_kirby_index_three_independent'
P4=ROOT/'research/parallel_codex/edwards_kirby_index_four_independent'
PREFIX='Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def save(n,d):(EV/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
def family(p):return {p,*p.parent.glob(p.name+'.*'),*p.parent.glob(p.stem+'.ir*'),*p.parent.glob(p.stem+'.ilean')}
assert not (EV/'PREFLIGHT_FREEZE.json').exists()
a=load(PREV/'root-acceptance.json');v=load(PREV/'integration-verification.json')
assert a['status'].startswith('ROOT_ACCEPTED') and a['verification_sha256']==sha(PREV/'integration-verification.json')
assert a['canonical_modules']==768 and a['canonical_compiled_declarations']==18432
assert a['final_freeze_sha256']==sha(PREV/'FINAL_PROMOTION_FREEZE.json') and v['pass']
assert all(sha(PREV/p)==h for p,h in load(PREV/'FINAL_PROMOTION_FREEZE.json')['files'].items())
old=load(PREV/'old759-canonical-source-hashes.json')
old.update({r['destination']:r['rewritten_sha256'] for r in load(PREV/'promotion.json')['sources']})
actual={str(p.relative_to(ROOT)):sha(p) for p in sorted((FORMAL/'Poincare4D').rglob('*.lean'))}
assert actual==old and len(old)==768
objects={str(p.resolve()):sha(p) for rel in old for p in family(NATIVE/Path(rel).relative_to('stable435/formal').with_suffix('.olean')) if p.is_file()}
expectedobjects=load(PREV/'old759-native-object-hashes.json')
expectedobjects.update({p:h for p,h in load(PREV/'default-native-new-object-hashes.json').items() if Path(p).is_relative_to(NATIVE/'Poincare4D')})
assert objects==expectedobjects and len(objects)==2304
owners=load(PREV/'default-native-census.json');assert len(owners)==18432
save('old768-canonical-source-hashes.json',old);save('old768-native-object-hashes.json',objects);save('old18432-name-owners.json',owners)
controls={str(FORMAL/'Poincare4D.lean'):sha(FORMAL/'Poincare4D.lean')}
for d in [FORMAL,ROOT/'stable435/differential-geometry',*sorted((FORMAL/'.lake/packages').iterdir())]:
 if not d.is_dir():continue
 for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if (d/n).is_file():controls[str((d/n).resolve())]=sha(d/n)
save('baseline-config-and-umbrella-hashes.json',controls)
v3=load(P3/'verification.json');v4=load(P4/'verification.json');n3=v3['fresh_modules'];n4=['TopIndexHandleDeformation']
assert len(n3)==8 and v3['pass'] and v4['pass']
names=n3+n4;mapping={n:PREFIX+n for n in names}
existing=['TwoSideDoubling','CylinderTorusHomeomorph','AlphaPlane','MultiCoordinateSupportedFamily','CylinderCentralAgreement','SmallTorusLift','MultiCoordinateBlock']
mapping.update({n:PREFIX+n for n in existing});reverse={v:k for k,v in mapping.items()}
assert len(reverse)==len(mapping)
assert all((FORMAL/Path(*mapping[n].split('.')).with_suffix('.lean')).is_file() for n in existing)
pat=re.compile(r'^(\s*(?:(?:public|private|meta)\s+)*import\s+)([\w.]+)(\s*)$',re.M)
source4=load(P4/'SOURCE_FREEZE.json')['sources']['TopIndexHandleDeformation']
descriptors={**v3['sources'],'TopIndexHandleDeformation':source4}
rows=[];locks={};expected=[];anon=[]
for peer,receipt,nset,gate in [(P3,P3/'root-acceptance.json',n3,v3),(P4,P4/'root-acceptance.json',n4,v4)]:
 r=load(receipt);assert r['status'].startswith('ROOT_ACCEPTED') and r['verification_sha256']==sha(peer/'verification.json')
 assert (ROOT/r['verification']).resolve()==(peer/'verification.json').resolve()
 assert gate['independent_mathematical_review'] and not gate['author_verification'] and not gate['reviewer_authored_targets']
 full=peer/'FINAL_REVIEW_FREEZE.json';assert r['final_freeze_sha256']==sha(full)
 inv=load(full)
 for p,h in inv.get('files',inv.get('artifacts',{})).items():
  q=Path(p) if Path(p).is_absolute() else (ROOT/p if p.startswith('research/') else peer/p)
  assert sha(q)==(h['sha256'] if isinstance(h,dict) else h)
 compiled=load(peer/('compiled-declarations.json' if peer==P3 else 'fresh/all-compiled-declarations.json'))
 locks[str(receipt)]=sha(receipt);locks[str(peer/'verification.json')]=sha(peer/'verification.json');locks[str(full)]=sha(full)
 for n in nset:
  d=descriptors[n];source=Path(d['source']) if Path(d['source']).is_absolute() else ROOT/d['source']
  assert sha(source)==d['sha256']
  if n=='TopIndexHandleDeformation':assert r['source_sha256']==d['sha256'] and gate['source_sha256']==d['sha256']
  dest=FORMAL/Path(*mapping[n].split('.')).with_suffix('.lean')
  assert not dest.exists() and not list((FORMAL/'Poincare4D').rglob(n+'.lean'))
  text=source.read_text();rewrite=pat.sub(lambda m:m[1]+mapping.get(m[2],m[2])+m[3],text)
  assert pat.sub(lambda m:m[1]+reverse.get(m[2],m[2])+m[3],rewrite)==text
  assert len(text.splitlines(keepends=True))==len(rewrite.splitlines(keepends=True))
  changes=[]
  for i,(x,y) in enumerate(zip(text.splitlines(keepends=True),rewrite.splitlines(keepends=True)),1):
   if x!=y:
    m=pat.fullmatch(x);assert m and y==m[1]+mapping[m[2]]+m[3]
    changes.append(dict(line=i,before=x.rstrip('\n'),after=y.rstrip('\n')))
  preview=EV/'preview-sources'/Path(*mapping[n].split('.')).with_suffix('.lean');preview.parent.mkdir(parents=True,exist_ok=True);preview.write_text(rewrite)
  own=[d for d in compiled if d['module']==n];assert len(own)==gate['compiled_counts'][n]
  for c in own:expected.append({**c,'standalone_name':c['name'],'name':c['name'].replace('_private.'+n+'.','_private.'+mapping[n]+'.',1),'module':mapping[n]})
  local=[dict(line=i,text=l) for i,l in enumerate(text.splitlines(),1) if re.match(r'^(?:local\s+)?instance\s*:',l)]
  inst=[c['name'] for c in own if '.inst' in c['name'] and not(c['internal'] or c['private'])]
  anon.append(dict(module=n,source_declarations=local,standalone_public_instance_names=inst))
  rows.append(dict(original_module=n,source=str(source.relative_to(ROOT)),source_sha256=d['sha256'],module=mapping[n],destination=str(dest.relative_to(ROOT)),preview=str(preview.relative_to(EV)),rewritten_sha256=sha(preview),import_changes=changes,only_import_lines_changed=True,peer=str((peer/'verification.json').relative_to(ROOT)),peer_sha256=sha(peer/'verification.json'),root_acceptance=str(receipt.relative_to(ROOT)),root_acceptance_sha256=sha(receipt),compiled_standalone=len(own),public_standalone=sum(not(c['internal'] or c['private']) for c in own)))
  locks[str(source)]=d['sha256']
assert len(expected)==426 and len({d['name'] for d in expected})==426
overlap=[dict(**d,accepted_old_owner=owners[d['name']]) for d in expected if d['name'] in owners]
assert len(overlap)==1 and overlap[0]['name']=='MultiCoordinateBlock.carrier.eq_1' and overlap[0]['internal'] and not overlap[0]['private']
eq=load(EV/'equation-overlap-check/verification.json')
assert eq['pass'] and eq['full_type_value_levels_axioms_exactly_equal'] and eq['equation_lemma_is_generated_internal']
assert eq['old_owner_to_preserve']==overlap[0]['accepted_old_owner']
save('ownership-precheck.json',dict(standalone_prediction_only=426,known_existing_generated_overlap=overlap,
 conditional_new_owner_prediction_if_old_owner_preserved_and_no_other_changes=425,
 conditional_total_owner_prediction_only=18857,naive_standalone_total_prediction_not_corrected_by_proof_edits=18858,
 equation_exact_metadata_evidence='equation-overlap-check/verification.json',new_predicted_name_collisions=[],
 actual_canonical_counts_must_be_measured=True,anonymous_instance_context_names_may_change=True,anonymous_instance_inventory=anon,records=expected))
save('mapping.json',mapping);save('research-input-hashes.json',locks)
spec=importlib.util.spec_from_file_location('parser',ROOT/'research/build435stable/verify-current.py');parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
def imports(p):
 out=[];prelude=False
 for line in parser.without_comments(p.read_text()).splitlines():
  line=line.strip()
  if not line or line=='module':continue
  if line=='prelude':prelude=True;continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not m:break
  out.extend(m[1].split())
 if not prelude and 'Init' not in out:out.insert(0,'Init')
 return out
tool=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
search=[EV/'preview-sources',FORMAL,ROOT/'stable435/differential-geometry',*sorted(p for p in (FORMAL/'.lake/packages').iterdir() if p.is_dir() and not p.name.startswith('.')),tool.parent.parent/'src/lean',tool.parent.parent/'src/lean/lake']
resolved={};edges={};order=[]
def resolve(m):
 if m in resolved:return
 rel=Path(*m.split('.')).with_suffix('.lean');p=next((r/rel for r in search if (r/rel).is_file()),None);assert p,('Missing source',m)
 resolved[m]=p.resolve();edges[m]=imports(p)
 for d in edges[m]:resolve(d)
 order.append(m)
roots=[mapping['OriginalIndexThreeDeformation'],mapping['TopIndexHandleDeformation']]
for m in roots:resolve(m)
assert {mapping[n] for n in names}<=set(resolved);targetset=set(resolved);targetorder=list(order)
oldmods={str(Path(p).relative_to('stable435/formal').with_suffix('')).replace('/','.') for p in old}
for m in ['Poincare4D',*sorted(oldmods)]:resolve(m)
assert not set(mapping).intersection(resolved)
base=list(map(Path,load(PREV/'fresh-environment.json')['LEAN_PATH'].split(':')[1:]));assert all('/research/' not in str(p) for p in base)
cache={};sourcehash={}
for m,p in resolved.items():
 sourcehash[str(p)]=sha(p)
 if m in {mapping[n] for n in names}:continue
 rel=Path(*m.split('.')).with_suffix('.olean');o=next((r/rel for r in base if (r/rel).is_file()),None)
 assert o and '/research/' not in str(o.resolve()),(m,o)
 cache[m]=dict(source=str(p),source_sha256=sha(p),object=str(o.resolve()),object_sha256=sha(o))
for n in names:
 assert all(not (r/Path(*mapping[n].split('.')).with_suffix('.olean')).exists() and not(r/(n+'.olean')).exists() for r in base)
save('actual-source-headers.json',{m:str(p) for m,p in resolved.items()});save('actual-import-edges.json',edges);save('actual-source-dependency-order.json',order);save('target-source-dependency-order.json',targetorder);save('actual-source-hashes.json',sourcehash);save('native-dependency-cache-index.json',cache)
plan=dict(status='PREPARATION_ONLY_NO_CANONICAL_AUTHORIZATION',recorded_utc=datetime.now(timezone.utc).isoformat(),canonical_writes_performed=False,target_compilation_performed=False,old_canonical_sources=768,old_native_artifacts=2304,old_name_owners=18432,added_source_count=9,projected_canonical_source_count=777,standalone_new_declaration_prediction_only=426,conditional_new_owner_prediction_if_only_known_old_overlap=425,conditional_total_owner_prediction_only=18857,known_old_generated_equation_overlap=overlap,equation_metadata_verification_sha256=sha(EV/'equation-overlap-check/verification.json'),exact_import_only_line_changes=sum(len(r['import_changes']) for r in rows),sources=rows,root_modules=roots,planned_umbrella_imports=['import '+m for m in roots],target_source_header_count=len(targetset),joined_project_source_header_count=len(resolved),source_traversal_not_new_Lean_loader_observation=True,no_duplicate_canonical_module=True,root_authorization_received=False,integrator_authored_targets=[],integrator_independent_target_review_scope=n3,index4_independent_review_by_root=True)
save('preview-manifest.json',plan)
assert {str(p.relative_to(ROOT)):sha(p) for p in (FORMAL/'Poincare4D').rglob('*.lean')}==old
assert all(sha(p)==h for p,h in objects.items()) and all(sha(p)==h for p,h in controls.items())
assert all(sha(p)==h for p,h in locks.items())
receipt=dict(stage='READ_ONLY_PREFLIGHT',canonical_writes_performed=False,target_compilation_performed=False,baseline_sources=768,baseline_native_artifacts=2304,baseline_name_owners=18432,proposed_sources=9,exact_import_only_changes=plan['exact_import_only_line_changes'],all_nine_independent_peer_and_root_receipts_checked=True,root_execution_authorization_received=False,all_baseline_sources_artifacts_owners_configs_unchanged=True,known_existing_generated_equation_exactly_equal=True,old_generated_owner_must_remain_unchanged=True)
receipt['pass']=True;save('verification.json',receipt)
print('READONLY PREFLIGHT PASS9',plan['exact_import_only_line_changes'],'rewrites; baseline768/18432; predicted426 only',flush=True)
