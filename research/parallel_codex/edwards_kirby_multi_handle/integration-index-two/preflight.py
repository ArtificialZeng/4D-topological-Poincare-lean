"""Read-only canonical preflight. Writes only this staging/evidence directory.

No canonical promotion or compilation is authorized by running this file.
"""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,importlib.util,json,re,sys
sys.dont_write_bytecode=True
ROOT=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
EV=Path(__file__).resolve().parent
FORMAL=ROOT/'stable435/formal';NATIVE=FORMAL/'.lake/build/lib/lean'
EK=ROOT/'research/parallel_codex/edwards_kirby_periodization'
MULTI=ROOT/'research/parallel_codex/edwards_kirby_multi_handle'
PREV=ROOT/'research/parallel_codex/edwards_kirby_relative_handle/integration-handle-deformation'
PREFIX='Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def save(n,d):(EV/n).write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
def family(p):return sorted({p,*p.parent.glob(p.name+'.*'),*p.parent.glob(p.stem+'.ir*'),*p.parent.glob(p.stem+'.ilean')})
def utc():return datetime.now(timezone.utc).isoformat()
assert EV==MULTI/'integration-index-two'
assert not (EV/'preflight-verification.json').exists(),'Preserve the original preflight; use a bounded revision if required.'

# This receipt binds the actual canonical census, not the 353 standalone prediction.
accepted=load(PREV/'root-acceptance.json');prior=load(PREV/'verification.json')
assert accepted['status'].startswith('ROOT_ACCEPTED')
assert accepted['canonical_modules']==759 and accepted['canonical_compiled_declarations']==17975
assert accepted['verification_sha256']==sha(PREV/'verification.json')
assert accepted['final_freeze_sha256']==sha(PREV/'FINAL_PROMOTION_FREEZE.json')
assert all(sha(PREV/p)==h for p,h in load(PREV/'FINAL_PROMOTION_FREEZE.json')['files'].items())
assert prior['pass'] and prior['all_required_gates_pass']
old=load(PREV/'old750-canonical-source-hashes.json')
old.update({r['destination']:r['rewritten_sha256'] for r in load(PREV/'promotion.json')['sources']})
actual={str(p.relative_to(ROOT)):sha(p) for p in sorted((FORMAL/'Poincare4D').rglob('*.lean'))}
assert actual==old and len(old)==759
owners=load(PREV/'default-native-census.json');assert len(owners)==17975
oldobjects={}
for rel in old:
 p=NATIVE/Path(rel).relative_to('stable435/formal').with_suffix('.olean')
 assert p.is_file() and not p.is_symlink()
 for a in family(p):
  if a.is_file():oldobjects[str(a.resolve())]=sha(a)
expectedobjects=load(PREV/'old750-native-object-hashes.json')
expectedobjects.update({p:h for p,h in load(PREV/'default-native-new-object-hashes.json').items()
                        if Path(p).is_relative_to(NATIVE/'Poincare4D')})
assert oldobjects==expectedobjects
save('old759-canonical-source-hashes.json',old)
save('old759-native-object-hashes.json',oldobjects)
save('old17975-name-owners.json',owners)
controls={str(FORMAL/'Poincare4D.lean'):sha(FORMAL/'Poincare4D.lean')}
for d in [FORMAL,ROOT/'stable435/differential-geometry',*sorted((FORMAL/'.lake/packages').iterdir())]:
 if not d.is_dir():continue
 for name in ['lakefile.lean','lakefile.toml','lake-manifest.json','lean-toolchain']:
  if (d/name).is_file():controls[str((d/name).resolve())]=sha(d/name)
save('baseline-config-and-umbrella-hashes.json',controls)

groups=[
 dict(names=['MultiCoordinateBlock','MultiCoordinateSupportedFamily'],
      freeze=EK/'multi-coordinate-independent/SOURCE_FREEZE.json',
      gate=EK/'multi-coordinate-independent/verification.json',accept=EK/'multi-coordinate-root-acceptance.json',
      count_role='accepted_independent'),
 dict(names=['TwoSideDoubling','RelativeTwoSideTorus'],freeze=MULTI/'SOURCE_FREEZE.json',
      gate=MULTI/'root-independent/verification.json',accept=MULTI/'root-acceptance.json',
      count_role='accepted_independent'),
 dict(names=['IndexTwoModel','IndexTwoConjugatedFamily','IndexTwoTorusFamily','IndexTwoBoundedLift','IndexTwoDeformation'],
      freeze=MULTI/'INDEX_TWO_DEFORMATION_SOURCE_FREEZE.json',
      gate=MULTI/'index-two-deformation-evidence/verification.json',accept=None,
      count_role='author_only_pending_independent_review_and_root_acceptance')]
names=[n for g in groups for n in g['names']];assert len(names)==9
mapping={n:PREFIX+n for n in names}
existing_short=['RadialFixedExterior','SideDoubling','CylinderTorusHomeomorph',
                'AlphaPlane','CylinderCentralAgreement','SmallTorusLift']
mapping.update({n:PREFIX+n for n in existing_short})
for n in existing_short:
 assert str((FORMAL/Path(*mapping[n].split('.')).with_suffix('.lean')).relative_to(ROOT)) in old
reverse={v:k for k,v in mapping.items()}
assert len(reverse)==len(mapping)
pat=re.compile(r'^(\s*(?:(?:public|private|meta)\s+)*import\s+)([\w.]+)(\s*)$',re.M)
rows=[];expected=[];accepted_sources={};inputlocks={}
for group in groups:
 freeze=load(group['freeze']);v=load(group['gate']);assert v['pass'] and v['hashes_unchanged']
 assert v['whole_sources_zero_diagnostics'] and set(v['axioms'])<={'propext','Classical.choice','Quot.sound'}
 if group['accept']:
  a=load(group['accept']);assert a['status'].startswith('ROOT_ACCEPTED')
  assert a['verification_sha256']==sha(group['gate'])
  assert (ROOT/a['verification']).resolve()==group['gate']
  assert v['independent_mathematical_review'] and not v['author_verification']
  accepted_sources.update(a['sources'])
  inputlocks[str(group['accept'])]=sha(group['accept'])
 else:
  assert not v.get('independent_mathematical_review',False)
 inputlocks[str(group['freeze'])]=sha(group['freeze']);inputlocks[str(group['gate'])]=sha(group['gate'])
 compiled=load(group['gate'].parent/'compiled-declarations.json')
 for n in group['names']:
  f=freeze['sources'][n];p=ROOT/f['source'];assert sha(p)==f['sha256']
  assert not list((FORMAL/'Poincare4D').rglob(n+'.lean')),'Duplicate canonical basename'
  text=p.read_text();rewritten=pat.sub(lambda m:m[1]+mapping.get(m[2],m[2])+m[3],text)
  assert pat.sub(lambda m:m[1]+reverse.get(m[2],m[2])+m[3],rewritten)==text
  changes=[]
  assert len(text.splitlines(keepends=True))==len(rewritten.splitlines(keepends=True))
  for i,(before,after) in enumerate(zip(text.splitlines(keepends=True),rewritten.splitlines(keepends=True)),1):
   if before!=after:
    m=pat.fullmatch(before);assert m and after==m[1]+mapping[m[2]]+m[3]
    changes.append(dict(line=i,before=before.rstrip('\n'),after=after.rstrip('\n')))
  dest=FORMAL/Path(*mapping[n].split('.')).with_suffix('.lean');assert not dest.exists()
  preview=EV/'preview-sources'/Path(*mapping[n].split('.')).with_suffix('.lean')
  preview.parent.mkdir(parents=True,exist_ok=True);assert not preview.exists();preview.write_text(rewritten)
  module_rows=[d for d in compiled if d['module']==n]
  assert len(module_rows)==v['compiled_counts'][n]
  for d in module_rows:
   newname=d['name'].replace('_private.'+n+'.','_private.'+mapping[n]+'.',1)
   expected.append(dict(**{**d,'module':mapping[n],'name':newname},standalone_name=d['name'],original_module=n))
  rows.append(dict(original_module=n,source=f['source'],source_sha256=f['sha256'],
   source_freeze=str(group['freeze'].relative_to(ROOT)),source_freeze_sha256=sha(group['freeze']),
   module=mapping[n],destination=str(dest.relative_to(ROOT)),preview=str(preview.relative_to(EV)),
   rewritten_sha256=sha(preview),import_changes=changes,only_import_lines_changed=True,
   verification=str(group['gate'].relative_to(ROOT)),verification_sha256=sha(group['gate']),
   verification_role=group['count_role'],root_acceptance=str(group['accept'].relative_to(ROOT)) if group['accept'] else None,
   root_acceptance_sha256=sha(group['accept']) if group['accept'] else None,
   compiled_standalone=v['compiled_counts'][n],public_standalone=v['public_counts'][n]))
  inputlocks[str(p)]=f['sha256']

save('mapping.json',mapping);save('source-input-hashes.json',inputlocks)
duplicates=[n for n in {d['name'] for d in expected} if sum(e['name']==n for e in expected)>1]
oldcollisions=[d for d in expected if d['name'] in owners]
assert not duplicates and not oldcollisions
save('ownership-precheck.json',dict(standalone_count_prediction_only=len(expected),
 distinct_predicted_names=len({d['name'] for d in expected}),old_name_collisions=oldcollisions,
 new_predicted_name_collisions=duplicates,canonical_generated_instance_names_context_sensitive=True,
 final_native_owner_counts_must_be_measured_not_assumed=True,records=expected))

# Traverse genuine imports, not a guessed list of transitive consumers.
spec=importlib.util.spec_from_file_location('accepted_header_parser',ROOT/'research/build435stable/verify-current.py')
parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
def imports(p):
 result=[];prelude=False
 for line in parser.without_comments(p.read_text()).splitlines():
  line=line.strip()
  if not line or line=='module':continue
  if line=='prelude':prelude=True;continue
  m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not m:break
  result.extend(m[1].split())
 if not prelude and 'Init' not in result:result.insert(0,'Init')
 return result
tool=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
search=[EV/'preview-sources',FORMAL,ROOT/'stable435/differential-geometry',
        *sorted(d for d in (FORMAL/'.lake/packages').iterdir() if d.is_dir() and not d.name.startswith('.')),
        tool.parent.parent/'src/lean',tool.parent.parent/'src/lean/lake']
resolved={};edges={};order=[];visiting=set()
def resolve(m):
 if m in resolved:return
 assert m not in visiting,('Import cycle',m);visiting.add(m)
 rel=Path(*m.split('.')).with_suffix('.lean');p=next((r/rel for r in search if (r/rel).is_file()),None)
 assert p,('Unresolved actual import',m)
 resolved[m]=p.resolve();edges[m]=imports(p)
 for dep in edges[m]:resolve(dep)
 order.append(m);visiting.remove(m)
resolve(mapping['IndexTwoDeformation'])
assert {mapping[n] for n in names}<=set(resolved)
assert not set(mapping).intersection(resolved),'Research-short module remains in proposed closure'
targetorder=list(order);targetset=set(resolved)
oldmods={str(Path(p).relative_to('stable435/formal').with_suffix('')).replace('/','.') for p in old}
for m in ['Poincare4D',*sorted(oldmods)]:resolve(m)
assert not set(mapping).intersection(resolved)
assert all('/research/' not in str(p) or p.is_relative_to(EV/'preview-sources') for p in resolved.values())
base=list(map(Path,load(PREV/'fresh-environment.json')['LEAN_PATH'].split(':')[1:]))
assert all('/research/' not in str(p) for p in base)
cache={};sourcehashes={}
newmodules={mapping[n] for n in names}
for m,p in resolved.items():
 sourcehashes[str(p)]=sha(p)
 if m in newmodules:continue
 obj=next((b/Path(*m.split('.')).with_suffix('.olean') for b in base
           if (b/Path(*m.split('.')).with_suffix('.olean')).is_file()),None)
 assert obj and '/research/' not in str(obj.resolve()),('Missing native dependency',m,obj)
 cache[m]=dict(source=str(p),source_sha256=sha(p),object=str(obj.resolve()),object_sha256=sha(obj))
for n in names:
 rel=Path(*mapping[n].split('.')).with_suffix('.olean')
 assert not any((b/rel).exists() for b in base),'Unpromoted canonical target object already exists'
 assert not any((b/(n+'.olean')).exists() for b in base),'Research-short native fallback exists'
save('actual-source-headers.json',{m:str(p) for m,p in resolved.items()})
save('actual-source-hashes.json',sourcehashes)
save('actual-import-edges.json',edges)
save('actual-source-dependency-order.json',order)
save('target-source-dependency-order.json',targetorder)
save('native-dependency-cache-index.json',cache)
save('prepared-environment.json',dict(tool=str(tool),cwd=str(FORMAL),
 planned_native_dependency_paths=list(map(str,base)),prepared_only=True,canonical_target_fallback_absent=True))
plan=dict(status='PREPARATION_ONLY_PENDING_INDEX_TWO_PEER_ROOT_ACCEPTANCE_AND_EXECUTION_AUTHORIZATION',
 recorded_utc=utc(),canonical_writes_performed=False,canonical_compilation_performed=False,
 accepted_baseline=dict(path=str(PREV.relative_to(ROOT)),acceptance_sha256=sha(PREV/'root-acceptance.json'),
                       verification_sha256=sha(PREV/'verification.json'),canonical_source_count=759,
                       canonical_native_artifact_count=len(oldobjects),name_owner_count=17975),
 added_source_count=9,projected_filesystem_source_count=768,
 standalone_new_count_prediction_only=len(expected),projected_name_owner_count_prediction_only=17975+len(expected),
 exact_import_line_change_count=sum(len(r['import_changes']) for r in rows),sources=rows,
 existing_short_import_mappings={n:mapping[n] for n in existing_short},
 planned_umbrella_imports=['import '+mapping['IndexTwoDeformation']],
 actual_target_dependency_header_count=len(targetset),all_project_plus_targets_dependency_header_count=len(resolved),
 dependency_snapshot_is_source_traversal_not_new_actual_Lean_loader_observation=True,
 all_nine_reachable_from_terminal=True,duplicate_canonical_modules=[],
 peer_receipts_rechecked_not_rerun=True,independent_target_math_review_claimed=False,
 author_target_objects_not_used_for_compilation=True,root_execution_authorization_received=False)
save('preview-manifest.json',plan)
assert {str(p.relative_to(ROOT)):sha(p) for p in (FORMAL/'Poincare4D').rglob('*.lean')}==old
assert all(sha(p)==h for p,h in oldobjects.items())
assert all(sha(p)==h for p,h in controls.items())
assert all(sha(p)==h for p,h in inputlocks.items())
save('preflight-verification.json',dict(pass_=True,status='PREPARATION_ONLY',recorded_utc=utc(),
 canonical_writes_performed=False,canonical_compilation_performed=False,canonical_sources=759,
 native_artifacts=len(oldobjects),canonical_name_owners=17975,new_source_previews=9,
 import_line_changes=plan['exact_import_line_change_count'],
 baseline_sources_native_artifacts_owners_and_configs_locked=True,
 no_duplicate_canonical_targets=True,actual_source_closure_resolved=True,
 all_nine_reachable_from_terminal=True,initial_index_two_peer_status='PENDING_NOT_COUNTED_AS_ACCEPTED',
 peer_and_root_receipts_present_for_first_four=True,root_execution_authorization_received=False))
print('READONLY PREFLIGHT PASS',759,17975,len(oldobjects),'artifacts;',len(rows),'sources;',
      plan['exact_import_line_change_count'],'import rewrites;',len(expected),'standalone prediction only',flush=True)
