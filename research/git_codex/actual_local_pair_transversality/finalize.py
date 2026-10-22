#!/usr/bin/env python3
import pathlib,json,hashlib,re,datetime,subprocess
R=pathlib.Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
now=datetime.datetime.now(datetime.timezone.utc).isoformat()
config=json.loads((R/'environment/environment.json').read_text())
def verify(p,src):
 a=json.loads(p.read_text())
 assert a['exit_code']==0 and a['watchdog_reason'] is None
 assert a['source_sha256']==a['source_sha256_after']==sha(src)
 assert sha(pathlib.Path(a['source_snapshot']))==a['source_snapshot_sha256']==sha(src)
 assert sha(pathlib.Path(a['log_path']))==a['log_sha256']
 assert sha(pathlib.Path(a['olean_path']))==a['olean_sha256']
 assert sha(pathlib.Path(a['environment']))==a['environment_sha256']==a['environment_sha256_after']
 assert sha(pathlib.Path(a['environment_snapshot']))==a['environment_sha256']
 return {'module':a['module'],'source':str(src),'source_sha256':sha(src),'receipt':str(p.relative_to(R)),'receipt_sha256':sha(p),'olean':a['olean_path'],'olean_sha256':a['olean_sha256'],'warnings':pathlib.Path(a['log_path']).read_text().count('warning:')}
owned=['LocalPairTransversalityTarget','NativePairDerivativeAlgebra','LocalPairPerturbation','LocalPairTransversalityConsumer','AuditLocalPairTransversality']
checks=[]
for m in owned:
 p=next(p for p in reversed(sorted((R/'build').glob(m+'-*.json'))) if json.loads(p.read_text())['exit_code']==0)
 src=R/'source'/(m+'.lean'); text=src.read_text()
 assert not re.search(r'\b(?:sorry|admit|sorryAx)\b',text)
 assert not re.search(r'^\s*axiom\s',text,re.M)
 checks.append(verify(p,src))
f=json.loads((R/'TARGET_FREEZE.json').read_text()); assert sha(pathlib.Path(f['source']))==f['sha256']
closure=json.loads((R/'environment/required_supplier_closure.json').read_text())
S=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry')
suppliers=[]
for m in closure['compile_order']:
 p=R/'build'/(m.replace('.','_')+'-001.json')
 suppliers.append(verify(p,S/(m.replace('.','/')+'.lean')))
origins={}
for m,deps in closure['edges'].items():
 for d in deps:
  q=next(pathlib.Path(p)/(d.replace('.','/')+'.olean') for p in config['LEAN_PATH'].split(':') if (pathlib.Path(p)/(d.replace('.','/')+'.olean')).is_file())
  origins[d]={'resolved_object_origin':str(q.resolve()),'object_sha256':sha(q)}
(R/'SUPPLIER_VERIFICATION.json').write_text(json.dumps({'at':now,'status':'PASS','bounded_missing_closure_only':True,'unchanged_pinned_sources':True,'suppliers':suppliers,'selected_direct_import_origins':origins,'initial_receipt_collision_honestly_preserved':'provenance/SUPPLIER_RECEIPT_REPAIR.md'},indent=2)+'\n')
audit=pathlib.Path(json.loads((R/'build/AuditLocalPairTransversality-001.json').read_text())['log_path']).read_text()
assert 'UNIQUE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS' in audit
count=int(re.search(r'^COUNT\t(\d+)$',audit,re.M).group(1))
version=subprocess.check_output([config['lean'],'--version'],text=True).strip()
record={'task':'ACTUAL-LOCAL-PAIR-TRANSVERSALITY','at':now,'status':'AUTHOR_VERIFIED_READY_FOR_ROOT_REVIEW','official_lean':version,'frozen_raw_target_unchanged':True,'exact_expanded_raw_consumer_compiled':True,'all_owned_std3_safety':'PASS','owned_logical_declarations':count,'owned_proof_modules':4,'gate_module':'AuditLocalPairTransversality','allowed_axioms':['propext','Classical.choice','Quot.sound'],'warnings':sum(x['warnings'] for x in checks),'human_expert_semantics':'NOT_REVIEWED','formal_original_freedman_complete':False,'no_git_operations':True,'no_foreign_edits':True,'no_full_dependency_rebuild':True,'bounded_supplier_verification':'SUPPLIER_VERIFICATION.json','receipts':checks,'remaining':['Compact original-S native rank preservation (separate root-owned parametric rank stability)','Finite/global pair-region assembly preserving earlier regions','Global genericity and triple-point avoidance','Whitney framing/disks, global intersection labels, Whitney moves and DET']}
(R/'FINAL_VERIFICATION.json').write_text(json.dumps(record,indent=2)+'\n')
(R/'HANDOFF.json').write_text(json.dumps({'task':record['task'],'status':'SUBMITTED_AUTHOR_VERIFIED','at':now,'scope':str(R),'commit_sha':None,'note':'No Git authorized; root owns guarded host commit','entry_module':'LocalPairTransversalityConsumer','namespace':'Poincare4D.ActualLocalPairTransversality','exports':['localPairTransversalityTarget_holds','exact_expanded_raw_consumer','native_complementary_of_surjective','nativeSelfTransverse_of_covered_pair_region'],'real_consumer':'Finite/global actual self-pair transversality; same local joint family available for root compact native-rank stability','remaining':record['remaining'],'verification':'FINAL_VERIFICATION.json','report':'REPORT.md'},indent=2)+'\n')
paths=[]
for d in ['source','build','environment','provenance']:
 paths.extend(p for p in (R/d).rglob('*') if p.is_file() and not p.is_symlink())
paths.extend(p for p in R.iterdir() if p.is_file() and p.name!='READY_FOR_COMMIT.json')
files=[{'path':str(p.relative_to(R)),'sha256':sha(p),'bytes':p.stat().st_size} for p in sorted(set(paths))]
(R/'READY_FOR_COMMIT.json').write_text(json.dumps({'task':record['task'],'status':'READY_FOR_GUARDED_HOST_COMMIT','at':now,'scope':str(R),'file_count':len(files),'files':files,'objects_excluded_but_receipted':True,'initial_failed_attempts_preserved':True},indent=2)+'\n')
print(json.dumps({'status':record['status'],'all_owned':count,'files':len(files),'warnings':record['warnings']},indent=2))
