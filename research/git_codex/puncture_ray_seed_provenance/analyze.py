"""Read-only classification of the frozen seed's previously unconfirmed inputs."""
from pathlib import Path
from datetime import datetime,timezone
import json,hashlib,collections
W=Path(__file__).resolve().parent;A=W.parent/'puncture_ray_seed';L=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182');C=L/'research/terminal_codex_wave_20261018/proper_flow_review/resume-007'
read=lambda p:json.loads(Path(p).read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
P=read(A/'evidence/inherited-source-object-pairs.json');U={m:r for m,r in P.items() if r['role']=='CURRENT_READONLY_NATIVE_SOURCE_MAIN_SNAPSHOT_NOT_RECOMPILED'};assert len(U)==821
G=collections.defaultdict(set)
for ln in ((W/'native-import-graph.log').read_text()+'\n'+(W/'extra-native-header.log').read_text()).splitlines():
 if ln.startswith('EDGE\t'):
  _,m,i=ln.split('\t');G[m].add(i)
def closure(roots):
 seen=set();todo=list(roots)
 while todo:
  m=todo.pop()
  if m in seen:continue
  seen.add(m);todo.extend(G[m]-seen)
 return seen
canon=read(C/'canonical-unchanged-inputs.json');data={};controls={}
for m,r in U.items():
 for p,h in [(r['source'],r['source_sha256']),(r['physical_object'],r['object_sha256'])]:
  assert sha(p)==h and canon.get(p)==h,(m,p)
  controls[p]=h
 data[m]={'source':r['source'],'source_sha256':r['source_sha256'],'physical_object':r['physical_object'],'object_sha256':r['object_sha256'],'family':r['family'],'canonical_source_and_main_hash_match':True,'source_to_compilation_receipt_established_by_this_diagnosis':False}
base=['Mathlib.Geometry.Manifold.ChartedSpace','Mathlib.Analysis.Normed.Module.Ball.Homeomorph','Mathlib.Analysis.InnerProductSpace.PiL2','Mathlib.Geometry.Euclidean.Inversion.Basic','Mathlib.Analysis.SpecialFunctions.Exp','Mathlib.Topology.Maps.Proper.Basic','Mathlib.Topology.LocalAtTarget','Mathlib.Tactic.Linarith','Mathlib.Tactic.NormNum']
sets={'frozen_seed_native_import_closure':closure(['PunctureRaySeed']),'audit_Lean_native_import_closure':closure(['Lean']),'primitive_proposal_native_import_closure':closure(base),'chartDisk_thin_alternative_native_import_closure':closure(['DifferentialGeometry.Topology.Manifold.ChartDisk.Construction','Mathlib.Geometry.Euclidean.Inversion.Basic','Mathlib.Analysis.SpecialFunctions.Exp'])}
for label,s in sets.items():
 assert all(m in P or m in read(W.parent/'newman_reference_build/build-01/actual-source-object-pairs.json') or m=='PunctureRaySeed' for m in s),(label,s-set(P)-{'PunctureRaySeed'})
assert set(U)<=sets['frozen_seed_native_import_closure'];assert not(set(U)&sets['audit_Lean_native_import_closure'])
prior={}
for f in [W.parent/'horn_handle_transport_peer/evidence/inherited-source-object-pairs.json']:
 d=read(f);hit={m for m,r in U.items() if d.get(m,{}).get('source_sha256')==r['source_sha256'] and d.get(m,{}).get('object_sha256')==r['object_sha256']}
 prior[str(f)]={'matched_pairs':len(hit),'provenance_is_old_snapshot_not_fresh_compilation':True,'example':d.get('DifferentialGeometry.Topology.Homology.SingularPair')}
for p in [A/'SOURCE_FREEZE.json',A/'FINAL_FREEZE.json',A/'verification.json',A/'evidence/inherited-source-object-pairs.json',C/'canonical-unchanged-inputs.json',C/'canonical-verification.json',C/'root-acceptance.json',W/'NativeImportGraph.input',W/'native-import-graph.log',Path(__file__)]:controls[str(p)]=sha(p)
E={'status':'READONLY_DIAGNOSIS_COMPLETE_NOT_NEW_LIBRARY_VERIFICATION','at':datetime.now(timezone.utc).isoformat(),'unconfirmed_count':821,'families':dict(collections.Counter(m.split('.')[0] for m in U)),'DG_categories':dict(collections.Counter(m.split('.')[2] for m in U if m.startswith('DifferentialGeometry.'))),'Mathlib_categories':dict(collections.Counter(m.split('.')[1] for m in U if m.startswith('Mathlib.'))),'official_Lean_or_Init_toolchain_among821':0,'project_Poincare_among821':0,'all821_are_in_actual_seed_import_closure':True,'unknown821_due_only_to_added_Lean_audit_import':0,'native_import_closure_counts':{k:len(v) for k,v in sets.items()},'unconfirmed_per_alternative':{k:sorted(set(U)&v) for k,v in sets.items()},'frozen_body_unchanged_minimum_uncovered_set':sorted(U),'primitive_proposed_imports':base,'prior_receipt_limits':prior,'source_main_pairs':data,'all821_match_accepted_canonical_unchanged_hashes':True,'matching_old_hash_inventory_not_asserted_as_compilation_receipt':True,'formal_proof_or_reference_rebuild_performed':False,'native_header_metadata_reader_ran':True,'other_directories_modified':False}
(W/'evidence.json').write_text(json.dumps(E,indent=2)+'\n');(W/'readonly-hashes.json').write_text(json.dumps(controls,indent=2)+'\n')
print(json.dumps({k:E[k] for k in ['families','DG_categories','Mathlib_categories','native_import_closure_counts']},indent=2));print('primitive-unconfirmed',E['unconfirmed_per_alternative']['primitive_proposal_native_import_closure'])
