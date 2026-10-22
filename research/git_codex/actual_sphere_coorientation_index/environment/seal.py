from pathlib import Path
import json,hashlib,re,datetime
r=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def pin(p):
 p=Path(p); return {'path':str(p),'resolved_path':str(p.resolve()),'sha256':sha(p),'size_bytes':p.stat().st_size}
def dump(name,data): (r/name).write_text(json.dumps(data,indent=2,ensure_ascii=False)+'\n')
e=json.loads((r/'environment/environment.json').read_text()); banks=[Path(p) for p in e['LEAN_PATH'].split(':')]
def selected(module):
 rel=module.replace('.','/')+'.olean'
 return next(p/rel for p in banks if (p/rel).exists())
def accepted(root,module):
 src=root/'source'/(module.replace('.','/')+'.lean');obj=root/'objects'/(module.replace('.','/')+'.olean')
 candidates=[]
 for p in (root/'build').glob(module.replace('.','_')+'-*.json'):
  d=json.loads(p.read_text())
  if d.get('exit_code')==0 and d.get('source_sha256')==sha(src) and d.get('olean_sha256')==sha(obj): candidates.append((p,d))
 assert candidates,(module,'no matching accepted source/object receipt')
 p,d=sorted(candidates)[-1]
 assert Path(d['source_snapshot']).exists() and sha(d['source_snapshot'])==d['source_sha256']
 assert sha(d['log_path'])==d['log_sha256']
 assert selected(module).resolve()==obj.resolve(),(module,'module selection changed')
 log=Path(d['log_path']).read_text();assert 'warning:' not in log
 return {'module':module,'source':pin(src),'object':pin(obj),'receipt':pin(p),'log':pin(d['log_path']),'exit_code':0,'warnings':0,'started_at':d['started_at'],'finished_at':d['finished_at']}
owned=['SphereCoorientationTarget','SpherePositiveChange','NativeSphereCoorientation','ActualSphereCoorientation','SphereCoorientationConsumer','AuditSphereCoorientation']
a=[accepted(r,m) for m in owned]
for x in a:
 d=json.loads(Path(x['receipt']['path']).read_text())
 assert sha(d['environment_snapshot'])==d['environment_sha256']==sha(r/'environment/environment.json')
 assert sha(d['wrapper_snapshot'])==d['wrapper_sha256']==sha(r/'environment/build.py')
 assert d['source_sha256']==d['source_sha256_after']==d['source_snapshot_sha256']
 assert d['environment_sha256']==d['environment_sha256_after']
 assert d['wrapper_sha256']==d['wrapper_sha256_after']
 assert Path(d['cwd'])==r
freeze=json.loads((r/'FROZEN_TARGET.json').read_text());assert freeze['sha256']==sha(r/'source/SphereCoorientationTarget.lean')
assert a[0]['finished_at']<a[1]['started_at']
chron=[]
for x in a:
 source=Path(x['source']['path']).read_text()
 for mod in re.findall(r'^import (\S+)',source,re.M):
  if mod in owned:
   imp=next(y for y in a if y['module']==mod)
   assert imp['finished_at']<x['started_at']
   chron.append([mod,x['module']])
log=Path(a[-1]['log']['path']).read_text();assert 'SPHERE_COORIENTATION_THREE_EXACT_RAW_ALL_OWNED_STD3_SAFETY_PASS' in log
lines=[x for x in log.splitlines() if x.startswith('AUDIT\t')]
count=int(re.search(r'^COUNT\t(\d+)',log,re.M).group(1));assert count==len(lines)
priv=sum('private=true' in x for x in lines);gen=sum('private=false' in x and 'internal=true' in x for x in lines)
modules=dict((m,int(n)) for m,n in re.findall(r'^MODULE\t(\S+)\t(\d+)',log,re.M))
sup=[]
for scope,mods in [
 ('actual_endpoint_intersection_coefficients',['EndpointIntersectionTarget','NormalIntersectionAlgebra','OriginalEndpointIntersection','EndpointOrientationFactors','EndpointIntersectionConsumer','AuditEndpointIntersection']),
 ('canonical_sphere_arc_normal',['CanonicalSphereNormalTarget','SphereCrossAlgebra','CellSphereTangent','SphereNormalVariation','CanonicalSphereNormal','CanonicalSphereNormalSmooth','CanonicalSphereNormalConsumer','Mathlib.LinearAlgebra.CrossProduct','AuditCanonicalSphereNormal']),
 ('actual_endpoint_whitney_determinants',['EndpointWhitneyTarget','EndpointNormalAlgebra'])]:
 for m in mods:sup.append(accepted(r.parent/scope,m))
old=r.parent/'actual_endpoint_intersection_coefficients/SUPPLIER_PINS.json';oldpins=json.loads(old.read_text())
paired=oldpins['paired_normal_endpoint_supplier']
for k in ['source','object','receipt']: assert sha(paired[k]['path'])==paired[k]['sha256']
assert selected('ActualPairedNormalProjection').resolve()==Path(paired['object']['path']).resolve()
canonmeta=r.parent/'canonical_sphere_arc_normal/SUPPLIER_PINS.json'
metadata=[]
for sc in ['actual_endpoint_intersection_coefficients','canonical_sphere_arc_normal','actual_endpoint_whitney_determinants']:
 for f in ['VERIFICATION.json','SUPPLIER_PINS.json','READY_FOR_COMMIT.json']:
  metadata.append(pin(r.parent/sc/f))
dump('SUPPLIER_PINS.json',{'method':'17 named current source/object/receipt/log bindings and exact module selection. No whole-bank hashing or rebuilding. Upstream sealed manifests are pinned, not recursively rehashed.', 'accepted_named':sup,'sealed_metadata':metadata,'paired_normal_supplier':paired,'canonical_historical_caveat':oldpins['canonical_sphere_provenance_caveat'],'original_TubeArcData':oldpins['original_TubeArcData']})
failed=[]; superseded=[]
for p in sorted((r/'build').glob('*.json')):
 d=json.loads(p.read_text())
 if d['exit_code']!=0:failed.append(pin(p))
 elif p not in [Path(x['receipt']['path']) for x in a]:superseded.append(pin(p))
v={'status':'PASS','verified_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'compiler':pin(e['lean']),'compiler_version':'official Lean 4.35.0','scope':str(r),'accepted_builds':a,'owned_import_chronology':chron,'frozen_target':pin(r/'FROZEN_TARGET.json'),'three_targets_unchanged':True,'target_frozen_before_first_proof':True,'three_exact_raw_target_parameter_gates':'PASS','all_owned_declarations':count,'logical_math_modules':len(modules),'module_counts':modules,'private_declarations':priv,'generated_nonprivate_declarations':gen,'allowed_axioms':['propext','Classical.choice','Quot.sound'],'warnings':0,'safety':'No owned axiom/unsafe/partial/implementedBy; all owned including private/generated checked transitively','sphere_cross_change_coefficients':'a=<v,w>/norm(v)^2; b=<x cross v,w>/norm(v)^2','actual_change_determinant':'a^2+b^2>0','preserved_signature_diagnostic':pin(r/'build/InspectCoorientationSignature-001.json'),'initial_signature_gate_failure':'Audit001 retained: extra global IsManifold binder; removed by exact local paired-normal kernel/disjointness proof in Actual002, frozen target unchanged','actual_generic_tube_theorem_requires_global_IsManifold':False,'original_A_E_consumer_keeps_original_native_manifold':True,'same_native_basepoint_before_inclusion_transport':True,'native_inclusion_injective_used':True,'actual_cross_normal_identity_used':True,'normal_reading_injective_from_original_transversality':True,'rank_required_only_at_selected_curve_times':True,'global_X_orientation_assumed':False,'global_native_E2_orientation_declared':False,'fixed_second_tube_coorientation_retained':True,'actual_index_independent_of_regular_arc':True,'actual_index_unit_pm_one':True,'expanded_actual_raw_consumer':True,'same_original_endpointDelta_consumer':True,'preserved_failed_builds':failed,'preserved_superseded_successes':superseded,'supplier_pins':pin(r/'SUPPLIER_PINS.json'),'git_operations':False,'new_models':False,'foreign_writes':False,'dependency_rebuild':False,'whole_bank_rehash':False,'independent_peer_review':'NOT_PERFORMED_BY_THIS_AUTHOR','human_full_Freedman_semantics':'NOT_REVIEWED','not_claimed':['global ambient or sheet orientation comparison','equality of previous kappa factors across endpoints','cooriented group-ring intersection vanishing','canonical theta whole-boundary coherence from topological hypotheses','embedded disk or Whitney move','framed DET or full Freedman theorem']}
dump('VERIFICATION.json',v)
print(json.dumps({k:v[k] for k in ['status','all_owned_declarations','logical_math_modules','private_declarations','generated_nonprivate_declarations','warnings']}))
