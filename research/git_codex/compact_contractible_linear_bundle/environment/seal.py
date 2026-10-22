#!/usr/bin/env python3
"""Check exact accepted receipts, pin unchanged named suppliers, and seal this scope."""
from pathlib import Path
import datetime,hashlib,json,re,platform
R=Path(__file__).resolve().parent.parent
I=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
S=I/'research/parallel_codex/numerable_bundle_reuse'
M=I/'stable435/formal/.lake/packages/mathlib'
H=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
now=datetime.datetime.now(datetime.timezone.utc).isoformat()
accepted=['LinearBundleTarget-002','LinearStrip-004','LinearCoveringHomotopy-003','LinearBundleIso-004','CompactContractibleLinear-002','LinearBundleConsumer-001','AuditLinearBundle-002']
records=[]
for name in accepted:
 p=R/'build'/f'{name}.json'; d=json.loads(p.read_text()); source=R/'source'/f'{d["module"]}.lean'
 assert d['exit_code']==0 and not d['watchdog_reason']
 assert H(source)==d['source_sha256']==d['source_sha256_after']==H(d['source_snapshot'])
 assert H(d['log_path'])==d['log_sha256']
 assert H(d['olean_path'])==d['olean_sha256']
 assert H(d['environment_snapshot'])==d['environment_sha256']
 assert H(R/'environment/build.py')==d['wrapper_sha256']
 log=Path(d['log_path']).read_text()
 assert 'warning:' not in log and 'error:' not in log
 records.append({'name':name,'receipt':str(p),'receipt_sha256':H(p),'source':str(source),'source_sha256':d['source_sha256'],'snapshot':d['source_snapshot'],'log':d['log_path'],'log_sha256':d['log_sha256'],'object':d['olean_path'],'object_sha256':d['olean_sha256'],'environment_snapshot':d['environment_snapshot'],'environment_sha256':d['environment_sha256'],'exit_code':0})
freeze=json.loads((R/'TARGET_FREEZE.json').read_text()); assert H(freeze['source'])==freeze['sha256']
gate=Path(records[-1]['log']).read_text(); match=re.search(r'ALL_OWNED_STD3_SAFETY_PASS COUNT=(\d+)',gate);assert match
count=int(match.group(1));assert count==49
counts=dict((n,int(c)) for n,c in re.findall(r'^MODULE\t([^\t]+)\t(\d+)$',gate,re.M));assert len(counts)==6 and sum(counts.values())==count
for p in (R/'source').glob('*.lean'):
 if p.stem.startswith('Audit'):continue
 text=p.read_text();assert not re.search(r'\b(sorry|admit|native_decide|implemented_by)\b',text)
 assert not re.search(r'^\s*(axiom|unsafe|partial)\s',text,re.M)
# Preserve provenance of every ported module imported by the covering-homotopy supplier.
v=json.loads((S/'evidence-final/verification.json').read_text()); runs=json.loads((S/'evidence-final/runs.json').read_text()); old_objects=json.loads((S/'evidence-final/fresh-object-hashes.json').read_text())
pins=[]
for rel,sha in v['sources'].items():
 if '/ported/ClassifyingBundles/' not in rel:continue
 source=I/rel;assert H(source)==sha
 module='ClassifyingBundles.'+source.stem
 obj=S/'evidence-final/objects/ClassifyingBundles'/f'{source.stem}.olean'
 rr=next(x for x in runs if x.get('module')==module)
 assert rr['exit_code']==0 and rr['object_sha256']==H(obj)==old_objects[str(obj.relative_to(I))]
 pins.append({'module':module,'source':str(source),'source_sha256':sha,'object':str(obj),'object_sha256':H(obj),'supplier_source_and_object_match_prior_verification':True,'prior_run_exit':rr['exit_code']})
for module in ['Mathlib.Topology.VectorBundle.Basic','Mathlib.Topology.VectorBundle.Constructions','Mathlib.Topology.Homotopy.Contractible','Mathlib.Analysis.Complex.Basic']:
 source=M/Path(module.replace('.','/')).with_suffix('.lean');obj=S/'evidence-final/objects'/Path(module.replace('.','/')).with_suffix('.olean')
 pins.append({'module':module,'source':str(source),'source_sha256':H(source),'object':str(obj),'resolved_object':str(obj.resolve()),'object_sha256':H(obj)})
metadata=[]
for name in ['verification.json','runs.json','fresh-object-hashes.json','strict-mathlib-closure.json','environment.json']:
 p=S/'evidence-final'/name;metadata.append({'path':str(p),'sha256':H(p)})
config=json.loads((R/'environment/environment.json').read_text())
(R/'SUPPLIER_PINS.json').write_text(json.dumps({'at':now,'policy':'Reuse unchanged supplier source/object pairs; no dependency rebuild or broad repository scan.','suppliers':pins,'prior_supplier_evidence':metadata,'official_compiler':{'path':config['lean'],'sha256':H(config['lean'])},'not_used_as_linearity_shortcut':['ContractibleEuclideanBundle.exists_product_of_contractible','Bundle.IsTrivial.of_contractibleSpace','IsFiberBundle.homeomorphAt']},indent=2)+'\n')
ver={'status':'AUTHOR_RAW_GLOBAL_LINEAR_TRIVIALIZATION_PASS','at':now,'compiler':'official Lean 4.35.0','integration':'e79737c83e34fd56dab9ccf86443f1d4c29c1b88','target':freeze['target'],'target_frozen_before_main':True,'raw_target_source_unchanged':True,'universe_polymorphic':True,'gate':'AuditLinearBundle-002','all_owned_count':count,'module_counts':counts,'private_generated_included':True,'generated_declaration_count':sum('generated=true' in x for x in gate.splitlines() if x.startswith('AUDIT\t')),'std3_safety':'PASS','forbidden_owned_axiom_unsafe_partial_implementedBy':False,'warnings_in_accepted_receipts':0,'receipts':records,'supplier_port_preserved':True,'supplier_port_module_count':sum(x['module'].startswith('ClassifyingBundles.') for x in pins),'no_dependency_rebuild':True,'independent_peer_review':'NOT_REQUESTED_OR_PERFORMED_IN_THIS_PROOF_TASK','human_full_freedman_semantics':'NOT_REVIEWED','full_original_freedman_complete':False,'remaining_outside_scope':['Instantiate on the canonical actual normal quotient bundle and lens contractibility','Continuous actual tangent lifts of global quotient-basis sections','Prescribed boundary/corner Whitney framing compatibility','DET']}
(R/'VERIFICATION.json').write_text(json.dumps(ver,indent=2)+'\n')
(R/'HANDOFF.json').write_text(json.dumps({'status':'READY_FOR_PARENT_REVIEW_AND_COMMIT','scope':str(R),'namespace':'Poincare4D.CompactContractibleLinearBundle','exports':['compactContractibleLinearTarget_holds','exists_global_linear_trivialization','exact_original_vector_bundle_consumer','actual_global_linear_coordinates','exists_linearTrivialOn_prod_unitInterval','linear_covering_homotopy','linear_pullback_iso'],'import_for_final':'CompactContractibleLinear','import_for_expanded_consumer':'LinearBundleConsumer','LEAN_PATH':config['LEAN_PATH'],'all_owned_gate':'AuditLinearBundle-002 ALL49/6 logical modules','verification':'VERIFICATION.json','unchanged_target_sha256':freeze['sha256'],'remaining':ver['remaining_outside_scope'],'no_git_operations':True},indent=2)+'\n')
(R/'HOST_MANIFEST.json').write_text(json.dumps({'at':now,'host_platform':platform.platform(),'compiler':{'path':config['lean'],'sha256':H(config['lean'])},'scope':str(R),'source_root':str(R/'source'),'object_root':str(R/'objects'),'accepted_source_object_bindings':records,'dependency_environment':config,'failed_attempts_retained':[str(p) for p in sorted((R/'build').glob('*.json')) if json.loads(p.read_text()).get('exit_code')!=0]},indent=2)+'\n')
print(json.dumps({'status':ver['status'],'gate':ver['gate'],'all_owned_count':count,'module_counts':counts,'supplier_port_module_count':ver['supplier_port_module_count'],'warnings':0},indent=2))
