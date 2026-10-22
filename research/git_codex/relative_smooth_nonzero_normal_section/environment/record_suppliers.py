#!/usr/bin/env python3
"""Bind the named normal-bundle machinery and finite cutoff, without rebuilds."""
import hashlib,json,pathlib
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
read=lambda p:json.loads(p.read_text())
env=read(root/'environment/environment.json');paths=[pathlib.Path(p) for p in env['LEAN_PATH'].split(':')]
cd=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_smooth_normal_frame_approximation')
ver=read(cd/'VERIFICATION.json');pins=read(cd/'SUPPLIER_PINS.json')
items=[d for d in ver['receipts'] if not d['module'].startswith('Audit')]
items+=pins['source_bound_named_suppliers']+[ver['exact_new_upstream_receipt']]
suppliers={}
def selected(module):
 rel=pathlib.Path(*module.split('.')).with_suffix('.olean')
 return next(p/rel for p in paths if (p/rel).is_file())
for item in items:
 module=item['module'];source=pathlib.Path(item['source']);obj=selected(module)
 assert sha(source)==item['source_sha256'] and sha(obj)==item['object_sha256']
 p=pathlib.Path(item['receipt']);d=read(p);assert d['exit_code']==0 and d['source_sha256']==sha(source)
 lp=pathlib.Path(item['log']);assert lp.is_file()
 suppliers[module]={'module':module,'source':str(source),'source_sha256':sha(source),'object':str(obj),'object_sha256':sha(obj),
  'matching_actual_success_receipts':[{'path':str(p),'sha256':sha(p),'format_has_object_hash':bool(d.get('olean_sha256') or d.get('object_sha256')),
   'format_has_log_hash':'log_sha256' in d,'format_has_snapshot':'source_snapshot' in d,'log_path':str(lp),'log_sha256_now':sha(lp)}]}
for item in pins['separately_pinned_inherited_APIs']:
 module=item['module'];source=pathlib.Path(item['source']);obj=selected(module)
 assert sha(source)==item['source_sha256'] and sha(obj)==item['object_sha256']
 suppliers[module]={'module':module,'source':str(source),'source_sha256':sha(source),'object':str(obj),'object_sha256':sha(obj),
  'matching_actual_success_receipts':[],'binding_limit':'Inherited source and selected object pinned separately; no actual source-bound build receipt asserted.'}
mathlib=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib')
module='Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection';source=mathlib/pathlib.Path(*module.split('.')).with_suffix('.lean');obj=selected(module)
suppliers[module]={'module':module,'source':str(source),'source_sha256':sha(source),'object':str(obj),'object_sha256':sha(obj),
 'matching_actual_success_receipts':[],'binding_limit':'Inherited Mathlib source and selected object pinned separately; no rebuild or historical source/object receipt claimed.'}
module='NativeLocalRateCutoff';source=root.parent/'native_local_rate_normalization/source/NativeLocalRateCutoff.lean';obj=selected(module)
matches=[]
for p in sorted((source.parent.parent/'build').glob(module+'-*.json')):
 d=read(p)
 if d.get('exit_code')==0 and d.get('source_sha256')==sha(source) and d.get('olean_sha256')==sha(obj):
  lp=pathlib.Path(d['log_path']);matches.append({'path':str(p),'sha256':sha(p),'format_has_object_hash':True,
   'format_has_log_hash':True,'format_has_snapshot':True,'log_path':str(lp),'log_sha256_now':sha(lp)})
assert matches
suppliers[module]={'module':module,'source':str(source),'source_sha256':sha(source),'object':str(obj),'object_sha256':sha(obj),'matching_actual_success_receipts':matches}
out={'kind':'named_source_and_selected_object_bindings','suppliers':list(suppliers.values()),
 'schema_note':'Actual successful supplier receipts retained where available. Four inherited Mathlib/DG APIs are pinned separately by current source/object hashes; no missing historical build proof is invented.',
 'inherited_evidence':[{'path':str(cd/n),'sha256':sha(cd/n)} for n in ['VERIFICATION.json','SUPPLIER_PINS.json','HANDOFF.md']],
 'current_packet_policy':'No unchanged supplier rebuild or new namespace overlay; CD/C3/C4 named machinery reused read-only.',
 'prior_host_commit_user_reported':'652317923ce0fdd9201edc5732c5ecd84c507668','commit_sha':None}
(root/'environment/supplier_bindings.json').write_text(json.dumps(out,indent=2)+'\n')
print('Bound named suppliers:',len(out['suppliers']))
