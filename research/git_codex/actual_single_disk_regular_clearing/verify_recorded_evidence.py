#!/usr/bin/env python3
"""Bounded checks for the new scope only; no old-bank rebuild or scan."""
from pathlib import Path
import hashlib, json, re, subprocess, datetime
ROOT = Path(__file__).resolve().parent
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
checks = []
def check(label, value):
    if not value: raise RuntimeError(label)
    checks.append(label)
env = json.loads((ROOT/'environment/environment.json').read_text())
version = subprocess.check_output([env['lean'],'--version'],text=True).strip()
check('official Lean 4.35.0','4.35.0' in version and 'eb6cafb7290e8bd5' in version)
receipts=[]
for rp in sorted((ROOT/'build').glob('*.json')):
    r=json.loads(rp.read_text()); tag=rp.stem
    check(tag+': exact source snapshot/before/after',r['source_sha256']==r['source_sha256_after']==r['source_snapshot_sha256']==sha(r['source_snapshot']))
    check(tag+': actual log',sha(r['log_path'])==r['log_sha256'])
    check(tag+': actual environment',r['environment_sha256']==r['environment_sha256_after']==sha(r['environment_snapshot']))
    check(tag+': unchanged wrapper',r['wrapper_sha256']==sha(ROOT/'environment/build.py'))
    check(tag+': official command',r['command'][0]==env['lean'] and r['cwd']==str(ROOT) and r['command'][3]=='--root='+str(ROOT/'source'))
    check(tag+': no watchdog failure',r['watchdog_reason'] is None)
    receipts.append((rp,r))
current=[]
for src in sorted((ROOT/'source').glob('*.lean')):
    hits=[(p,r) for p,r in receipts if r['module']==src.stem and r['exit_code']==0 and r['source_sha256']==sha(src)]
    check(src.name+': current source actually compiled',bool(hits))
    rp,r=hits[-1]; log=Path(r['log_path']).read_text()
    check(src.name+': current exact object',sha(r['olean_path'])==r['olean_sha256'])
    check(src.name+': no current errors',': error:' not in log)
    warnings=re.findall(r'^.*: warning: (.*)$',log,re.M)
    check(src.name+': diagnostics limited to frozen metric binder',not warnings or (src.stem=='SingleDiskClearingTarget' and len(warnings)==1 and 'not explicitly referenced' in warnings[0]))
    check(src.name+': no source placeholders',re.search(r'\b(sorry|sorryAx|admit)\b',src.read_text()) is None)
    current.append({'module':src.stem,'source':str(src.relative_to(ROOT)),'source_sha256':sha(src),'object_sha256':r['olean_sha256'],'receipt':str(rp.relative_to(ROOT)),'warnings':warnings})
freeze=json.loads((ROOT/'TARGET_FREEZE.json').read_text())
check('exact inherited frozen target',sha(ROOT/'source/SingleDiskClearingTarget.lean')==freeze['source_sha256'])
target_receipt=json.loads((ROOT/'build/SingleDiskClearingTarget-002.json').read_text())
check('frozen target actually compiled before proof',target_receipt['exit_code']==0 and target_receipt['source_sha256']==freeze['source_sha256'])
check('exact frozen target snapshot',sha(ROOT/freeze['snapshot'])==freeze['source_sha256'])
audit=next(r for p,r in receipts if r['module']=='AuditSingleDiskClearing' and r['exit_code']==0 and r['source_sha256']==sha(ROOT/'source/AuditSingleDiskClearing.lean'))
log=Path(audit['log_path']).read_text()
check('actual std3 safety pass','SINGLE_DISK_CLEARING_EXACT_RAW_STD3_SAFETY_PASS' in log)
check('actual scope gate','GENUINE_BOUNDARYLESS_AMBIENT_NOT_EMBEDDING_OR_DET' in log)
rows=[s.split('\t') for s in log.splitlines() if s.startswith('AUDIT\t')]
modules={m:int(n) for m,n in re.findall(r'^MODULE\t([^\t\n]+)\t(\d+)$',log,re.M)}
total=int(re.search(r'^ALL\t(\d+)$',log,re.M)[1])
check('all owned module origins considered',set(modules)=={s.stem for s in (ROOT/'source').glob('*.lean')})
check('all declaration counts and uniqueness',sum(modules.values())==total==len(rows)==len({r[2] for r in rows}))
resolved=[]
for mod in ['NoncompactFiniteRegularClearing']:
    obj=next(Path(p)/(mod+'.olean') for p in env['LEAN_PATH'].split(':') if (Path(p)/(mod+'.olean')).exists())
    src=obj.parent.parent/'source'/(mod+'.lean')
    if not src.exists(): src=obj.with_suffix('.lean')
    if not src.exists(): src=obj.parent.parent/(mod+'.lean')
    check('direct supplier source exists: '+mod,src.exists())
    resolved.append({'module':mod,'object':str(obj),'object_sha256':sha(obj),'source':str(src),'source_sha256':sha(src),'status':'existing supplier reused; no dependency rebuild'})
supplier=resolved[0]
oldfreeze=json.loads((Path(supplier['source']).parent/'source-freeze-noncompact.json').read_text())
check('direct old supplier source equals its historical freeze',supplier['source_sha256']==oldfreeze['sources']['research/manifold_arc_realization/NoncompactFiniteRegularClearing.lean'])
result={'schema':'freedman4d/single-disk-clearing-evidence/v1','recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'AUTHOR_VERIFIED_SINGLE_DISK_REGULAR_CLEARING','lean_version':version,'current_modules':current,'owned_declarations_total':total,'owned_module_counts':modules,'checks_passed':len(checks),'checks':checks,'build_attempts':len(receipts),'failed_attempts_retained':[p.stem for p,r in receipts if r['exit_code']!=0],'direct_suppliers':resolved,'frozen_target':freeze,'transitive_axioms':['propext','Classical.choice','Quot.sound'],'ambient_boundaryless':'Explicit original assumption on genuine working model J; no instance for JFour constructed or assumed as a fact','singleton_index':'Unit','extra_initial_regularity_inputs':False,'scope_limits':['A real singleton specialization of the existing noncompact finite-family regular clearing theorem under its original ambient and disk hypotheses.','Position supplies initial sheet smoothness, immersion and properness; Unit proves empty otherDisks and vacuous cross-disk conditions.','Output includes g Position, disjointness from the open disk image, relative homotopy, pointwise P fixing, exact BoundaryAgreement and RegularStep.','The concrete original boundaryless working region and transport into it are separate supplied constructions.','No claim that g is embedded, no DET, infinite Casson, handle cancellation or full original theorem.','The existing old supplier object is reused without rebuilding the bank.'],'original_theorem_complete':False}
result['deliverable_paths'] = sorted(str(p.relative_to(ROOT)) for p in ROOT.rglob('*') if p.is_file() and 'objects' not in p.relative_to(ROOT).parts and '__pycache__' not in p.parts)
(ROOT/'VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'ALL':total,'modules':modules,'checks':len(checks),'failed_attempts_retained':result['failed_attempts_retained']}))
