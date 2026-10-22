#!/usr/bin/env python3
"""Bounded current-source/receipt gate; no supplier rebuild or whole-bank scan."""
from pathlib import Path
import hashlib, json, re, subprocess, datetime
ROOT = Path(__file__).resolve().parent
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
checks = []
def check(label, value):
    if not value: raise RuntimeError(label)
    checks.append(label)
envpath = ROOT / 'environment/environment.json'
env = json.loads(envpath.read_text())
version = subprocess.check_output([env['lean'], '--version'], text=True).strip()
check('official Lean 4.35.0', '4.35.0' in version and 'eb6cafb7290e8bd5' in version)
receipts = []
for rp in sorted((ROOT/'build').glob('*.json')):
    r = json.loads(rp.read_text()); tag = rp.stem
    check(tag+': source snapshot/before/after', r['source_sha256'] == r['source_sha256_after'] == r['source_snapshot_sha256'] == sha(r['source_snapshot']))
    check(tag+': log', sha(r['log_path']) == r['log_sha256'])
    check(tag+': environment', r['environment_sha256'] == r['environment_sha256_after'] == sha(r['environment_snapshot']))
    check(tag+': wrapper', r['wrapper_sha256'] == sha(ROOT/'environment/build.py'))
    check(tag+': command/executable', r['command'][0] == env['lean'] and r['cwd'] == str(ROOT) and r['command'][3] == '--root='+str(ROOT/'source'))
    check(tag+': no watchdog failure', r['watchdog_reason'] is None)
    receipts.append((rp,r))
current = []
for src in sorted((ROOT/'source').glob('*.lean')):
    hits = [(p,r) for p,r in receipts if r['module']==src.stem and r['exit_code']==0 and r['source_sha256']==sha(src)]
    check(src.name+': actual successful current source', bool(hits))
    rp,r = hits[-1]; log = Path(r['log_path']).read_text()
    check(src.name+': current object', sha(r['olean_path'])==r['olean_sha256'])
    check(src.name+': no diagnostics', ': warning:' not in log and ': error:' not in log)
    check(src.name+': no placeholder', re.search(r'\b(sorry|sorryAx|admit)\b',src.read_text()) is None)
    current.append({'module':src.stem,'source':str(src.relative_to(ROOT)),'source_sha256':sha(src),'object_sha256':r['olean_sha256'],'receipt':str(rp.relative_to(ROOT))})
freeze=json.loads((ROOT/'TARGET_FREEZE.json').read_text())
check('original target frozen before proof',sha(freeze['source'])==freeze['source_sha256']==sha(ROOT/freeze['snapshot']))
log=Path(next(r for p,r in receipts if p.stem=='AuditRoundExitGerm-001')['log_path']).read_text()
check('actual std3 safety pass','ROUND_EXIT_EXACT_RAW_STD3_SAFETY_PASS' in log)
check('actual honest scope marker','SOURCE_GERM_ONLY_NOT_FULL_EXITDATA_CLEARING' in log)
rows=[s.split('\t') for s in log.splitlines() if s.startswith('AUDIT\t')]
modules={m:int(n) for m,n in re.findall(r'^MODULE\t([^\t\n]+)\t(\d+)$',log,re.M)}
total=int(re.search(r'^ALL\t(\d+)$',log,re.M)[1])
check('all owned origins counted',set(modules)=={s.stem for s in (ROOT/'source').glob('*.lean')})
check('counts and uniqueness',sum(modules.values())==total==len(rows)==len({r[2] for r in rows}))
resolved=[]
for mod in ['RoundLensSourceTarget','OriginalMixedPositionTarget','CleanDiskExitArc']:
    obj=next(Path(p)/(mod+'.olean') for p in env['LEAN_PATH'].split(':') if (Path(p)/(mod+'.olean')).exists())
    src=obj.parent.parent/'source'/(mod+'.lean')
    if not src.exists(): src=obj.with_suffix('.lean')
    check('immediate supplier source exists:'+mod,src.exists())
    resolved.append({'module':mod,'object':str(obj),'object_sha256':sha(obj),'source':str(src),'source_sha256':sha(src),'status':'existing compiled supplier reused without rebuild'})
result={'schema':'freedman4d/round-exit-germ-evidence/v1','recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'status':'AUTHOR_VERIFIED_EXACT_SOURCE_GERM','lean_version':version,'current_modules':current,'owned_declarations_total':total,'owned_module_counts':modules,'checks_passed':len(checks),'checks':checks,'build_attempts':len(receipts),'failed_attempts_retained':[p.stem for p,r in receipts if r['exit_code']!=0],'immediate_suppliers':resolved,'original_target_source_sha256':freeze['source_sha256'],'transitive_axioms':['propext','Classical.choice','Quot.sound'],'scope_limits':['Exact original boundary trace only; arbitrary whole-disk alpha formula and original beta lower-edge equality are explicit composition premises.','No full ExitData, ambient sheet chart, local source diffeomorphism, clearing, embedded Whitney disk, DET, Casson, handle cancellation or full original theorem.','The extension z -> a(lowerExitTime z.re) records a boundary trace; no immersion/embedding property is claimed for that extension.','Existing supplier objects reused; no full-bank rebuild.'],'original_theorem_complete':False}
(ROOT/'VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'ALL':total,'modules':modules,'checks':len(checks),'failed_attempts_retained':result['failed_attempts_retained']}))
