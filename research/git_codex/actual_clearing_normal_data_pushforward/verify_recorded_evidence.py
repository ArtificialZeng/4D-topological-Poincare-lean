#!/usr/bin/env python3
"""Verify this scope's actual build records; do not rebuild old dependencies."""
from pathlib import Path
import hashlib,json,re,datetime,subprocess
ROOT=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
checks=[]
def check(s,v):
 if not v: raise RuntimeError(s)
 checks.append(s)
env=json.loads((ROOT/'environment/environment.json').read_text())
version=subprocess.check_output([env['lean'],'--version'],text=True).strip()
check('official pinned Lean435','4.35.0' in version and 'eb6cafb729' in version)
receipts=[]
for p in sorted((ROOT/'build').glob('*.json')):
 r=json.loads(p.read_text()); tag=p.stem
 check(tag+' source snapshot',r['source_sha256']==r['source_sha256_after']==sha(r['source_snapshot']))
 check(tag+' log',r['log_sha256']==sha(r['log_path']))
 check(tag+' environment',r['environment_sha256']==r['environment_sha256_after']==sha(r['environment_snapshot']))
 check(tag+' compiler',r['command'][0]==env['lean'])
 receipts.append((p,r))
current=[]
for s in sorted((ROOT/'source').glob('*.lean')):
 hits=[(p,r) for p,r in receipts if r['module']==s.stem and r['exit_code']==0 and r['source_sha256']==sha(s)]
 check(s.name+' actual successful build',bool(hits))
 p,r=hits[-1];log=Path(r['log_path']).read_text()
 check(s.name+' actual current object',r['olean_sha256']==sha(r['olean_path']))
 check(s.name+' final zero diagnostics',': error:' not in log and ': warning:' not in log)
 check(s.name+' no placeholders',re.search(r'\b(sorry|admit|sorryAx)\b',s.read_text()) is None)
 current.append({'module':s.stem,'source_sha256':sha(s),'object_sha256':r['olean_sha256'],'receipt':str(p.relative_to(ROOT))})
f=json.loads((ROOT/'TARGET_FREEZE.json').read_text());t=ROOT/f['source'];r=json.loads((ROOT/f['receipt']).read_text())
check('target freeze unchanged',f['sha256']==sha(t)==r['source_sha256'] and r['exit_code']==0)
check('target predates core',r['finished_at']<next(r for p,r in receipts if r['module']=='NormalDataPushforwardCore')['started_at'])
a=[(p,r) for p,r in receipts if r['module']=='AuditNormalClearing' and r['exit_code']==0][-1]
log=Path(a[1]['log_path']).read_text()
check('exact types and std3 safety gate','ACTUAL_CLEARING_NORMAL_DATA_PUSHFORWARD_EXACT_RAW_STD3_SAFETY_PASS' in log)
rows=[s.split('\t') for s in log.splitlines() if s.startswith('AUDIT\t')]
counts={m:int(n) for m,n in re.findall(r'^MODULE\t([^\t\n]+)\t(\d+)$',log,re.M)}
mat=re.search(r'^ALL\t(\d+)\tPRIVATE\t(\d+)\tGENERATED\t(\d+)',log,re.M)
total,private,generated=map(int,mat.groups())
check('all owned declarations counted',total==len(rows)==len({r[2] for r in rows})==sum(counts.values()))
check('all source modules in gate',set(counts)|{'AuditNormalClearing'}=={s.stem for s in (ROOT/'source').glob('*.lean')})
imports=set()
for s in (ROOT/'source').glob('*.lean'):
 imports.update(re.findall(r'^import ([\w.]+)$',s.read_text(),re.M))
suppliers=[]
for mod in sorted(imports-{'Lean'}-{s.stem for s in (ROOT/'source').glob('*.lean')}):
 obj=next(Path(p)/Path(mod.replace('.','/')+'.olean') for p in env['LEAN_PATH'].split(':') if (Path(p)/Path(mod.replace('.','/')+'.olean')).exists())
 candidates=[obj.parent.parent/'source'/(mod+'.lean'),obj.with_suffix('.lean'),obj.parent.parent/(mod+'.lean')]
 candidates.append(Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib') / (mod.replace('.', '/')+'.lean'))
 src=next((p for p in candidates if p.exists()),None)
 check('direct supplier source located '+mod,src is not None)
 suppliers.append({'module':mod,'source':str(src),'source_sha256':sha(src),'object':str(obj),'object_sha256':sha(obj),'status':'existing direct dependency reused; no old bank rebuild'})
d={'status':'AUTHOR_VERIFIED_ACTUAL_CLEARING_NORMAL_DATA_PUSHFORWARD','recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'lean_version':version,'current_modules':current,'all_owned':total,'private':private,'generated':generated,'std3_safety':True,'exact_frozen_raw_types_checked':True,'final_warnings':0,'checks':checks,'build_attempts':len(receipts),'failed_attempts_retained':[p.stem for p,r in receipts if r['exit_code']!=0],'direct_suppliers':suppliers,'scope_limits':['Same original native ambient X, original sphere source and chosen actual Bnew/alpha.','Initial prepared Position is internally produced from the unchanged original geometric hypotheses.','Finite chart working region constructed, no global SecondCountable X or Boundaryless JFour input.','Same g simultaneously carries finite actual double-point data, disk interior disjointness, relative homotopy, BoundaryAgreement and proper RegularStep.','RichBoundaryGeometry and ProtectedGenericDisk remain genuine explicit original inputs.','No embeddedness of new g, no ambient isotopy, no DET, no infinite Casson or same-W product.'],'independent_semantic_review':'pending','original_theorem_complete':False}
(ROOT/'VERIFICATION.json').write_text(json.dumps(d,indent=2)+'\n')
print(json.dumps({'status':d['status'],'ALL':total,'private':private,'generated':generated,'checks':len(checks),'failures_retained':d['failed_attempts_retained']}))
