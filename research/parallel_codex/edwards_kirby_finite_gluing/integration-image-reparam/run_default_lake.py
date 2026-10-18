"""Real default Lake; classify already accepted warning replays before gating."""
from common import *
from collections import Counter
import os,subprocess,time
assert EV.resolve()==INTENDED.resolve()
fresh=load(EV/'fresh-verification.json')
assert fresh['pass'] and not fresh['staged_only']
assert not (EV/'default-lake-build.json').exists()
assert all(peer_record(n)==r['peer_review'] for n,r in zip(NAMES,load(EV/'promotion.json')['sources']))
assert all(sha(p)==h for p,h in load(EV/'fresh-hashes-before.json').items())
baseline=load(PREV/'default-lake-build.json')
assert baseline['pass'] and load(PREV/'integration-verification.json')['default_lake']==baseline
assert sha(PREV/'integration-verification.json')==load(PREV/'root-acceptance.json')['integration_verification_sha256']
priorlog=(PREV/'default-lake-build.log').read_text()
assert hashlib.sha256(priorlog.encode()).hexdigest()==baseline['log_sha256']
basewarnings=[line for line in priorlog.splitlines() if 'warning:' in line]
basesource=[line for line in basewarnings if 'which is designed for use with the module system' not in line]
assert len(basesource)==19
basecanonical=[line for line in basesource if line.startswith('warning: Poincare4D/')]
basereference=[line for line in basesource if line.startswith('warning: DifferentialGeometry/')]
assert len(basecanonical)==1 and len(basereference)==18
env=os.environ.copy()
for key in ['LEAN_PATH','LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(key,None)
env['PATH']=str(TOOL.parent)+':'+env.get('PATH','')
command=[str(TOOL.with_name('lake')),'build'];start=time.monotonic()
run=subprocess.run(command,cwd=FORMAL,env=env,capture_output=True,text=True)
log=run.stdout+run.stderr;(EV/'default-lake-build.log').write_text(log)
warnings=[line for line in log.splitlines() if 'warning:' in line]
sourcewarnings=[line for line in warnings if 'which is designed for use with the module system' not in line]
unknown=list((Counter(sourcewarnings)-Counter(basesource)).elements())
canonical=[line for line in sourcewarnings if line.startswith('warning: Poincare4D/')]
reference=[line for line in sourcewarnings if line.startswith('warning: DifferentialGeometry/')]
jobs=re.findall(r'Build completed successfully \((\d+) jobs\)',log)
sorry=sum('sorry' in line for line in warnings);errors=[line for line in log.splitlines() if 'error:' in line]
valid=run.returncode==0 and not unknown and not sorry and not errors and Counter(sourcewarnings)==Counter(basesource)
receipt=dict(pass_=valid,recorded_utc=utc(),command=command,cwd=str(FORMAL),exit_code=run.returncode,seconds=time.monotonic()-start,successful_jobs=int(jobs[-1]) if jobs else None,research_LEAN_PATH=False,precompiled_research_objects_copied=False,log_bytes=len(log.encode()),log_sha256=sha(EV/'default-lake-build.log'),warning_lines=len(warnings),module_system_advisory_count=log.count('which is designed for use with the module system'),source_warning_lines=sourcewarnings,new_source_warning_count=len(unknown),unknown_source_warning_lines=unknown,inherited_canonical_source_warning_count=len(canonical),inherited_reference_warning_count=len(reference),all_source_warnings_inherited_from_accepted_baseline=Counter(sourcewarnings)==Counter(basesource),prior_build_log=str(PREV/'default-lake-build.log'),prior_build_log_sha256=sha(PREV/'default-lake-build.log'),sorry_warning_count=sorry,error_lines=errors,whole_build_zero_diagnostics=not log)
receipt['pass']=receipt.pop('pass_');save('default-lake-build.json',receipt)
assert valid,receipt
assert all(sha(p)==h for p,h in load(EV/'old777-native-object-hashes.json').items())
assert all(sha(ROOT/p)==h for p,h in load(EV/'old777-canonical-source-hashes.json').items())
progress('actual_default_lake_passed',status='verifying',canonical_writes_performed=True,lake_jobs=receipt['successful_jobs'],new_source_warning_count=0,inherited_canonical_source_warning_count=len(canonical),inherited_reference_warning_count=len(reference),module_system_advisories=receipt['module_system_advisory_count'])
print('ACTUAL DEFAULT LAKE PASS',receipt['successful_jobs'],'jobs;',len(canonical),'inherited canonical warning,',len(reference),'inherited reference warnings,',receipt['module_system_advisory_count'],'module advisories',flush=True)
