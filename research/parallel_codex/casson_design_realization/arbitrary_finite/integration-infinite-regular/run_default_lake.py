"""Real default Lake build, without research paths or copied precompiled objects."""
from pathlib import Path
from datetime import datetime, timezone
import json, os, re, subprocess, sys, time

EV=Path(__file__).resolve().parent; ROOT=EV.parent.parents[3]
FORMAL=ROOT/'stable435/formal'
suffix=sys.argv[1] if len(sys.argv)>1 else 'initial'
assert re.fullmatch(r'[a-z0-9-]+',suffix)
assert json.loads((EV/'verification.json').read_text())['pass']
assert not (EV/('lake-build-'+suffix+'.json')).exists()
tool=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lake'
env=os.environ.copy()
for k in ['LEAN_PATH','LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(k,None)
env['PATH']=str(tool.parent)+':'+env.get('PATH','')
st=time.monotonic()
r=subprocess.run([str(tool),'build'],cwd=FORMAL,env=env,capture_output=True,text=True)
log=r.stdout+r.stderr;(EV/('lake-build-'+suffix+'.log')).write_text(log)
jobs=re.findall(r'Build completed successfully \((\d+) jobs\)',log)
v=dict(command=[str(tool),'build'],cwd=str(FORMAL),exit_code=r.returncode,
       seconds=time.monotonic()-st,recorded_utc=datetime.now(timezone.utc).isoformat(),
       research_LEAN_PATH=False,precompiled_research_objects_copied=False,
       module_system_advisory_count=log.count('which is designed for use with the module system'),
       warning_lines=sum('warning:' in x for x in log.splitlines()),
       sorry_warning_count=sum('warning:' in x and 'sorry' in x for x in log.splitlines()),
       error_lines=[x for x in log.splitlines() if 'error:' in x],
       successful_jobs=int(jobs[-1]) if jobs else None,
       log_bytes=len(log.encode()),pass_default_build=r.returncode==0)
(EV/('lake-build-'+suffix+'.json')).write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps(v,ensure_ascii=False),flush=True)
raise SystemExit(r.returncode)
