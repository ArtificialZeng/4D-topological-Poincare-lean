from pathlib import Path
import json,os,subprocess,time,hashlib
p=Path(__file__).resolve().parent
e=json.loads((p/'environment.json').read_text())
a=p.parent/'actual_stage_hole_globalization'
files=[a/n for n in ['PrefixLedger.lean','ActualHistoryGrouping.lean','ActualPunctureSmoothing.lean']]
digest=lambda q:hashlib.sha256(q.read_bytes()).hexdigest()
before={str(q):digest(q) for q in files}
source=p/'MilestoneAudit.lean'
cmd=[e['lean'],'--root='+str(p),str(source),'-o',str(p/'objects'/'MilestoneAudit.olean')]
t=time.monotonic()
r=subprocess.run(cmd,cwd=p,env=dict(os.environ,LEAN_PATH=e['LEAN_PATH']),capture_output=True,text=True)
seconds=time.monotonic()-t
after={str(q):digest(q) for q in files}
stem=p/'evidence'/str(time.time_ns())
stem.with_suffix('.txt').write_text(r.stdout+r.stderr)
stem.with_suffix('.json').write_text(json.dumps({'command':cmd,'exit_code':r.returncode,'seconds':seconds,'source_sha256':digest(source),'producer_source_before':before,'producer_source_after':after,'producer_sources_unchanged_during_audit':before==after,'environment':'environment.json','dependency_producers_rebuilt':False},indent=2)+'\n')
print(r.stdout+r.stderr)
print(stem.with_suffix('.json'))
raise SystemExit(r.returncode)
