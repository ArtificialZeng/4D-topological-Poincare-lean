#!/usr/bin/env python3
"""Bounded, immutable receipts for continuation metadata checks, including failures."""
import datetime,hashlib,json,pathlib,re,subprocess,sys,time
root=pathlib.Path(__file__).resolve().parent.parent
if len(sys.argv)!=2 or sys.argv[1] not in ['verify_continuation','record_continuation','check_continuation']:raise SystemExit('Named continuation checks only')
name=sys.argv[1];script=root/'environment'/(name+'.py')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
ids=[int(p.stem.rsplit('-',1)[1]) for p in (root/'build').glob('CONTINUATION_METADATA-'+name+'-*.json')]
stem=root/'build'/('CONTINUATION_METADATA-'+name+'-'+str(max(ids,default=0)+1).zfill(3))
snapshot=stem.with_suffix('.py.txt');snapshot.write_bytes(script.read_bytes())
start=time.time();cmd=[sys.executable,str(script)];timed=False
try:
 p=subprocess.run(cmd,cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=60);code=p.returncode;output=p.stdout
except subprocess.TimeoutExpired as e:
 code=124;timed=True;output=e.stdout or '';output=output.decode() if isinstance(output,bytes) else output;output+='\nMETADATA_TIMEOUT_60_SECONDS\n'
log=stem.with_suffix('.log');log.write_text(output)
d={'check_command':cmd,'started_at':datetime.datetime.fromtimestamp(start,datetime.timezone.utc).isoformat(),'finished_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'exit_code':code,'timed_out':timed,'source_snapshot':str(snapshot),'source_snapshot_sha256':sha(snapshot),'log_path':str(log),'log_sha256':sha(log)}
stem.with_suffix('.json').write_text(json.dumps(d,indent=2)+'\n')
print(output,end='');print('metadata_exit_code='+str(code)+' receipt='+str(stem.with_suffix('.json')));sys.exit(code)
