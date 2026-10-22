#!/usr/bin/env python3
"""Run bounded metadata verification and preserve every real failure."""
import pathlib,subprocess,sys,json,hashlib,datetime
root=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for module in ['verify_receipts.py','record_packet.py','check_packet.py']:
 script=root/'environment'/module;cmd=[sys.executable,str(script)]
 try:
  p=subprocess.run(cmd,cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=60)
  output=p.stdout;code=p.returncode
 except subprocess.TimeoutExpired as e:
  output=e.stdout or ''
  if isinstance(output,bytes):output=output.decode(errors='replace')
  output+='\nMETADATA_TIMEOUT_60_SECONDS\n';code=124
 print(output,end='')
 if code:
  ids=[int(p.stem.rsplit('-',1)[1]) for p in (root/'build').glob('METADATA_FAILURE-*.json')]
  stem=root/'build'/('METADATA_FAILURE-'+str(max(ids,default=0)+1).zfill(3))
  snap=stem.with_suffix('.source.py.txt');snap.write_bytes(script.read_bytes())
  log=stem.with_suffix('.log');log.write_text(output)
  d={'kind':'metadata_check_failure_not_compiler_receipt','check_command':cmd,'exit_code':code,'failed_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_snapshot':str(snap),'source_snapshot_sha256':sha(snap),'log_path':str(log),'log_sha256':sha(log)}
  stem.with_suffix('.json').write_text(json.dumps(d,indent=2)+'\n')
  print('Preserved metadata failure:',stem.with_suffix('.json'));sys.exit(code)
