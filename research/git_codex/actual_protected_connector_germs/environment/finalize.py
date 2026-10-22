#!/usr/bin/env python3
"""Generate final metadata, preserving any failed metadata-check attempt."""
import datetime,hashlib,json,pathlib,subprocess,sys
root=pathlib.Path(__file__).resolve().parent.parent
for module in ['record_packet.py','check_packet.py']:
    script=root/'environment'/module
    result=subprocess.run([sys.executable,str(script)],cwd=root,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=60)
    print(result.stdout,end='')
    if result.returncode:
        n=1
        while (root/'build'/f'METADATA_FAILURE-{n:03}.json').exists():n+=1
        stem=root/'build'/f'METADATA_FAILURE-{n:03}'
        snapshot=stem.with_suffix('.source.py.txt');snapshot.write_bytes(script.read_bytes())
        log=stem.with_suffix('.log');log.write_text(result.stdout)
        sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
        stem.with_suffix('.json').write_text(json.dumps({'kind':'metadata_check_failure_not_compiler_receipt','check_command':[sys.executable,str(script)],'exit_code':result.returncode,'recorded_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_snapshot':str(snapshot),'source_snapshot_sha256':sha(snapshot),'log_path':str(log),'log_sha256':sha(log)},indent=2)+'\n')
        raise SystemExit(result.returncode)
