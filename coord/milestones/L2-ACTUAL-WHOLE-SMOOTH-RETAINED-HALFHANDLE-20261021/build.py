import pathlib,json,os,subprocess,hashlib,datetime,time
p=pathlib.Path(__file__).resolve().parent;cfg=json.loads((p/'environment.json').read_text());env=dict(os.environ);env['LEAN_PATH']=cfg['LEAN_PATH'];results=[]
for name in ['ActualSmoothRetainedHalfhandle','MilestoneGate']:
 src=p/'source'/(name+'.lean');log=p/'build'/(name+'.log');before=hashlib.sha256(src.read_bytes()).hexdigest();cmd=[cfg['lean'],'--root='+str(p/'source'),str(src),'-o',str(p/'objects'/(name+'.olean'))];t=time.time()
 with log.open('w') as out:r=subprocess.run(cmd,cwd=p,env=env,stdout=out,stderr=subprocess.STDOUT)
 receipt={'module':name,'command':cmd,'cwd':str(p),'exit_code':r.returncode,'source_sha256':before,'source_sha256_after':hashlib.sha256(src.read_bytes()).hexdigest(),'log_path':str(log),'log_sha256':hashlib.sha256(log.read_bytes()).hexdigest(),'seconds':time.time()-t,'finished_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'fresh_target_source':True,'dependencies_rebuilt':False}
 (p/'build'/(name+'.json')).write_text(json.dumps(receipt,indent=2)+'\n');results.append(receipt);print(json.dumps({'module':name,'exit_code':r.returncode,'seconds':receipt['seconds']}),flush=True)
 if r.returncode:raise SystemExit(r.returncode)
(p/'build/combined-receipt.json').write_text(json.dumps({'status':'PASS','fresh_target_source':True,'dependencies_rebuilt':False,'runs':results,'original_theorem_complete':False},indent=2)+'\n')
