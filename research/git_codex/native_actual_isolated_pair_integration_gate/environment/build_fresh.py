from pathlib import Path
import datetime,hashlib,json,os,subprocess,sys,time
r=Path(__file__).resolve().parent.parent
cfg=json.loads((r/'environment/environment.json').read_text())
manifest=json.loads((r/'evidence/SCOPED_SOURCES.json').read_text())
bound=json.loads((r/'evidence/INHERITED_BOUNDARY.json').read_text())
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
env=dict(os.environ);env['LEAN_PATH']=cfg['LEAN_PATH']
for k in ['LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(k,None)
start=time.time();deadline=start+1200
modules=sys.argv[1:] or cfg['compile_order']
completed=[]
def resolved(m):
 rel=Path(*m.split('.')).with_suffix('.olean')
 return next((Path(p)/rel for p in cfg['LEAN_PATH'].split(':') if (Path(p)/rel).is_file()),None)
for module in modules:
 source=r/'source'/(module+'.lean')
 assert source.is_file(),module
 if module in manifest:
  pin=manifest[module]['source_sha256']
  assert h(source)==pin,(module,'STAGED SOURCE CHANGED')
  assert h(Path(manifest[module]['origin']))==pin,(module,'ORIGIN SOURCE CHANGED')
  for dep in manifest[module]['imports']:
   if dep in manifest:
    assert resolved(dep)==r/'objects'/(dep+'.olean'),(module,dep,'NOT FRESH')
 number=len(list((r/'build').glob(module+'-*.json')))+1
 stem=r/'build'/(module+'-'+str(number).zfill(3))
 command=[cfg['lean'],'-DautoImplicit=false','-DmaxHeartbeats=8000000',
  '--root='+str(r/'source'),str(source),'-o',str(r/'objects'/(module+'.olean'))]
 before=h(source);t=time.time();remaining=deadline-t
 assert remaining>15,('BOUNDED GROUP DEADLINE',module)
 timeout=min(240,remaining)
 try:
  p=subprocess.run(command,cwd=r,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=timeout)
  output=p.stdout;code=p.returncode;timed_out=False
 except subprocess.TimeoutExpired as exc:
  output=exc.stdout or ''
  if isinstance(output,bytes):output=output.decode(errors='replace')
  code=124;timed_out=True
 stem.with_suffix('.log').write_text(output)
 rec={'module':module,'command':command,'cwd':str(r),'fresh_source':True,
  'started_at':datetime.datetime.fromtimestamp(t,datetime.timezone.utc).isoformat(),
  'finished_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'elapsed_seconds':time.time()-t,
  'exit_code':code,'timed_out':timed_out,'source_sha256':before,'source_sha256_after':h(source),
  'log_path':str(stem.with_suffix('.log')),'log_sha256':h(stem.with_suffix('.log')),
  'environment':str(r/'environment/environment.json'),'environment_sha256':h(r/'environment/environment.json'),
  'owned_import_resolution':{d:str(resolved(d)) for d in manifest.get(module,{}).get('imports',[]) if d in manifest}}
 if code==0:
  obj=r/'objects'/(module+'.olean');rec['olean_path']=str(obj);rec['olean_sha256']=h(obj)
 stem.with_suffix('.json').write_text(json.dumps(rec,indent=2)+'\n')
 print(module+' exit='+str(code)+' seconds='+format(rec['elapsed_seconds'],'.1f')+' receipt='+stem.name+'.json',flush=True)
 if code!=0:
  print('FAILED_LOG '+str(stem.with_suffix('.log')),flush=True);sys.exit(code)
 assert before==h(source),(module,'SOURCE CHANGED DURING COMPILE')
 completed.append(rec)
for m,x in manifest.items():
 assert h(Path(x['staged']))==x['source_sha256'],(m,'STAGED FINAL HASH')
 assert h(Path(x['origin']))==x['source_sha256'],(m,'ORIGIN FINAL HASH')
for m,x in bound.items():assert h(Path(x['resolved_olean']))==x['olean_sha256'],(m,'BOUNDARY OBJECT CHANGED')
summary={'status':'PASS','modules':modules,'module_count':len(modules),'fresh_source':True,
 'elapsed_seconds':time.time()-start,'all_original_and_staged_hashes_unchanged':True,
 'all_11_inherited_boundary_hashes_unchanged':True,'receipts':[str(Path(x['log_path']).with_suffix('.json')) for x in completed]}
name='FreshBuildSummary.json' if modules==cfg['compile_order'] else 'AuditBuildSummary.json'
(r/'build'/name).write_text(json.dumps(summary,indent=2)+'\n')
print('GROUP_PASS '+str(len(modules)),flush=True)
