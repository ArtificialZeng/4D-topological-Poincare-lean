from pathlib import Path
import os,json,hashlib,re,subprocess,datetime
work=Path(__file__).resolve().parent
author=work.parent/'casson_relative'
cfg=json.loads((author/'environment.json').read_text())
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
source=author/'ActualOuterCalibration.lean'
old=json.loads((author/'cache-reuse.json').read_text())
assert sha(source)=='c559a68585cf870ffe4c70dccab64c9c0ad8354308aca7f6850b8c1a9f8113f0'
tracked=[source,author/'AxiomAudit.lean',author/'environment.json']
for c in old['reused_research_caches']:
 assert sha(c['path'])==c['sha256']
 tracked.append(Path(c['path']))
before={str(p):sha(p) for p in tracked}
env=os.environ.copy()
env['LEAN_PATH']=str(work/'objects')+':'+':'.join(p for p in cfg['LEAN_PATH'].split(':') if not p.startswith(str(author)))
(work/'evidence/environment.json').write_text(json.dumps({'LEAN':cfg['LEAN'],'LEAN_PATH':env['LEAN_PATH'],'author_new_object_fallback':False},indent=2)+'\n')
audit='\n'.join(l for l in (author/'AxiomAudit.lean').read_text().splitlines() if l.startswith('import ') or l.startswith('#print axioms '))+'\n'
(work/'AxiomAudit.lean').write_text(audit)
names=re.findall(r'^#print axioms (\S+)',audit,re.M)
runs=[]
for name,src in [('ActualOuterCalibration',source),('AxiomAudit',work/'AxiomAudit.lean')]:
 cmd=[cfg['LEAN'],'--root='+str(author if name!='AxiomAudit' else work),str(src)]
 if name!='AxiomAudit':cmd+=['-o',str(work/'objects'/(name+'.olean'))]
 r=subprocess.run(cmd,cwd=work,env=env,text=True,capture_output=True)
 out=r.stdout+r.stderr
 (work/'evidence'/(name+'.log')).write_text(out)
 runs.append({'name':name,'command':cmd,'exit_code':r.returncode,'diagnostic_bytes':len(out.encode())})
 assert r.returncode==0 and 'warning:' not in out and 'error:' not in out,out
 if name!='AxiomAudit':assert not out,out
 else:
  actual=re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",out,re.S)
  assert {n for n,_ in actual}==set(names)
  axioms={x.strip() for _,a in actual for x in a.split(',') if x.strip()}
  assert axioms<= {'propext','Classical.choice','Quot.sound'},axioms
after={str(p):sha(p) for p in tracked}
assert before==after
record={'pass':True,'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'source_count':1,'public_count':len(names),'public_queries':names,'axioms':sorted(axioms),'runs':runs,'sources_and_reused_research_objects':before,'hashes_unchanged':True,'old_research_caches':old['reused_research_caches'],'scope':'Independent full new-source read and fresh own1/all9; no author target object fallback. Explicitly recorded old research caches and all original pinned package/canonical/toolchain caches reused, not recursively rebuilt or independently re-reviewed.','mathematical_scope':'Rules out real-linear base correction and direct rescaling of this actual cancellation only; no obstruction to arbitrary relative pair homeomorphisms.'}
(work/'evidence/verification.json').write_text(json.dumps(record,indent=2)+'\n')
print('PASS fresh own1/all'+str(len(names)))
