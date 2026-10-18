from pathlib import Path
import os,json,subprocess,re,hashlib
R=Path(__file__).resolve().parents[2];S=Path(__file__).resolve().parent
names=['RealCLMNormInstances','LocalExponentialArc','NoncompactArcCoordinates','NoncompactMatchedArc','NoncompactRelativeDiskMove','NoncompactNormalDiskClearing','NoncompactProtectedUnitDiskClearing','NoncompactFiniteFamilyDiskClearing','NoncompactFiniteRegularClearing']
O=S/'objects_noncompact';O.mkdir(exist_ok=True)
env=os.environ.copy();env.update(json.loads((S/'development-environment.json').read_text()))
env['LEAN_PATH']=':'.join([str(O),str(S),str(R/'research/clean_arc_realization/evidence-current/objects'),str(R/'research/clean_arc_realization'),str(R/'research/core_reembedding'),str(R/'research/core_whitney_framing'),str(R/'research/core_normal_immersion_atlas'),str(R/'research/core_complement_meridians'),env['LEAN_PATH']])
lean=R/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean';runs=[];queries=[]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
sourcehash={str((S/(m+'.lean')).relative_to(R)):sha(S/(m+'.lean')) for m in names}
for m in names:
 p=S/(m+'.lean');log=S/(m+'-noncompact.log')
 with log.open('w') as f:c=subprocess.run([str(lean),'--root='+str(S),'-o',str(O/(m+'.olean')),str(p)],cwd=R/'stable435/formal',env=env,stdout=f,stderr=subprocess.STDOUT)
 runs.append({'module':m,'exit_code':c.returncode,'log_bytes':log.stat().st_size,'log':str(log.relative_to(R))})
 print(m,c.returncode,flush=True)
 if c.returncode:print(log.read_text(),flush=True);break
 namespace=re.search(r'^namespace (\S+)',p.read_text(),re.M).group(1)
 for q in re.findall(r'^\s*(?:@\[[^\n]*\]\s*)?(?:def|abbrev|structure|theorem|instance(?:\s+\([^\n]*\))?)\s+([\w.]+)',p.read_text(),re.M):queries.append(namespace+'.'+q)
record={'scope':'Author direct fresh nine-source chain; frozen earlier research prerequisites reused, not independent peer or full recursive-header audit.','sources':sourcehash,'runs':runs,'explicit_public_queries':queries,'hashes_unchanged':all(sha(R/p)==h for p,h in sourcehash.items())}
if len(runs)==len(names) and all(x['exit_code']==0 for x in runs):
 text='import NoncompactFiniteRegularClearing\n'+''.join('#print axioms '+q+'\n' for q in queries)
 text+='\n#check @Poincare4D.ManifoldArcRealization.exists_whole_local_manifold_arc_chart\n#check @Poincare4D.ManifoldArcRealization.Noncompact.exists_manifold_protected_unit_disk_clearing\n#check @Poincare4D.ManifoldArcRealization.Noncompact.FiniteFamilyDiskClearing.exists_finite_family_regular_clearing\n'
 p=S/'AxiomAuditNoncompact.lean';p.write_text(text);log=S/'noncompact-axioms.log'
 with log.open('w') as f:c=subprocess.run([str(lean),'--root='+str(S),str(p)],cwd=R/'stable435/formal',env=env,stdout=f,stderr=subprocess.STDOUT)
 axioms=sorted(set(a.strip() for s in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log.read_text(),re.S) for a in s.split(',') if a.strip()))
 record.update({'axiom_exit':c.returncode,'axioms':axioms,'axiom_queries':len(queries),'pass':c.returncode==0 and set(axioms)<={'propext','Classical.choice','Quot.sound'} and record['hashes_unchanged']})
else:record['pass']=False
(S/'noncompact-progress.json').write_text(json.dumps(record,indent=2)+'\n')
print('pass',record['pass'],flush=True)
