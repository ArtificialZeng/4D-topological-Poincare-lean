from pathlib import Path
import hashlib,json,os,re,subprocess
r=Path(__file__).resolve().parents[2];w=Path(__file__).resolve().parent
binary=r/'toolchains/lean-4.35.0-darwin_aarch64/bin'
env=os.environ.copy();env['PATH']=str(binary)+os.pathsep+env['PATH']
env['LEAN_PATH']=os.pathsep.join(str(r/p) for p in ['research/puncture_contractibility','research/puncture_core_retraction','research/puncture_radial_core','research/puncture_retract_contractibility'])
e=w/'evidence';e.mkdir(exist_ok=True)
source=w/'PunctureContractibility.lean';code=source.read_text()
names=['Poincare4D.contractibleSpace_compl_chartDisk_of_homotopyEquiv_sphere4','Poincare4D.contractibleSpace_compl_singleton_of_homotopyEquiv_sphere4']
tracked=set()
for manifest in [r/'research/puncture_radial_core/evidence/source-hashes-after.json',r/'research/puncture_retract_contractibility/evidence/hashes-after.json']:
 tracked.update(json.loads(manifest.read_text()))
for folder in ['research/puncture_core_retraction','research/puncture_contractibility']:
 tracked.update(str(p.relative_to(r)) for p in (r/folder).glob('*.lean') if p.name!='ChartBallRetraction.lean')
base=json.loads((r/'research/build435stable/main-verification.json').read_text())
tracked.update(base['sources'])
def hashes(): return {p:hashlib.sha256((r/p).read_bytes()).hexdigest() for p in sorted(tracked)}
before=hashes();(e/'hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
audit=e/'AxiomAudit.lean';audit.write_text(code+'\n'+''.join('#print axioms '+n+'\n' for n in names))
runs=[]
for stage,args in [('source',['--root='+str(w),str(source),'-o',str(w/'PunctureContractibility.olean')]),('all-public-axioms',[str(audit)])]:
 cmd=[str(binary/'lake'),'env','lean','-DautoImplicit=false']+args
 result=subprocess.run(cmd,cwd=r/'stable435/formal',env=env,capture_output=True,text=True)
 out=result.stdout+result.stderr;(e/(stage+'.log')).write_text(out)
 runs.append({'stage':stage,'command':cmd,'exit_code':result.returncode,'warnings':out.count('warning:')})
 print(stage,result.returncode,flush=True)
 assert result.returncode==0 and 'warning:' not in out
 if stage=='source': assert not out
out=(e/'all-public-axioms.log').read_text()
axioms=sorted({a.strip() for b in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',out) for a in b.split(',') if a.strip()})
assert set(axioms)<={'propext','Classical.choice','Quot.sound'}
assert len(re.findall(r"^'[^']+' (?:depends on axioms:|does not depend on any axioms)",out,re.M))==2
after=hashes();assert before==after
(e/'hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
version=subprocess.check_output([str(binary/'lean'),'--version'],text=True).strip()
report={'verification_passed':True,'official_toolchain':version,'source_count':1,'source':str(source.relative_to(r)),'sha256':hashlib.sha256(source.read_bytes()).hexdigest(),'public_queries':2,'names':names,'axioms':axioms,'hash_count':len(after),'hashes_unchanged':True,'runs':runs,'scope':'Exact original benchmark hypotheses imply every puncture is contractible; no Euclidean recognition or original homeomorphism endpoint claimed.','full_original_theorem_proved':False,'submitted':False}
(e/'verification.json').write_text(json.dumps(report,indent=2)+'\n')
(w/'source-freeze.json').write_text(json.dumps({'source':report['source'],'sha256':report['sha256'],'public_names':names},indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='runs'},indent=2))
