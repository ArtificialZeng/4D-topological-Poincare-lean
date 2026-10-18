from pathlib import Path
import hashlib,json,os,re,subprocess,sys,time
s=Path(__file__).resolve().parent;r=s.parents[1];e=s/'evidence';e.mkdir(exist_ok=True)
order=json.loads((s/'module-order.json').read_text());own=[s/'port'/(m.replace('.','/')+'.lean') for m in order]+[s/(m+'.lean') for m in ['CWLimitPasting','CWNullHomotopy','CWPunctureMaps']]
prior=r/'research/general_hurewicz_puncture';old=json.loads((prior/'source-freeze.json').read_text())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for rel,h in old['sha256'].items():assert sha(prior/rel)==h
inputs=own+[prior/p for p in old['sha256']]+[r/'stable435/formal/Poincare4D/GeneralPunctureHomotopy.lean',r/'stable435/formal/Poincare4D/BasicTopology.lean',r/'stable435/formal/lean-toolchain',r/'stable435/formal/lake-manifest.json']
before={str(p.relative_to(r)):sha(p) for p in inputs};(e/'hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
env=os.environ.copy();env['PATH']=str(r/'toolchains/lean-4.35.0-darwin_aarch64/bin')+':'+env['PATH'];base=subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=r/'stable435/formal',env=env,text=True).strip();env['LEAN_PATH']=str(s)+':'+str(s/'port')+':'+base
commands=[('fresh-six-port',[sys.executable,str(s/'compile_port.py'),'--fresh'])]+[(m,[str(r/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'),'--root='+str(s),str(s/(m+'.lean')),'-o',str(s/(m+'.olean'))]) for m in ['CWLimitPasting','CWNullHomotopy','CWPunctureMaps']]+[('all-public-axioms',[str(r/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'),'--root='+str(s),str(e/'AxiomAudit.lean')])]
runs=[]
for n,cmd in commands:
 t=time.monotonic();p=subprocess.run(cmd,cwd=r/'stable435/formal',env=env,text=True,capture_output=True);out=p.stdout+p.stderr;(e/(n+'.log')).write_text(out);runs.append({'stage':n,'exit_code':p.returncode,'warnings':out.count('warning:'),'seconds':round(time.monotonic()-t,3),'command':cmd});print(n,p.returncode,flush=True)
 if p.returncode:print(out);raise SystemExit(p.returncode)
out=(e/'all-public-axioms.log').read_text();axioms=sorted({a.strip() for b in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',out) for a in b.split(',') if a.strip()});count=len(re.findall(r"^'[^']+' (?:depends on axioms:|does not depend on any axioms)",out,re.M));after={str(p.relative_to(r)):sha(p) for p in inputs};(e/'hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
portwarnings=sum((s/'logs'/(m+'.log')).read_text().count('warning:') for m in order)
ok=all(p['exit_code']==0 and p['warnings']==0 for p in runs) and portwarnings==0 and count==18 and set(axioms)<={'propext','Classical.choice','Quot.sound'} and before==after
report={'new_proof_sources':9,'upstream_sources':6,'original_proof_sources':3,'all_public_queries':count,'axioms':axioms,'runs':runs,'new_port_warnings':portwarnings,'tracked_hashes':len(before),'source_hashes_unchanged':before==after,'hashes':before,'prior_35_source_freeze_verified':True,'verification_passed':ok,'scope':'Any map from any actual CW domain to each exact benchmark puncture is null-homotopic. No CW type, domination or contractibility of the puncture is asserted.'}
(e/'verification.json').write_text(json.dumps(report,indent=2)+'\n');(e/'environment.json').write_text(json.dumps({'cwd':str(r/'stable435/formal'),'PATH_prefix':str(r/'toolchains/lean-4.35.0-darwin_aarch64/bin'),'LEAN_PATH':env['LEAN_PATH']},indent=2)+'\n');print(json.dumps({k:report[k] for k in ['all_public_queries','axioms','new_port_warnings','tracked_hashes','source_hashes_unchanged','verification_passed']}));raise SystemExit(0 if ok else 1)
