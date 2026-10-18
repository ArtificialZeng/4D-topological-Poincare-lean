from pathlib import Path
import os, subprocess, hashlib, re, json
ROOT = Path(__file__).resolve().parents[2]
W = Path(__file__).resolve().parent
TOOL = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin'
FORMAL = ROOT / 'stable435/formal'
OBJECTS = W / 'generator_compression_objects'
EVIDENCE = W / 'generator_compression_evidence'
OBJECTS.mkdir(exist_ok=True); EVIDENCE.mkdir(exist_ok=True)
SOURCES = ['GeneratorRadiusChange','GeneratorFilledRadiusChange','GeneratorSeifertSurface','GeneratorCompression','GeneratorCompressionBoundary','GeneratorCompressionSphere']
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
BEFORE = {str((W/(n+'.lean')).relative_to(ROOT)):sha(W/(n+'.lean')) for n in SOURCES}
env=os.environ.copy();env['PATH']=str(TOOL)+':'+env['PATH']
base=subprocess.check_output([str(TOOL/'lake'),'env','printenv','LEAN_PATH'],cwd=FORMAL,env=env,text=True).strip()
env['LEAN_PATH']=str(OBJECTS)+':'+str(W/'generator_surface_objects')+':'+json.loads((ROOT/'research/core_reference_cancellation/finite-environment.json').read_text())['LEAN_PATH']
checks=[];queries=[];declarations={}
for n in SOURCES:
 p=W/(n+'.lean');s=p.read_text()
 ns=re.search(r'^namespace (\S+)',s,re.M).group(1)
 names=[]
 for line in s.splitlines():
  m=re.match(r'\s*(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:def|theorem|lemma|abbrev|instance)\s+(\w+)',line)
  if m:names.append(ns+'.'+m.group(1))
 declarations[n]=names;queries.extend(names)
 cmd=[str(TOOL/'lean'),'--root='+str(W),str(p),'-o',str(OBJECTS/(n+'.olean'))]
 r=subprocess.run(cmd,cwd=FORMAL,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 (EVIDENCE/(n+'.log')).write_text(r.stdout)
 checks.append({'source':n,'command':cmd,'returncode':r.returncode,'diagnostics':r.stdout})
 print(n,r.returncode,flush=True)
 if r.returncode:break
A=EVIDENCE/'AxiomAudit.lean';A.write_text('import GeneratorCompressionSphere\n\n'+'\n'.join('#print axioms '+n for n in queries)+'\n')
a=subprocess.run([str(TOOL/'lean'),'--root='+str(EVIDENCE),str(A)],cwd=FORMAL,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
(EVIDENCE/'AxiomAudit.log').write_text(a.stdout)
ax=[set(re.findall(r'\b(?:\w+\.)*\w+\b',v)) for v in re.findall(r'depends on axioms: \[([^\]]*)\]',a.stdout,re.S)]
allowed={'propext','Classical.choice','Quot.sound'}
AFTER={str((W/(n+'.lean')).relative_to(ROOT)):sha(W/(n+'.lean')) for n in SOURCES}
forbidden={n:re.findall(r'\b(?:sorry|admit|axiom)\b',(W/(n+'.lean')).read_text()) for n in SOURCES}
passed=len(checks)==6 and all(r['returncode']==0 and not r['diagnostics'].strip() for r in checks) and a.returncode==0 and len(ax)==len(queries) and all(v<=allowed for v in ax) and BEFORE==AFTER and not any(forbidden.values())
result={'pass':passed,'scope':'Expedited author gate: own source bytes, six fresh own objects, all public axioms; no recursive import-header/config hash gate claimed. Canonical unchanged.','sources':BEFORE,'source_count':len(SOURCES),'all_public_queries':queries,'declarations':declarations,'checks':checks,'axioms_returncode':a.returncode,'axiom_count':len(ax),'axioms_standard_only':all(v<=allowed for v in ax),'hashes_unchanged':BEFORE==AFTER,'forbidden':forbidden,'LEAN_PATH':env['LEAN_PATH']}
(EVIDENCE/'verification.json').write_text(json.dumps(result,indent=2)+'\n')
freeze={'scope':'Actual relative radius change, whole filled-space homeomorphism fixing outer marks, exact compact capped compression, and its embedding into the actual cancelled S3; no disk recognition or Kirby zero framing claimed.','sources':BEFORE,'public_count':len(queries),'verification':'generator_compression_evidence/verification.json'}
(W/'GeneratorCompression-freeze.json').write_text(json.dumps(freeze,indent=2)+'\n')
print('PASS',passed,'PUBLIC',len(queries),flush=True)
