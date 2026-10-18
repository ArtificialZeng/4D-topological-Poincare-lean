from pathlib import Path
import hashlib,json,os,re,subprocess,time
ROOT=Path(__file__).resolve().parents[2]
STUDY=Path(__file__).resolve().parent
SOURCES=[STUDY/'PairedCollarPush.lean',STUDY/'CollarPi1Transport.lean']
base=json.loads((ROOT/'research/core_complement_meridians/development-environment.json').read_text())
env=os.environ.copy();env.update(base)
objects=STUDY/'objects';objects.mkdir(exist_ok=True)
env['LEAN_PATH']=str(objects)+':'+str(STUDY)+':'+env['LEAN_PATH']
(STUDY/'development-environment.json').write_text(json.dumps({'LEAN_PATH':env['LEAN_PATH']},indent=2)+'\n')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
before={str(p.relative_to(ROOT)):sha(p) for p in SOURCES}
names=[]
for p in SOURCES:
  for line in p.read_text().splitlines():
    m=re.match(r'^\s*(?:noncomputable\s+)?(?:def|theorem|abbrev|instance)\s+([A-Za-z0-9_\'.]+)',line)
    if m:names.append('Poincare4D.ProperBoundaryTransport.'+m.group(1))
audit=STUDY/'AxiomAudit.lean'
audit.write_text('import CollarPi1Transport\n\n'+'\n'.join('#print axioms '+n for n in names)+'\n')
lean=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
runs=[]
for p in SOURCES+[audit]:
 log=STUDY/(p.stem+'.log')
 cmd=[str(lean),'--root='+str(STUDY)]
 if p!=audit:cmd+=['-o',str(objects/(p.stem+'.olean'))]
 cmd+=[str(p)]
 t=time.monotonic()
 with log.open('w') as f:r=subprocess.run(cmd,cwd=ROOT/'stable435/formal',env=env,stdout=f,stderr=subprocess.STDOUT)
 runs.append({'source':str(p.relative_to(ROOT)),'exit_code':r.returncode,'log_bytes':log.stat().st_size,'seconds':round(time.monotonic()-t,2)})
 if r.returncode:print(log.read_text());break
axiomlog=(STUDY/'AxiomAudit.log').read_text() if (STUDY/'AxiomAudit.log').exists() else ''
lists=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',axiomlog)
allowed={'propext','Classical.choice','Quot.sound'}
standard=len(lists)==len(names) and all(set(x.strip() for x in line.split(',') if x.strip())<=allowed for line in lists)
after={str(p.relative_to(ROOT)):sha(p) for p in SOURCES}
forbidden=[]
for p in SOURCES:
 s=re.sub(r'/\-.*?\-/','',p.read_text(),flags=re.S)
 s=re.sub(r'--[^\n]*','',s)
 if re.search(r'\b(sorry|admit|axiom|unsafe)\b',s):forbidden.append(str(p.relative_to(ROOT)))
passed=len(runs)==3 and all(r['exit_code']==0 for r in runs) and all(r['log_bytes']==0 for r in runs[:2]) and standard and before==after and not forbidden
result={'sources':before,'source_order':list(before),'source_count':2,'all_public_queries':len(names),'public_declarations':names,'runs':runs,'axioms_standard_only':standard,'hashes_unchanged':before==after,'forbidden_sources':forbidden,'scope':'author fresh own two sources and all-public axioms; no independent peer or full recursive dependency-hash gate','pass':passed}
(STUDY/'verification.json').write_text(json.dumps(result,indent=2)+'\n')
(STUDY/'source-freeze.json').write_text(json.dumps({'sources':before,'source_order':list(before),'all_public_queries':len(names),'public_declarations':names,'scope':result['scope'],'pass':passed},indent=2)+'\n')
print(json.dumps({'pass':passed,'public':len(names),'runs':runs,'standard':standard,'hashes_unchanged':before==after},indent=2))
raise SystemExit(0 if passed else 1)
