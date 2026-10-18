from pathlib import Path
import json,os,re,hashlib,subprocess
ROOT=Path(__file__).resolve().parents[2];STUDY=Path(__file__).resolve().parent
p=STUDY/'WholeDoubleChart.lean';objects=STUDY/'objects';objects.mkdir(exist_ok=True)
env=os.environ.copy();env.update(json.loads((ROOT/'research/core_complement_meridians/development-environment.json').read_text()));env['LEAN_PATH']=str(objects)+':'+str(STUDY)+':'+env['LEAN_PATH']
(STUDY/'development-environment.json').write_text(json.dumps({'LEAN_PATH':env['LEAN_PATH']},indent=2)+'\n')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();before=sha(p)
names=['Poincare4D.CoreNormalImmersionAtlas.WholeDoubleChart.'+m.group(1) for l in p.read_text().splitlines() if (m:=re.match(r'^\s*(?:def|theorem|abbrev)\s+([A-Za-z0-9_\'.]+)',l))]
audit=STUDY/'AxiomAudit.lean';audit.write_text('import WholeDoubleChart\n\n'+'\n'.join('#print axioms '+n for n in names)+'\n')
lean=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean';runs=[]
for s,log,out in [(p,STUDY/'whole-source.log',objects/'WholeDoubleChart.olean'),(audit,STUDY/'AxiomAudit.log',None)]:
 cmd=[str(lean),'--root='+str(STUDY)]+(['-o',str(out)] if out else[])+[str(s)]
 with log.open('w') as f:r=subprocess.run(cmd,cwd=ROOT/'stable435/formal',env=env,stdout=f,stderr=subprocess.STDOUT)
 runs.append({'source':str(s.relative_to(ROOT)),'exit_code':r.returncode,'log_bytes':log.stat().st_size})
 if r.returncode: print(log.read_text());break
text=(STUDY/'AxiomAudit.log').read_text() if (STUDY/'AxiomAudit.log').exists() else ''
ls=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',text)
standard=len(ls)==len(names) and all(set(map(str.strip,l.split(',')))<={'propext','Classical.choice','Quot.sound'} for l in ls)
passed=len(runs)==2 and all(r['exit_code']==0 for r in runs) and runs[0]['log_bytes']==0 and standard and sha(p)==before
result={'sources':{str(p.relative_to(ROOT)):before},'all_public_queries':len(names),'public_declarations':names,'runs':runs,'axioms_standard_only':standard,'hashes_unchanged':sha(p)==before,'scope':'author fresh whole source and all-public axioms; no independent peer/full recursive hash gate','pass':passed}
for name in ['verification.json','source-freeze.json']:(STUDY/name).write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2));raise SystemExit(not passed)
