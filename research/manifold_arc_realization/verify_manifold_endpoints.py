from pathlib import Path
import json,os,re,hashlib,subprocess
ROOT=Path(__file__).resolve().parents[2];S=Path(__file__).resolve().parent
sources=[S/'ManifoldFiniteRegularClearing.lean',S/'ManifoldOrdinaryEndpoint.lean'];objects=S/'objects_manifold_endpoints';objects.mkdir(exist_ok=True)
env=os.environ.copy();env.update(json.loads((S/'development-environment.json').read_text()));env['LEAN_PATH']=str(objects)+':'+str(ROOT/'research/ordinary_endpoint_source')+':'+str(S/'objects_manifold_family')+':'+str(S/'objects_manifold_protected')+':'+str(S/'objects_normal_move')+':'+str(S/'objects_manifold_piecewise')+':'+str(S/'objects_piecewise')+':'+str(S/'objects_relative')+':'+str(S/'objects_move')+':'+str(S/'objects_matched')+':'+str(S)+':'+str(ROOT/'research/clean_arc_realization/evidence-current/objects')+':'+str(ROOT/'research/clean_arc_realization')+':'+str(ROOT/'research/core_reembedding')+':'+str(ROOT/'research/core_whitney_framing')+':'+str(ROOT/'research/core_normal_immersion_atlas')+':'+str(ROOT/'research/core_complement_meridians')+':'+env['LEAN_PATH']
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();before={str(p.relative_to(ROOT)):sha(p) for p in sources};names=[]
for p in sources:
 ns='Poincare4D.ManifoldArcRealization.FiniteFamilyDiskClearing.'
 for line in p.read_text().splitlines():
  m=re.match(r'^\s*(?:def|theorem|abbrev|structure)\s+([A-Za-z0-9_\'.]+)',line)
  if m:names.append(ns+m.group(1))
audit=S/'AxiomAuditManifoldEndpoints.lean';audit.write_text('import ManifoldFiniteRegularClearing\nimport ManifoldOrdinaryEndpoint\n\n'+'\n'.join('#print axioms '+n for n in names)+'\n')
lean=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean';runs=[]
for p in sources+[audit]:
 log=S/(p.stem+'-all.log');cmd=[str(lean),'--root='+str(S)]+(['-o',str(objects/(p.stem+'.olean'))] if p!=audit else[])+[str(p)]
 with log.open('w') as f:r=subprocess.run(cmd,cwd=ROOT/'stable435/formal',env=env,stdout=f,stderr=subprocess.STDOUT)
 runs.append({'source':str(p.relative_to(ROOT)),'exit_code':r.returncode,'log_bytes':log.stat().st_size})
 if r.returncode:print(log.read_text());break
text=(S/'AxiomAuditManifoldEndpoints-all.log').read_text() if (S/'AxiomAuditManifoldEndpoints-all.log').exists() else ''
ls=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',text)
standard=len(ls)+len(re.findall(r'does not depend on any axioms',text))==len(names) and all(set(map(str.strip,l.split(',')))<={'propext','Classical.choice','Quot.sound'} for l in ls)
after={str(p.relative_to(ROOT)):sha(p) for p in sources}
passed=len(runs)==len(sources)+1 and all(r['exit_code']==0 for r in runs) and all(r['log_bytes']==0 for r in runs[:len(sources)]) and standard and before==after
result={'sources':before,'source_order':list(before),'all_public_queries':len(names),'public_declarations':names,'runs':runs,'axioms_standard_only':standard,'hashes_unchanged':before==after,'scope':'author fresh actual joint-smooth finite-family consumer and selected-interior endpoint construction; all explicit public declarations; frozen geometric prerequisites; no independent peer/full recursive dependency-hash gate','pass':passed}
for p in ['verification-manifold-endpoints.json','source-freeze-manifold-endpoints.json']:(S/p).write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2));raise SystemExit(not passed)
