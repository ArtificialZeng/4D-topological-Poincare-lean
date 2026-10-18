from pathlib import Path
import json,hashlib,re,os,shutil,subprocess
ROOT=Path(__file__).resolve().parents[2];WORK=Path(__file__).resolve().parent
SOURCE=ROOT/'research/core_reembedding/DoubleCutoffPerturbation.lean'
FROZEN=ROOT/'research/double_cutoff_perturbation/source-freeze.json';frozen=json.loads(FROZEN.read_text())
EVIDENCE=WORK/'evidence';OBJECTS=EVIDENCE/'objects';EVIDENCE.mkdir(exist_ok=True)
if OBJECTS.exists():shutil.rmtree(OBJECTS)
OBJECTS.mkdir()
ENV=ROOT/'research/simultaneous_whitney_position_peer_review/evidence/environment.json'
env=os.environ.copy();env.update(json.loads(ENV.read_text()))
env['LEAN_PATH']=str(OBJECTS)+':'+env['LEAN_PATH']
(EVIDENCE/'environment.json').write_text(json.dumps({'LEAN_PATH':env['LEAN_PATH']},indent=2)+'\n')
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert sha(SOURCE)==frozen['sha256']
text=SOURCE.read_text();names=re.findall(r'^\s*(?:def|theorem)\s+([A-Za-z_][A-Za-z0-9_]*)',text,re.M)
queries=['Poincare4D.CoreReembedding.DoubleCutoffPerturbation.'+n for n in names]
assert queries==frozen['all_public_queries'] and len(queries)==8
assert not re.search(r'\b(?:sorry|admit|axiom)\b',re.sub(r'/\-.*?\-/','',text,flags=re.S))
paths=[Path(p) for p in env['LEAN_PATH'].split(':')]
obj=next(p/'SimultaneousWhitneyPosition.olean' for p in paths if (p/'SimultaneousWhitneyPosition.olean').is_file())
assert 'simultaneous_whitney_position_peer_review/evidence/objects' in str(obj)
artifacts=[p for suffix in ['.olean','.olean.private','.olean.server','.ir','.ir.sig'] if (p:=obj.with_name('SimultaneousWhitneyPosition'+suffix)).is_file()]
tracked=[SOURCE,FROZEN,ENV,Path(__file__).resolve(),ROOT/'research/core_reembedding/SimultaneousWhitneyPosition.lean',ROOT/'research/mathlib_foundations/CompactImmersion.lean',ROOT/'research/mathlib_foundations/Applications.lean', ROOT/'research/core_reembedding/ReusableFiniteWhitneySelfPosition.lean',ROOT/'research/core_reembedding/ContinuousWhitneyFilling.lean',ROOT/'research/mathlib_foundations/CoincidenceStability.lean',ROOT/'research/double_cutoff_perturbation/verify.py']+artifacts
before={str(p.relative_to(ROOT)):sha(p) for p in tracked}
(EVIDENCE/'scope-hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
LEAN=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean';runs=[]
def run(name,args,source_root):
 log=EVIDENCE/(name+'.log');cmd=[str(LEAN),'--root='+str(source_root)]+args
 with log.open('w') as out:p=subprocess.run(cmd,cwd=ROOT/'stable435/formal',env=env,stdout=out,stderr=subprocess.STDOUT)
 runs.append({'name':name,'command':cmd,'exit_code':p.returncode,'log_bytes':log.stat().st_size,'log':str(log.relative_to(ROOT))})
 print(name,p.returncode,log.stat().st_size,flush=True)
 return p.returncode,log.read_text()
c,diag=run('whole-source',['-o',str(OBJECTS/'DoubleCutoffPerturbation.olean'),str(SOURCE)],SOURCE.parent)
audit=EVIDENCE/'AxiomAudit.lean';audit.write_text('import DoubleCutoffPerturbation\n'+''.join('#print axioms '+q+'\n' for q in queries))
assert c==0 and (OBJECTS/'DoubleCutoffPerturbation.olean').is_file(), diag
a,ax=run('all-public-axioms',[str(audit)],EVIDENCE)
blocks=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",ax,re.S)
axok=len(blocks)==8 and all(set(x.strip() for x in b.split(',') if x.strip())<={'propext','Classical.choice','Quot.sound'} for _,b in blocks)
after={str(p.relative_to(ROOT)):sha(p) for p in tracked}
(EVIDENCE/'scope-hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
v={'pass':c==a==0 and diag=='' and axok and before==after,'source_count':1,'public_count':8,'source':str(SOURCE.relative_to(ROOT)),'sha256':sha(SOURCE),'all_public_queries':queries,'axiom_blocks':blocks,'standard_axioms_only':axok,'scope_hash_count':len(tracked),'scope_hashes_fixed':before==after,'reviewer':'cell_stretching, independent of author supported_avoidance','scope':'Independent fresh full source and all eight public declarations. Explicit source/config/direct dependency artifact hashes, not a complete recursive dependency rebuild.','direct_import_object':str(obj.relative_to(ROOT)),'runs':runs}
(EVIDENCE/'verification.json').write_text(json.dumps(v,indent=2)+'\n');print('FINAL',v['pass'],flush=True)
raise SystemExit(0 if v['pass'] else 1)
