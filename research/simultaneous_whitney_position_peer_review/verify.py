from pathlib import Path
import hashlib,json,os,re,shutil,subprocess
ROOT=Path(__file__).resolve().parents[2]
WORK=Path(__file__).resolve().parent
EVIDENCE=WORK/'evidence';OBJECTS=EVIDENCE/'objects'
EVIDENCE.mkdir(exist_ok=True)
if OBJECTS.exists(): shutil.rmtree(OBJECTS)
OBJECTS.mkdir()
AUTHOR=ROOT/'research/core_reembedding'
SOURCE=AUTHOR/'SimultaneousWhitneyPosition.lean'
CONFIG=AUTHOR/'reusable-foundations-environment.json'
FOUNDATIONS=ROOT/'research/mathlib_foundations'
PEER=ROOT/'research/mathlib_foundations_peer_review'
COINC=PEER/'evidence_coincidence-435/objects'
FDOBJECTS=FOUNDATIONS/'verification-435/objects'
PREREQ_RECORDS=[PEER/'evidence_coincidence-435/verification.json',FOUNDATIONS/'verification-435/verification.json',PEER/'evidence_reusable/verification.json',PEER/'evidence_self/verification.json']
for p in PREREQ_RECORDS: assert json.loads(p.read_text())['pass'] is True,p

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
expected='f628e799c7827f1a04369b8a2b08a3a2a99f9aec4e1e49ca83b3cbbe1c802ea9'
assert sha(SOURCE)==expected
text=SOURCE.read_text()
public=re.findall(r'^\s*theorem\s+([A-Za-z_][A-Za-z0-9_]*)',text,re.M)
assert public==['exists_uniform_patch_stability','exists_relative_simultaneous_position','exists_relative_simultaneous_filling']
queries=['Poincare4D.CoreReembedding.SimultaneousWhitneyPosition.'+p for p in public]
assert not re.search(r'\b(?:sorry|admit|axiom)\b',re.sub(r'/\-.*?\-/','',text,flags=re.S))
base=json.loads(CONFIG.read_text());env=os.environ.copy();env.update(base)
paths=[str(OBJECTS),str(COINC),str(FDOBJECTS),str(PEER/'evidence_reusable/objects'),str(PEER/'evidence_self/objects')]+[p for p in base['LEAN_PATH'].split(':') if Path(p)!=FOUNDATIONS]
env['LEAN_PATH']=':'.join(dict.fromkeys(paths))
(EVIDENCE/'environment.json').write_text(json.dumps({'LEAN_PATH':env['LEAN_PATH']},indent=2)+'\n')
# Only the declared small consumer is independently fresh-built. Record its
# direct cached prerequisites and the explicitly identified analytic scope.
direct=['ReusableFiniteWhitneySelfPosition','ContinuousWhitneyFilling','CoincidenceStability']
resolved={};artifacts=[]
for n in direct:
 p=next(Path(q)/(n+'.olean') for q in paths if (Path(q)/(n+'.olean')).is_file())
 resolved[n]=str(p.relative_to(ROOT))
 for suffix in ['.olean','.olean.private','.olean.server','.ir','.ir.sig']:
  o=p.with_name(n+suffix)
  if o.is_file(): artifacts.append(o)
assert resolved['CoincidenceStability'].startswith('research/mathlib_foundations_peer_review/evidence_coincidence-435/objects/')
assert resolved['ReusableFiniteWhitneySelfPosition'].startswith('research/mathlib_foundations_peer_review/evidence_reusable/objects/')
extra=[FOUNDATIONS/(n+'.lean') for n in ['CompactImmersion','FiniteRegularFiber','CompactSelfIntersections','Applications','CoincidenceStability','CompactRegularStability']]
extra += [AUTHOR/(n+'.lean') for n in ['ReusableFiniteWhitneySelfPosition','ContinuousWhitneyFilling','RelativeWhitneyFilling','WhitneySelfPosition','WhitneyFinitePatchPosition','RelativeWhitneyImmersion','WhitneyGeneralPosition','WhitneyImmersionApproximation']]
tracked=list(dict.fromkeys([SOURCE,CONFIG,FOUNDATIONS/'environment.json',Path(__file__).resolve()]+extra+artifacts+PREREQ_RECORDS))
before={str(p.relative_to(ROOT)):sha(p) for p in tracked}
(EVIDENCE/'scope-hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
(EVIDENCE/'source-freeze-observed.json').write_text(json.dumps({'source':str(SOURCE.relative_to(ROOT)),'sha256':expected,'all_public_queries':queries,'freeze_basis':'Parent/root author explicitly announced body frozen and official direct whole-source success.'},indent=2)+'\n')
LEAN=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean';runs=[]
def run(name,args,source_root):
 log=EVIDENCE/(name+'.log')
 cmd=[str(LEAN),'--root='+str(source_root)]+args
 with log.open('w') as out: p=subprocess.run(cmd,cwd=ROOT/'stable435/formal',env=env,stdout=out,stderr=subprocess.STDOUT)
 runs.append({'name':name,'command':cmd,'exit_code':p.returncode,'log_bytes':log.stat().st_size,'log':str(log.relative_to(ROOT))})
 print(name,p.returncode,log.stat().st_size,flush=True)
 return p.returncode,log.read_text()
code,diag=run('whole-source',['-o',str(OBJECTS/'SimultaneousWhitneyPosition.olean'),str(SOURCE)],AUTHOR)
q=EVIDENCE/'AxiomAudit.lean';q.write_text('import SimultaneousWhitneyPosition\n'+''.join('#print axioms '+n+'\n#check @'+n+'\n' for n in queries))
acode,atext=run('all-public-axioms',[str(q)],EVIDENCE)
blocks=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",atext,re.S)
standard={'propext','Classical.choice','Quot.sound'}
axok=len(blocks)==3 and all(set(x.strip() for x in b.split(',') if x.strip())<=standard for _,b in blocks)
after={str(p.relative_to(ROOT)):sha(p) for p in tracked}
(EVIDENCE/'scope-hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
record={'pass':code==acode==0 and diag=='' and axok and before==after,
 'scope':'Independent new consumer whole-source compile and all three public axiom/type queries. Explicit analytic-scope source/config and direct cached artifact hashes; not a complete recursive dependency rebuild or header audit.',
 'source_count':1,'sources':{str(SOURCE.relative_to(ROOT)):sha(SOURCE)},'all_public_queries':queries,'public_count':3,'axiom_blocks':blocks,'standard_axioms_only':axok,
 'direct_import_object_resolution':resolved,'tracked_scope_hash_count':len(tracked),'scope_hashes_fixed':before==after,'forbidden_tokens':[],'runs':runs,
 'prechecked_dependency_records':[str(p.relative_to(ROOT)) for p in PREREQ_RECORDS],
 'new_source_not_from_author_object':True}
(EVIDENCE/'verification.json').write_text(json.dumps(record,indent=2)+'\n')
print('FINAL',record['pass'],'scope_hashes',len(tracked),flush=True)
raise SystemExit(0 if record['pass'] else 1)
