from pathlib import Path
import concurrent.futures,hashlib,json,os,re,subprocess,time,difflib
ROOT=Path(__file__).resolve().parents[2];OUT=Path(__file__).parent;STUDY=ROOT/'research/general_hurewicz_puncture';PORT=STUDY/'port';CWD=ROOT/'stable435/formal';LAKE=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lake'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
freeze=STUDY/'source-freeze.json';assert sha(freeze)=='6e30ae066bbd5f8442e709cd3cadc814d73b6b88bf69e5c6ae7f0941abb63161';manifest=json.loads(freeze.read_text());assert manifest['source_count']==36 and len(manifest['sha256'])==36
sources=[STUDY/f for f in manifest['sha256']];assert all(sha(p)==manifest['sha256'][str(p.relative_to(STUDY))] for p in sources)
deps=[ROOT/f for f in ['stable435/differential-geometry/DifferentialGeometry/Topology/Simplex/Coordinates.lean','stable435/formal/Poincare4D/BasicTopology.lean','stable435/formal/Poincare4D/PunctureLowHomotopy.lean','stable435/differential-geometry/DifferentialGeometry/Topology/Homology/SingularPair.lean','stable435/differential-geometry/DifferentialGeometry/Topology/Homology/Punctures/PuncturedAcyclic.lean','stable435/formal/lake-manifest.json','stable435/formal/lean-toolchain']]
tracked=sources+deps+[freeze]
def hashes():return {str(p.relative_to(ROOT)):sha(p) for p in tracked}
before=hashes();(OUT/'hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
env=os.environ.copy();env['LEAN_PATH']=str(STUDY)+':'+str(PORT)
version=subprocess.check_output([str(LAKE),'env','lean','--version'],cwd=CWD,env=env,text=True);assert '4.35.0' in version and 'rc' not in version;(OUT/'toolchain.log').write_text(version)
entries=[];contracts=[]
for p in sources:
 s=p.read_text();assert not re.search(r'^\s*(?:axiom|opaque)\b|\b(?:sorry|admit)\b',s,re.M);ns='';lines=s.splitlines()
 for i,l in enumerate(lines):
  n=re.match(r'namespace\s+(\S+)',l)
  if n:ns=n[1]
  m=re.match(r'(?:@\[[^\n]*\]\s*)?(?:noncomputable\s+)?(?:def|theorem|abbrev|lemma|instance)\s+([\w\u0080-\uffff]+)',l)
  if m:
   name=ns+'.'+m[1];entries.append({'name':name,'source':str(p.relative_to(ROOT)),'line':i+1})
   head=[]
   for z in lines[i:]:
    head.append(z.split(':=',1)[0])
    if ':=' in z or z.endswith('where'):break
   contracts.append(name+'\n'+str(p.relative_to(ROOT))+':'+str(i+1)+'\n'+'\n'.join(head))
assert len(entries)==138 and len({e['name'] for e in entries})==138
assert {e['name'] for e in entries}=={e['name'] for e in json.loads((STUDY/'evidence/public-declarations.json').read_text())}
(OUT/'public-declarations.json').write_text(json.dumps(entries,indent=2)+'\n');(OUT/'reviewed-public-contracts.txt').write_text('\n\n'.join(contracts)+'\n')
(OUT/'kernel').mkdir(exist_ok=True)
order=json.loads((STUDY/'topological-module-order.json').read_text());assert len(order)==35

def check(mod):
 p=PORT/(mod.replace('.','/')+'.lean');t=time.time();r=subprocess.run([str(LAKE),'env','lean','--root='+str(PORT),str(p)],cwd=CWD,env=env,text=True,capture_output=True);log=r.stdout+r.stderr;(OUT/'kernel'/(mod+'.log')).write_text(log);result={'module':mod,'exit_code':r.returncode,'warnings':len(re.findall('warning:',log)),'seconds':round(time.time()-t,3),'sha256':sha(p)};assert r.returncode==0 and not re.search('error:|warning:|sorryAx',log),(mod,log);return result
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:results=list(pool.map(check,order))
consumer=STUDY/'GeneralPunctureHomotopy.lean';audit=OUT/'FreshAxiomAudit.lean';audit.write_text(consumer.read_text()+'\n'+'\n'.join('#print axioms '+e['name'] for e in entries)+'\n')
checks={}
for key,p in [('consumer',consumer),('all-public-axioms',audit)]:
 t=time.time();r=subprocess.run([str(LAKE),'env','lean','--root='+str(p.parent),str(p)],cwd=CWD,env=env,text=True,capture_output=True);log=r.stdout+r.stderr;(OUT/(key+'.log')).write_text(log);checks[key]={'exit_code':r.returncode,'warnings':len(re.findall('warning:',log)),'seconds':round(time.time()-t,3)};assert r.returncode==0 and not re.search('error:|warning:|sorryAx',log),(key,log)
log=(OUT/'all-public-axioms.log').read_text();q=re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",log,re.S);n=re.findall(r"'([^']+)' does not depend on any axioms",log);assert len(q)+len(n)==138 and set([a for a,_ in q]+n)=={e['name'] for e in entries};ax=sorted({a.strip() for _,b in q for a in b.split(',')});assert set(ax)<={'propext','Classical.choice','Quot.sound'}
after=hashes();(OUT/'hashes-after.json').write_text(json.dumps(after,indent=2)+'\n');assert before==after
(OUT/'verification.json').write_text(json.dumps({'status':'pass','toolchain':version.strip(),'source_count':36,'port_count':35,'consumer_sha256':sha(consumer),'freeze_manifest_sha256':sha(freeze),'ported_module_fresh_source_checks':results,'consumer_and_axiom_checks':checks,'public_queries':138,'axioms':ax,'hashes':after,'hash_count':len(after),'hashes_unchanged':True,'source_edits':False,'scope':'actual unchanged singular simplicial set with explicit coordinate homeomorphism transport; general Hurewicz injectivity and all positive homotopy groups/sphere maps of each benchmark puncture; no CW-type, contractibility, Euclidean puncture, or final Poincare claim'},indent=2)+'\n')
print('PASS 35 fresh-source checks + consumer + 138 public queries;',len(after),'hashes unchanged',flush=True)
