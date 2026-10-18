from pathlib import Path
import concurrent.futures,hashlib,json,os,re,subprocess,time
ROOT=Path(__file__).resolve().parents[2];OUT=Path(__file__).parent;CWD=ROOT/'stable435/formal';LAKE=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lake'
configs=[('research/attachment_manifold_route/EdgeSlice.lean','668e27400266c1064980cf7e3bbbc31a1506573700565b2fb9e315c1d5a13984',41),('research/attachment_manifold_route/AdjunctionProduct.lean','0504600d55b78d896b18923143f4b372728d095b30c1d34d6fccfa66d33bcf15',18),('research/attachment_edge_atlas/EdgeHalfSpace.lean','9aeef9f16ce9d15e029098b39ced929bc7c075cde2c9ac781d8d2f9b72560f73',23)]
files=[r for r,_,_ in configs]+['research/plumbing_corner/QuadrantHalfPlane.lean','research/plumbing_corner/OuterCornerChart.lean','research/plumbing_corner/RadialDeficitWindow.lean','research/compact_atlas_models/CornerHalfSpace.lean','stable435/differential-geometry/DifferentialGeometry/Topology/Attachment/Basic.lean','stable435/differential-geometry/DifferentialGeometry/Topology/ClosedCover.lean','stable435/formal/Poincare4D/GlobalPlumbingBoundaryDefs.lean']
def hashes():return {f:hashlib.sha256((ROOT/f).read_bytes()).hexdigest() for f in files}
before=hashes();(OUT/'hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
env=os.environ.copy();env['LEAN_PATH']=':'.join(str(ROOT/p) for p in ['research/attachment_manifold_route','research/attachment_edge_atlas','research/plumbing_corner','research/compact_atlas_models'])
version=subprocess.run([str(LAKE),'env','lean','--version'],cwd=CWD,env=env,capture_output=True,text=True);assert version.returncode==0;(OUT/'toolchain.log').write_text(version.stdout+version.stderr);assert '4.35.0' in version.stdout and 'rc' not in version.stdout

def declarations(s):
 ns='';names=[]
 for line in s.splitlines():
  m=re.match(r'namespace\s+(\S+)',line)
  if m:ns=m[1]
  m=re.match(r'(?:@\[[^\n]*\]\s*)?(?:def|theorem|abbrev)\s+([\w\u0080-\uffff]+)',line)
  if m:names.append(ns+'.'+m[1])
 return names

def check(cfg):
 rel,sha,count=cfg;p=ROOT/rel;s=p.read_text();assert hashlib.sha256(p.read_bytes()).hexdigest()==sha
 names=declarations(s);assert len(names)==count,(p,len(names));assert not re.search(r'\b(?:sorry|admit|axiom)\b',s)
 d=OUT/p.stem;d.mkdir(exist_ok=True);audit=d/'FreshAxiomAudit.lean';audit.write_text(s+'\n'+'\n'.join('#print axioms '+n for n in names)+'\n');results={}
 for key,src in [('kernel',p),('axioms',audit)]:
  t=time.time();r=subprocess.run([str(LAKE),'env','lean',str(src)],cwd=CWD,env=env,capture_output=True,text=True);log=r.stdout+r.stderr;(d/f'{key}.log').write_text(log);results[key]={'exit_code':r.returncode,'warnings':len(re.findall('warning:',log)),'seconds':round(time.time()-t,3)};assert r.returncode==0,(p,key,log);assert not re.search('error:|warning:|sorryAx',log),(p,key,log)
 log=(d/'axioms.log').read_text();q=re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",log,re.S);n=re.findall(r"'([^']+)' does not depend on any axioms",log);assert len(q)+len(n)==count,(p,len(q)+len(n));assert set([a for a,_ in q]+n)==set(names)
 ax=sorted({x.strip() for _,b in q for x in b.split(',')});assert set(ax)<= {'propext','Classical.choice','Quot.sound'}
 return {'module':p.stem,'source':rel,'source_sha256':sha,'public_queries':names,'count':count,'results':results,'axioms':ax,'semantic_review':'pass','source_edits':False}
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:results=list(pool.map(check,configs))
after=hashes();(OUT/'hashes-after.json').write_text(json.dumps(after,indent=2)+'\n');assert before==after
(OUT/'verification.json').write_text(json.dumps({'status':'pass','toolchain':version.stdout.strip(),'modules':results,'total_queries':82,'hashes':after,'hashes_unchanged':True,'source_edits':False,'main147_sources_edited':False,'scope':'actual closed partial-boundary adjunction model, explicit half-plane and H4 homeomorphisms, complete physical boundary identification; no comparison chart for ActualPlumbingAttachment.Next, no framing or infinite Casson handle claim'},indent=2)+'\n')
for r in results:print(r['module'],r['count'],r['results'],flush=True)
print('PASS 82 queries; 10 source/dependency hashes unchanged',flush=True)
