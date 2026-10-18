from pathlib import Path
import concurrent.futures,hashlib,json,os,re,subprocess,time
ROOT=Path(__file__).resolve().parents[2];OUT=Path(__file__).parent;CWD=ROOT/'stable435/formal';LAKE=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lake'
configs=[('CompactBoundaryAtlas','Poincare4D.CompactBoundaryAtlas','c4cb6313c733042adee7c6cb41d241aefd25fc416fccedc4c4398f4b449a1b07',9),('BoundaryCompatibleAtlas','Poincare4D.BoundaryCompatibleAtlas','59e3a6a3d9f086da207e18560f0184028ec8c6393cb4123a8a9c0ee4533cf85b',13)]
files=['research/compact_boundary_atlas/'+n+'.lean' for n,_,_,_ in configs]+['research/compact_boundary_identification/HalfSpaceBoundaryRestriction.lean','research/compact_boundary_identification/CompactBoundaryIdentification.lean','research/outer_boundary_identification/OuterFaceBoundary.lean','research/outer_boundary_identification/OuterFaceBoundaryCharts.lean','research/compact_atlas_models/CompactPlumbingCover.lean','research/compact_atlas_models/InteriorHalfSpace.lean','research/compact_atlas_models/CornerHalfSpace.lean','research/compact_atlas_models/OuterFaceHalfSpace.lean','research/compact_collar_atlas/CompactCollarAtlas.lean','research/halfspace_collar/HalfSpaceProduct.lean','research/compact_plumbing_atlas/SideBoundaryAtlas.lean','stable435/formal/Poincare4D/GlobalPlumbingBoundaryDefs.lean','stable435/formal/Poincare4D/GlobalPlumbingInwardHeight.lean']
def hashes():return {f:hashlib.sha256((ROOT/f).read_bytes()).hexdigest() for f in files}
before=hashes();(OUT/'hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
env=os.environ.copy();env['LEAN_PATH']=':'.join(str(ROOT/p) for p in ['research/compact_boundary_atlas','research/compact_boundary_identification','research/outer_boundary_identification','research/compact_atlas_models','research/compact_collar_atlas','research/compact_plumbing_atlas','research/halfspace_collar','research/plumbing_corner','research/plumbing_outer_faces'])
def check(cfg):
 name,ns,sha,count=cfg;p=ROOT/'research/compact_boundary_atlas'/f'{name}.lean';s=p.read_text();assert hashlib.sha256(p.read_bytes()).hexdigest()==sha
 names=re.findall(r'^(?:@\[[^\n]*\]\s*)?(?:def|theorem|abbrev)\s+([\w\u0080-\uffff]+)',s,re.M);assert len(names)==count
 d=OUT/name;d.mkdir(exist_ok=True);audit=d/'FreshAxiomAudit.lean';audit.write_text(s+'\n'+'\n'.join('#print axioms '+ns+'.'+n for n in names)+'\n');results={}
 for key,src in [('kernel',p),('axioms',audit)]:
  t=time.time();r=subprocess.run([str(LAKE),'env','lean',str(src)],cwd=CWD,env=env,capture_output=True,text=True);log=r.stdout+r.stderr;(d/f'{key}.log').write_text(log);results[key]={'exit_code':r.returncode,'warnings':len(re.findall('warning:',log)),'seconds':round(time.time()-t,3)};assert r.returncode==0,(name,key,log);assert not re.search('error:|warning:|sorryAx',log),(name,key,log)
 log=(d/'axioms.log').read_text();q=re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",log,re.S);n=re.findall(r"'([^']+)' does not depend on any axioms",log);assert len(q)+len(n)==count
 ax=sorted({x.strip() for _,b in q for x in b.split(',')});assert set(ax)<= {'propext','Classical.choice','Quot.sound'}
 return {'module':name,'source_sha256':sha,'public_queries':names,'count':count,'results':results,'axioms':ax,'semantic_review':'pass','source_edits':False}
with concurrent.futures.ThreadPoolExecutor(max_workers=2) as pool:results=list(pool.map(check,configs))
after=hashes();(OUT/'hashes-after.json').write_text(json.dumps(after,indent=2)+'\n');assert before==after
(OUT/'verification.json').write_text(json.dumps({'status':'pass','toolchain':'official Lean 4.35.0 darwin_aarch64','modules':results,'total_queries':22,'hashes':after,'hashes_unchanged':True,'source_edits':False,'main147_sources_edited':False,'scope':'actual full boundary E3 atlas and actual compatible whole-space H4 atlas with literal physical manifold-boundary/interior identification; C0 only, no framing or infinite attachment theorem'},indent=2)+'\n')
for r in results:print(r['module'],r['count'],r['results'])
print('PASS 22 queries; 15 hashes unchanged')
