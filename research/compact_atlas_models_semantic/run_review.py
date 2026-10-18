from pathlib import Path
import concurrent.futures,hashlib,json,os,re,subprocess,time
ROOT=Path(__file__).resolve().parents[2]
OUT=Path(__file__).parent
CWD=ROOT/'stable435/formal'
LAKE=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lake'
configs=[('InteriorHalfSpace','Poincare4D.InteriorHalfSpace','b46c0581809c03c3b6277b14a4810f09a94f7469184a4734d86c7504f1a3f1e7',34),('CornerHalfSpace','Poincare4D.CompactAtlasModels','7e0a226394f6c9e73ae0a5bc1649b1c550f1d4c29db7a63b31d447693d10161d',None),('CompactPlumbingCover','Poincare4D.CompactPlumbingCover','15aceeca8ce87893116e96bfdd9a04cb78f49154cd0bf04b49d020a2843e1632',2)]
files=[f'research/compact_atlas_models/{c[0]}.lean' for c in configs]+['research/halfspace_collar/HalfSpaceProduct.lean','research/plumbing_corner/OuterCornerChart.lean','research/plumbing_corner/QuadrantHalfPlane.lean','research/plumbing_corner/RadialDeficitWindow.lean','stable435/formal/Poincare4D/GlobalPlumbingInteriorAtlas.lean','stable435/formal/Poincare4D/GlobalPlumbingInterior.lean','stable435/formal/Poincare4D/GlobalPlumbingBoundaryDefs.lean','stable435/formal/Poincare4D/GlobalPlumbingInwardHeight.lean']
def hashes():return {f:hashlib.sha256((ROOT/f).read_bytes()).hexdigest() for f in files}
before=hashes()
(OUT/'hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
env=os.environ.copy();env['LEAN_PATH']=':'.join(str(ROOT/p) for p in ['research/halfspace_collar','research/plumbing_corner'])
def check(c):
 name,ns,expected,count=c;p=ROOT/'research/compact_atlas_models'/f'{name}.lean';s=p.read_text();sha=hashlib.sha256(p.read_bytes()).hexdigest();assert sha==expected
 names=re.findall(r'^(?:@\[[^\n]*\]\s*)?(?:def|theorem|abbrev)\s+([\w\u0080-\uffff]+)',s,re.M)
 if count is not None:assert len(names)==count,(name,len(names))
 d=OUT/name;d.mkdir(exist_ok=True);audit=d/'FreshAxiomAudit.lean';audit.write_text(s+'\n'+'\n'.join('#print axioms '+ns+'.'+n for n in names)+'\n')
 results={}
 for key,src in [('kernel',p),('axioms',audit)]:
  t=time.time();r=subprocess.run([str(LAKE),'env','lean',str(src)],cwd=CWD,env=env,capture_output=True,text=True);log=r.stdout+r.stderr;(d/f'{key}.log').write_text(log);results[key]={'exit_code':r.returncode,'warnings':len(re.findall('warning:',log)),'seconds':round(time.time()-t,3)};assert r.returncode==0,(name,key,log);assert not re.search('warning:|sorryAx|error:',log),(name,key,log)
 log=(d/'axioms.log').read_text();q=re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",log,re.S);n=re.findall(r"'([^']+)' does not depend on any axioms",log);assert len(q)+len(n)==len(names)
 ax=sorted({x.strip() for _,b in q for x in b.split(',')});assert set(ax)<= {'propext','Classical.choice','Quot.sound'}
 return {'source':str(p.relative_to(ROOT)),'source_sha256':sha,'namespace':ns,'public_queries':names,'count':len(names),'results':results,'axioms':ax,'source_edits':False,'semantic_result':'pass'}
with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:results=list(pool.map(check,configs))
after=hashes();(OUT/'hashes-after.json').write_text(json.dumps(after,indent=2)+'\n');assert before==after
meta={'status':'pass','toolchain':'official Lean 4.35.0 darwin_aarch64','modules':results,'source_dependency_hashes':after,'hashes_unchanged':True,'main_135_sources_edited':False,'full_endpoint_or_whole_compact_atlas_claimed':False}
(OUT/'verification.json').write_text(json.dumps(meta,indent=2)+'\n')
for r in results:print(r['source'],r['count'],r['results'])
print('PASS',sum(r['count'] for r in results),'queries; 11 hashes unchanged')
