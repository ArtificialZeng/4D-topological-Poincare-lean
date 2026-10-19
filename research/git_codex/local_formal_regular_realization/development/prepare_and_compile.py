from pathlib import Path
import json,re,hashlib,os,subprocess
W=Path(__file__).resolve().parent.parent;B=W.parent
L=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182');C=L/'research/terminal_codex_wave_20261018/proper_flow_review/resume-007';P=B/'parametric_manifold_embedding_peer'
read=lambda p:json.loads(Path(p).read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
bank=read(P/'evidence/inherited-source-object-pairs.json');idx=read(C/'canonical-actual-loader.json');hs=read(C/'canonical-unchanged-inputs.json')
def imports(s):
 out=[];d=0;i=0
 while i<len(s):
  if s[i:i+2]=='/-':d+=1;i+=2
  elif d and s[i:i+2]=='-/':d-=1;i+=2
  elif d:
   if s[i]=='\n':out.append('\n')
   i+=1
  elif s[i:i+2]=='--':
   j=s.find('\n',i);i=len(s) if j<0 else j
  else:out.append(s[i]);i+=1
 result=[]
 for line in ''.join(out).splitlines():
  line=line.strip()
  if not line or line in {'module','prelude'}:continue
  mt=re.fullmatch(r'(?:(?:public|meta) )*import\s+(?:all\s+)?(.+)',line)
  if mt:result+=mt.group(1).split()
  else:break
 return result
new={};visited=set()
def visit(m):
 if m in visited:return
 visited.add(m)
 if m in bank:
  src=Path(bank[m]['source'])
 else:
  assert m in idx,('not accepted canonical index',m)
  row=idx[m];obj=Path(row['physical_object'])
  if '/.lake/build/lib/lean/' in str(obj):
   src=Path(str(obj).split('/.lake/build/lib/lean/')[0])/Path(m.replace('.','/')).with_suffix('.lean')
  else:
   tail='/'+m.replace('.','/')+'.lean'
   candidates=[Path(p) for p in hs if p.endswith(tail) and '/toolchains/' in p and '/src/lean/' in p]
   assert len(candidates)==1,('no unique frozen toolchain source',m,candidates)
   src=candidates[0]
  assert str(src) in hs,('no accepted source hash',m,str(src))
  assert sha(src)==hs[str(src)] and sha(obj)==row['sha256'],m
  new[m]={'source':str(src),'source_sha256':hs[str(src)],'physical_object':str(obj),'sha256_before':row['sha256'],'role':'ACCEPTED860_ADDITIONAL_SOURCE_MAIN_NOT_FRESH'}
 for n in imports(src.read_text()):visit(n)
visit('Poincare4D.Freedman.Smoothing.OpenImmersion.ActualLocalImmersion')
for m in bank:visit(m)
old={m:dict(r) for m,r in bank.items()}
for src,h in read(P/'SOURCE_FREEZE.json')['sources'].items():
 m=Path(src).stem;obj=Path(read(P/'evidence/actual-loader.json')[m]).resolve()
 old[m]={'source':src,'source_sha256':h,'physical_object':str(obj),'sha256_before':sha(obj),'role':'EXACT_PARAMETRIC_PEER_TARGET'}
O=W/'development/exact-import-overlay-3';O.mkdir(exist_ok=False)
links={}
records={}
for m,row in sorted({**old,**new}.items()):
 obj=Path(row['physical_object']);src=Path(row['source'])
 assert sha(obj)==row['sha256_before'] and sha(src)==row['source_sha256'],m
 link=O/Path(m.replace('.','/')).with_suffix('.olean');link.parent.mkdir(parents=True,exist_ok=True);link.symlink_to(obj)
 records[m]={**row,'selected_object':str(link)}
 links[str(link)]={'target':str(obj),'sha256':sha(obj)}
 for suffix in ['.olean.server','.olean.private','.ir','.ir.sig','.ilean']:
  companion=obj.with_suffix(suffix)
  if companion.exists():
   extra=link.with_suffix(suffix);extra.symlink_to(companion)
   h=sha(companion)
   if str(companion) in hs:assert h==hs[str(companion)],str(companion)
   links[str(extra)]={'target':str(companion),'sha256':h,
    'matches_accepted_canonical_index':str(companion) in hs}

(W/'development/exact-import-overlay-provenance.json').write_text(json.dumps(records,indent=2)+'\n')
(W/'development/overlay-link-bindings.json').write_text(json.dumps(links,indent=2)+'\n')
(W/'development/additional-canonical-modules.json').write_text(json.dumps(new,indent=2)+'\n')
cfg=read(P/'evidence/environment.json');cfg.update(cwd=str(W),LEAN_PATH=':'.join([str(W/'development/objects'),str(O)]),scope='DEVELOPMENT exact reused import overlay, no library rebuilt')
(W/'development/environment.json').write_text(json.dumps(cfg,indent=2)+'\n')
env=dict(os.environ);env['LEAN_PATH']=cfg['LEAN_PATH']
cmd=[cfg['tool'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(W),str(W/'LocalFormalRegularRealization.lean'),'-o',str(W/'development/objects/LocalFormalRegularRealization.olean')]
r=subprocess.run(cmd,cwd=W,env=env,text=True,capture_output=True,timeout=300)
(W/'development/local-06.log').write_text(r.stdout+r.stderr)
print('additional accepted modules',len(new),'overlaymains',len(records))
print('exit',r.returncode);print(r.stdout+r.stderr)
