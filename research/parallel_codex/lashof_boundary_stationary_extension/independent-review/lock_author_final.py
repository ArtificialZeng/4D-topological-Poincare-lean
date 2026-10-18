"""Read only the author's immutable final checkpoint before independent fresh2."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parent;A=W.parent;ROOT=W.parents[3]
read=lambda p:json.loads(Path(p).read_text())
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
rel=lambda p:str(Path(p).absolute().relative_to(ROOT))
finals=[A/n for n in ['FINAL_FREEZE.json','FINAL_ARTIFACT_FREEZE.json']if(A/n).is_file()]
assert len(finals)==1,('author final checkpoint not present',finals)
f=read(finals[0]);rows=f.get('files',f.get('artifacts',{}));assert rows
vfile=A/'verification.json'
if not vfile.exists():vfile=A/'evidence/verification.json'
v=read(vfile);assert v.get('pass',v.get('pass_result',False))is True
assert v['fresh_whole_sources']==2 and v['all_compiled_declarations']==2
files={}
for name,d in rows.items():
 h=d['sha256']if isinstance(d,dict)else d
 p=Path(name)
 if not p.is_absolute():p=ROOT/p if p.parts[0]in ['research','stable435','toolchains']else A/p
 assert 'independent-review'not in p.parts,('author freeze must not include independent outputs',str(p))
 assert p.is_file()and sha(p)==h,('author final drift',str(p))
 files[rel(p)]=h
for p in [finals[0],vfile,A/'REPORT.md',A/'HANDOFF.md',A/'SOURCE_FREEZE.json']:
 assert p.is_file();files[rel(p)]=sha(p)
s=read(A/'SOURCE_FREEZE.json')['sources'];initial=read(W/'REVIEW_INPUTS.json')['sources'];assert s==initial
for d in s.values():assert sha(ROOT/d['source'])==d['sha256']
out=dict(status='AUTHOR_FINAL_FROZEN_AND_CHECKED',mathematical_author='proper_joint_review',
 source_hashes=s,verification=rel(vfile),verification_sha256=sha(vfile),
 author_final_freeze=rel(finals[0]),author_final_freeze_sha256=sha(finals[0]),
 author_artifact_count=len(rows),files=files,
 author_target_objects_not_loaded_or_reused=True,write_scope='independent-review only')
(W/'AUTHOR_INPUT_LOCK.json').write_text(json.dumps(out,indent=2,ensure_ascii=False)+'\n')
print('Author final locked',len(rows),'artifacts',flush=True)
