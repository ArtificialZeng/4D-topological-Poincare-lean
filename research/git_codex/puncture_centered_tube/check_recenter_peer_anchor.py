"""Read-only postcheck of the already-selected recenter object's nonauthor root receipt."""
from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parent;ROOT=W.parents[2];P=W.parent/'anchored_tube_recenter_peer';sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();read=lambda p:json.loads(Path(p).read_text())
f=P/'FINAL_REVIEW_FREEZE.json';assert sha(f)=='320806709e72f85ca5baa7a32b20f0feb128f32da60281214996f8065f7e3560'
v=read(P/'verification.json');r=read(W/'evidence/inherited-source-object-pairs.json')['AnchoredTubeRecenter']
assert v['kernel_receipt']==r['origin'] and sha(v['kernel_receipt'])==v['kernel_receipt_sha256']
assert v['source_sha256']==r['source_sha256'] and v['all_owned']==15 and v['zero_diagnostics'] and v['strict_native_safety'] and v['transitive_standard_three_only']
locks={str(f):sha(f)}
for name,row in read(f)['files'].items():
 p=ROOT/name;expected=row['sha256'] if isinstance(row,dict) else row;assert sha(p)==expected,(name,sha(p),expected);locks[str(p)]=expected
assert sha(r['physical_object'])==r['object_sha256']
assert sha(r['source'])==r['source_sha256']
for p,h in locks.items():assert sha(p)==h
out={'status':'SELECTED_RECENTER_MATCHES_ROOT_NONAUTHOR_SOURCE_REVIEW_AND_FRESH_RECEIPT','source':r['source'],'source_sha256':r['source_sha256'],'selected_main':r['physical_object'],'object_sha256':r['object_sha256'],'root_peer_final':str(f),'root_peer_final_sha256':sha(f),'before_and_after_hashes':locks,'target_recompiled':False,'formal_gate_unmodified':True}
(W/'evidence/recenter-root-peer-anchor.json').write_text(json.dumps(out,indent=2)+'\n');print(out['status'],len(locks))
