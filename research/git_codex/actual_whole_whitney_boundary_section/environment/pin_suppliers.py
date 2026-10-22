from pathlib import Path
import hashlib,json,shutil
r=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
a=json.loads((r/'environment/environment.json').read_text());paths=[Path(p) for p in a['LEAN_PATH'].split(':')]
desk=Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex')
c=Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex')
me=Path('/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex')
entries=[(desk/'actual_zero_corner_sign_constancy','ZeroCornerSignConsumer'),(desk/'actual_zero_corner_lower_determinant','ZeroCornerDeterminant'),(desk/'actual_one_corner_lower_coefficient','OneCornerLowerContinuity'),(desk/'actual_lower_whitney_representative','LowerZeroCornerCoefficient'),(desk/'canonical_sphere_arc_normal','CanonicalSphereNormalSmooth'),(desk/'actual_open_edge_whitney_class','OriginalOpenEdgeFinal'),(desk/'actual_open_edge_whitney_class','WholeCornerWhitneyBridge'),(c/'same_rich_collar_generic_disk','SameRichConsumers'),(me/'actual_normal_quotient_bundle','NormalBundleConsumers')]
out=[]
for scope,m in entries:
 src=scope/'source'/(m+'.lean');obj=next(p/(m+'.olean') for p in paths if (p/(m+'.olean')).exists())
 assert obj==scope/'objects'/(m+'.olean'),(m,obj)
 matches=[]
 for p in (scope/'build').glob(m+'-*.json'):
  j=json.loads(p.read_text())
  if j['exit_code']==0 and j['source_sha256']==sha(src) and j.get('olean_sha256')==sha(obj):matches.append((p,j))
 receipt,j=max(matches,key=lambda x:x[0].name)
 dst=r/'evidence/suppliers'/m;dst.mkdir(parents=True,exist_ok=True);captured={}
 for name,f in [('source',src),('receipt',receipt),('log',Path(j['log_path']))]:
  p=dst/f.name
  if p.exists():assert sha(p)==sha(f)
  else:shutil.copyfile(f,p)
  captured[name]={'path':str(p),'sha256':sha(p)}
 out.append(dict(module=m,source=str(src),source_sha256=sha(src),object=str(obj),object_sha256=sha(obj),receipt=str(receipt),receipt_sha256=sha(receipt),captured=captured))
p=r/'SUPPLIER_PINS.json';assert not p.exists();p.write_text(json.dumps({'api':out,'note':'Only named true APIs; first-resolution objects and actual matching successful source receipts. No Git or reference hashes queried.'},indent=2)+'\n');print('PINNED',len(out),'supplier API receipts')
