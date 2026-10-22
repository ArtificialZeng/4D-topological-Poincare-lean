from pathlib import Path
import hashlib,json,shutil
r=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
paths=[Path(p) for p in json.loads((r/'environment/environment.json').read_text())['LEAN_PATH'].split(':')]
pins=r/'SUPPLIER_PINS.json';a=json.loads(pins.read_text());old=r/'evidence/SUPPLIER_PINS-checkpoint01.json'
if not old.exists():shutil.copyfile(pins,old)
entries=[(Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/raw_interval_corner_pieces'),'RawIntervalNormalFrame'),(Path('/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/whole_whitney_collar'),'SourceCornerPullback'),(Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_whitney_boundary_framing_spec'),'WhitneyBoundaryFrameTarget'),(Path('/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/actual_whitney_circle_filling'),'WhitneyCircleGeometry')]
for scope,m in entries:
 if any(p['module']==m for p in a['api']):continue
 src=scope/'source'/(m+'.lean');obj=next(p/(m+'.olean') for p in paths if (p/(m+'.olean')).exists());matches=[]
 for p in (scope/'build').glob(m+'-*.json'):
  j=json.loads(p.read_text())
  if j.get('exit_code')==0 and j.get('source_sha256')==sha(src) and j.get('olean_sha256')==sha(obj):matches.append((p,j))
 receipt,j=max(matches,key=lambda x:x[0].name);dst=r/'evidence/suppliers'/m;dst.mkdir(parents=True,exist_ok=True);captured={}
 for key,f in [('source',src),('receipt',receipt),('log',Path(j['log_path']))]:
  q=dst/f.name
  if q.exists():assert sha(q)==sha(f)
  else:shutil.copyfile(f,q)
  captured[key]={'path':str(q),'sha256':sha(q)}
 a['api'].append(dict(module=m,source=str(src),source_sha256=sha(src),object=str(obj),object_sha256=sha(obj),receipt=str(receipt),receipt_sha256=sha(receipt),captured=captured))
pins.write_text(json.dumps(a,indent=2)+'\n');print('PINNED',len(a['api']),'source-bound supplier APIs')
