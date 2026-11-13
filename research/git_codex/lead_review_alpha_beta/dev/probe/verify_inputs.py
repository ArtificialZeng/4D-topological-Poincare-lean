from pathlib import Path
import hashlib,json
R=Path(__file__).resolve().parents[2]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
packages=[('alpha',Path('/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_actual_alpha_design'),R/'ideal_side', ['ActualAlphaTreeTarget','ActualAlphaRecognitionTarget','ActualAlphaDesignQuotientTarget','ActualAlphaSanity']),('beta',Path('/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_beta_design'),R,['ActualBetaDecomposition','ActualBetaRecognitionTarget','ActualBetaCommonQuotientTarget'])]
rows=[];frozen=[]
for side,S,local,modules in packages:
 for line in (S/'TARGET_FREEZE.sha256').read_text().splitlines():
  h,n=line.split(maxsplit=1);assert sha(S/n)==h
  frozen.append({'side':side,'source':str(S/n),'sha256':h})
 paths=json.loads((local/'environment/environment.json').read_text())['LEAN_PATH'].split(':')
 for m in modules:
  p=sorted((S/'build').glob(m+'-*.json'))[-1];d=json.loads(p.read_text())
  assert d['exit_code']==0 and d['watchdog_kill'] is None
  assert sha(S/'source'/(m+'.lean'))==d['source_sha256']==d['source_sha256_after']
  assert sha(Path(d['source_snapshot']))==d['source_snapshot_sha256']==d['source_sha256']
  assert sha(Path(d['olean_path']))==d['olean_sha256']
  assert sha(Path(d['log_path']))==d['log_sha256']
  obj=next(Path(q)/(m+'.olean') for q in paths if (Path(q)/(m+'.olean')).is_file())
  assert sha(obj)==d['olean_sha256']
  rows.append({'side':side,'module':m,'source_sha256':d['source_sha256'],'receipt':str(p),'exit':0,'selected_object':str(obj),'object_sha256':d['olean_sha256']})
paths=json.loads((R/'environment/environment.json').read_text())['LEAN_PATH'].split(':')
oldobj=next(Path(q)/'PlacementGeometry.olean' for q in paths if (Path(q)/'PlacementGeometry.olean').is_file())
oldroot=Path('/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract')
oldreceipt=json.loads((oldroot/'build/PlacementGeometry-001.json').read_text())
assert sha(oldobj)==oldreceipt['olean_sha256']
assert sha(Path(oldreceipt['source_snapshot']))==oldreceipt['source_snapshot_sha256']
dependency={'selected_object':str(oldobj),'object_sha256':sha(oldobj),
 'source_snapshot':oldreceipt['source_snapshot'],'snapshot_sha256':oldreceipt['source_snapshot_sha256'],
 'current_source_sha256':sha(oldroot/'source/PlacementGeometry.lean')}
result={'frozen_targets':frozen,'module_bindings':rows,'beta_archived_dependency':dependency}
(R/'dev/probe/INPUT_CHECKS.json').write_text(json.dumps(result,indent=2)+'\n')
print('Freeze checks',len(frozen),'receipt and selected object bindings',len(rows),'all pass')
