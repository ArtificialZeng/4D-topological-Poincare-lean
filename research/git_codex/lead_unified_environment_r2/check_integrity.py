#!/usr/bin/env python3
"""Verify acceptance snapshot, union targets and exact selected-family overrides."""
import hashlib,json,os,re
from pathlib import Path
ROOT=Path(__file__).resolve().parent
PRE=Path('/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_unified_environment')
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def main():
 errors=[];env=json.loads((ROOT/'environment/unified_r2.json').read_text());inv=json.loads((ROOT/'inventory_r2.json').read_text());sels=json.loads((ROOT/'environment/module_selections.json').read_text());dups=json.loads((ROOT/'environment/duplicate_modules.json').read_text())
 assert sha(ROOT/'walk.lean')==sha(PRE/'walk.lean')
 assert (ROOT/'environment/environment.json').read_bytes()==(ROOT/'environment/unified_r2.json').read_bytes()
 for d in dups:
  o=env['selection_overrides'].get(d['module'])
  if not o or o['path']!=d['selected_path'] or o['sha256']!=d['selected_sha256']:errors.append('override '+d['module'])
 links=0
 for parent,dirs,files in os.walk(ROOT/'union_r2'):
  for name in files:
   p=Path(parent)/name;links+=1
   if not p.is_symlink() or not p.is_file():errors.append('broken/non-symlink '+str(p))
 for mod,choice in sels.items():
  p=ROOT/'union_r2'/Path(*mod.split('.')).with_suffix('.olean')
  if p.resolve()!=Path(choice['path']).resolve():errors.append('selection '+mod)
 worker_count=0;missing=[];variants={m:{v['path']} for m,v in sels.items()}
 for d in dups:variants[d['module']].update(v['path'] for v in d['variants'])
 for g in inv['gates']:
  if sha(g['environment'])!=g['environment_sha256']:errors.append('changed gate environment '+g['gate'])
  for p,h in g['sources'].items():
   if sha(p)!=h:errors.append('changed gate source '+p)
  for log in g['delta_logs']:
   if sha(log['path'])!=log['sha256']:errors.append('changed log '+log['path'])
  root=Path(g['worker_scope'])/'objects'
  for p in root.rglob('*.olean'):
   worker_count+=1;mod='.'.join(p.relative_to(root).with_suffix('').parts)
   if str(p.resolve()) not in variants.get(mod,set()):missing.append(str(p))
 if missing:errors.append('missing worker candidates: '+str(len(missing)))
 lead=Path('/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept')
 now={str(p):sha(p) for p in lead.glob('*/build/*.log') if re.search(r'^(ACCEPT|EXPECT_OK|ROOT_OK)\s+',p.read_text(),re.M)}
 drift=[p for p,h in now.items() if inv['observed_acceptance_logs'].get(p)!=h]
 result={'environment_sha256':sha(ROOT/'environment/unified_r2.json'),'modules':len(sels),'symlinks':links,'duplicate_overrides':len(dups),'worker_objects_checked':worker_count,'missing_worker_candidates':len(missing),'walk_sha256':sha(ROOT/'walk.lean'),'errors':errors,'acceptance_snapshot_drift':drift,'status':'PASS' if not errors else 'FAIL'}
 (ROOT/'build/integrity.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps({k:(len(v) if isinstance(v,list) else v) for k,v in result.items()}))
 if errors:raise SystemExit(1)
if __name__=='__main__':main()
