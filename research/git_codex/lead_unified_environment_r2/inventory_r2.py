#!/usr/bin/env python3
import datetime, hashlib, json, re
from pathlib import Path
ROOT=Path(__file__).resolve().parent
PRE=Path('/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_unified_environment')
LEAD=Path('/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept')
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def main():
 old=json.loads((PRE/'build/sweep/inventory.json').read_text())
 oldev=old['evidence_sha256']; gates=[]; records={}; observed={}
 for env in sorted(LEAD.glob('*/environment/environment.json')):
  gate=env.parent.parent; cfg=json.loads(env.read_text()); delta=[]; all_lines=[]
  for log in sorted(gate.glob('build/*.log')):
   matches=re.findall(r'^(ACCEPT|EXPECT_OK|ROOT_OK)\s+([^\s:]+)',log.read_text(),re.M)
   if matches:
    digest=sha(log); observed[str(log)]=digest
    if oldev.get(str(log))!=digest: delta.append({'path':str(log),'sha256':digest,'markers':matches})
    all_lines.extend(matches)
  if not delta: continue
  worker=cfg.get('worker_scope'); reason='environment.worker_scope'
  if not worker:
   m=re.search(r'Lead acceptance gate for (\S+)',cfg.get('purpose',''))
   if not m: raise RuntimeError('Missing worker scope: '+str(env))
   worker=m.group(1);reason='environment.purpose (worker_scope absent)'
  sources=list(sorted(gate.glob('source/*.lean')))
  imports=sorted({m for s in sources for line in re.findall(r'^import\s+([^\n]+)',s.read_text(),re.M) for m in line.split() if not m.startswith('--')})
  row={'gate':gate.name,'worker_scope':worker,'worker_scope_evidence':reason,'environment':str(env),'environment_sha256':sha(env),'imports':imports,'sources':{str(s):sha(s) for s in sources},'delta_logs':delta}
  gates.append(row)
  # Every accepted marker in an updated gate is included, including reaffirmations.
  for marker,root in all_lines:
   record=records.setdefault(root,{'root':root,'gates':[]})
   if gate.name not in record['gates']:record['gates'].append(gate.name)
 result={'captured_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'baseline_inventory':str(PRE/'build/sweep/inventory.json'),'baseline_sha256':sha(PRE/'build/sweep/inventory.json'),'delta_rule':'acceptance log absent from predecessor evidence or with changed SHA256; include every marked root in each updated gate','gates':gates,'records':list(records.values()),'observed_acceptance_logs':observed}
 (ROOT/'inventory_r2.json').write_text(json.dumps(result,indent=2)+'\n')
 lines=['# Round 2 acceptance inventory','',f'{len(gates)} updated gates, {len(records)} unique roots.','',result['delta_rule']+'.','', '| Gate | Worker scope | Roots |','|---|---|---|']
 for g in gates:lines.append('| '+g['gate']+' | `'+g['worker_scope']+'` | '+str(sum(g['gate'] in r['gates'] for r in records.values()))+' |')
 lines+=['','BlockSpine worker_scope is absent; its exact environment purpose identifies lead_block_spine. All evidence paths and SHA256s are in inventory_r2.json.']
 (ROOT/'INVENTORY.md').write_text('\n'.join(lines)+'\n')
 with (ROOT/'HANDOFF.md').open('a') as f:f.write(f'\nStep 2: Acceptance inventory frozen at {result["captured_at"]}: {len(gates)} updated gates, {len(records)} unique roots. Evidence and scope paths in inventory_r2.json / INVENTORY.md. No rebuilds.\n')
 print('Inventory:',len(gates),'gates;',len(records),'unique roots;',len(observed),'marked logs observed')
if __name__=='__main__':main()
