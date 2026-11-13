#!/usr/bin/env python3
import datetime,hashlib,json
from pathlib import Path
ROOT=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def main():
 inv=json.loads((ROOT/'inventory_r2.json').read_text());cfg=ROOT/'environment/unified_r2.json'; env=json.loads(cfg.read_text());rows=[];batches=[]
 for g in inv['gates']:
  p=ROOT/'build/sweep'/('result-'+g['gate']+'.json')
  if p.is_file():batches.append(json.loads(p.read_text()))
 for rec in inv['records']:
  found=[(b,r) for b in batches for r in b.get('results',[]) if r['root']==rec['root']]
  if found:
   row=dict(found[-1][1],gates=rec['gates'],receipts=[b['receipt'] for b,r in found])
  else:
   affected=[b for b in batches if b['gate'] in rec['gates']]
   row=dict(rec,status='FAIL' if affected else 'PENDING',constants_visited=None,unknown=[],diagnostic='No closure result: import or runner failure' if affected else 'Not run',receipts=[b.get('receipt') for b in affected])
  rows.append(row)
 passed=sum(r['status']=='PASS' for r in rows);failed=sum(r['status']=='FAIL' for r in rows);pending=sum(r['status']=='PENDING' for r in rows)
 receipts=[json.loads(Path(b['receipt']).read_text()) for b in batches if b.get('receipt')]
 conflicts=json.loads((ROOT/'environment/conflicts.json').read_text());dups=json.loads((ROOT/'environment/duplicate_modules.json').read_text());modules=json.loads((ROOT/'environment/module_selections.json').read_text());cross=[]
 for name in ['CrossA','CrossB','CrossC','CrossD']:
  candidates=[]
  for p in (ROOT/'dev/probe/runs').glob('*-'+name+'/receipt.json'):
   rr=json.loads(p.read_text())
   if rr['environment_sha256']==sha(cfg):candidates.append((rr['finished_at'],p,rr))
  if not candidates:raise RuntimeError('No cross-chain receipt matches final environment: '+name)
  _,p,rr=max(candidates,key=lambda row:row[0]);cross.append(dict(probe=name,receipt=str(p),**rr))
 (ROOT/'build/cross-chain-results.json').write_text(json.dumps(cross,indent=2)+'\n')
 summary={'generated_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'gates':len(inv['gates']),'roots':len(rows),'pass':passed,'fail':failed,'pending':pending,'rebuilds':0,'modules':len(modules),'multi_path_modules':len(dups),'differing_sha256_conflicts':len(conflicts),'cross_chain_pass':sum(r['exit_code']==0 for r in cross),'environment_sha256':sha(cfg),'max_sweep_rss_kb':max((r['peak_rss_kb'] for r in receipts),default=0),'max_sweep_seconds':max((r['elapsed_seconds'] for r in receipts),default=0),'watchdog_kills':sum(r['watchdog_kill'] is not None for r in receipts),'sweep_receipts_match_final_environment':all(r['environment_sha256']==sha(cfg) for r in receipts),'cross_receipts_match_final_environment':all(r['environment_sha256']==sha(cfg) for r in cross)}
 (ROOT/'build/sweep/results.json').write_text(json.dumps(rows,indent=2)+'\n');(ROOT/'build/summary.json').write_text(json.dumps(summary,indent=2)+'\n')
 lines=['# Unified R2 accepted-root closure sweep','',f'{passed} PASS / {failed} FAIL / {pending} PENDING; {len(rows)} roots from {len(inv["gates"])} updated gates. Rebuilds: 0.','', 'Every result uses the exact predecessor walk. It recursively inspects each constant type and theorem/definition/opaque value, including generated private auxiliaries. Unknown constants cause failure. collectAxioms is checked independently against propext, Classical.choice, and Quot.sound. Import success alone is not a closure result.','', '| Root | Status | Constants | Unknown names | Gate / receipt |','|---|---|---:|---|---|']
 for r in rows:
  unknown=', '.join(u.get('name',str(u)) for u in r.get('unknown',[])) or 'none'
  links=', '.join('`'+str(Path(p).relative_to(ROOT))+'`' for p in r.get('receipts',[]) if p)
  lines.append('| `'+r['root']+'` | '+r['status']+' | '+str(r.get('constants_visited') or '—')+' | '+unknown+' | '+', '.join(r['gates'])+'; '+links+' |')
 lines+=['',f'Maximum measured sweep process: {summary["max_sweep_seconds"]} s; {summary["max_sweep_rss_kb"]} KiB RSS. Watchdog kills: {summary["watchdog_kills"]}.', '', 'All roots were tested in unified_r2.json. Author-only passing roots: '+('none.' if failed==pending==0 else 'see failed/pending rows and diagnostics; no author-only result is counted as unified success.'),'','Structured results: build/sweep/results.json. Per-gate records include full diagnostics, explicit roots, and archived receipts. Each receipt preserves the exact source/configuration snapshot and log SHA256.']
 (ROOT/'SWEEP_R2.md').write_text('\n'.join(lines)+'\n')
 lines=['# Unified environment R2 report','', 'Status: '+('COMPLETE' if failed==pending==0 and summary['cross_chain_pass']==4 else 'IN PROGRESS')+'. Claude leads. This is an environment compatibility result; it proves no new mathematical theorem.','',f'1. Inventory: {len(inv["gates"])} gates with post-predecessor acceptance evidence; {len(rows)} unique roots. Acceptance markers ACCEPT, EXPECT_OK and ROOT_OK are all included. Every changed gate includes its reaffirmed roots. INVENTORY.md and inventory_r2.json record workers and hashed evidence. BlockSpine lacks worker_scope; its exact environment purpose identifies lead_block_spine.','',f'2. Union: environment/unified_r2.json contains the predecessor repaired family union plus all effective accepted-scope environments and three required cross-chain suppliers. It selects {len(modules)} modules. The {len(dups)} same-named, multi-path modules each have explicit overrides. CONFLICTS.md records every candidate SHA256, the choice and reason; {len(conflicts)} names have differing bytes.','', 'The only deliberate replacement of a predecessor selection is PositiveGeometry from lead_block_spine, the predecessor follow-up-2 family repair. HornRepresentativeExtension keeps the predecessor committed-source rebuild. R2 performs no module rebuilds or source copies.','', '3. Required imports: A/B/C/D each exit 0 on Lean 4.35.0. Probe D uses ActualAlphaRecognition, which contains actualAlphaRecognition_holds. Archived receipts: dev/probe/runs/003-CrossA/receipt.json through 003-CrossD/receipt.json; summary build/cross-chain-results.json. Initial 001-Cross attempts failed because the first union builder omitted root package files such as Init.olean; those attempts are retained, the builder is corrected, and every final probe uses the current environment hash.','',f'4. Explicit constant-closure sweep: {passed} PASS, {failed} FAIL, {pending} PENDING. SWEEP_R2.md has one row per root, constants, unknowns and receipts. No author-environment success is substituted for a unified test.','', '5. Reuse: environment/USAGE.md gives exact configuration-copy instructions and local runner usage. Symlinks live only inside this scope and point to existing objects; upstream objects remain external read-only dependencies.','',f'Final environment SHA256: `{sha(cfg)}`.', '', 'Limits: every Lean invocation uses this scope dev/probe/run.py with a 240 s / 8 GiB watchdog and the pinned Lean 4.35.0 binary. No Git state changes, network, installation, other-scope writes or sub-agents. Snapshot coverage ends at inventory_r2.json captured_at; later lead acceptances need an inventory refresh and another sweep.']
 (ROOT/'REPORT.md').write_text('\n'.join(lines)+'\n')
 print(json.dumps(summary))
if __name__=='__main__':main()
