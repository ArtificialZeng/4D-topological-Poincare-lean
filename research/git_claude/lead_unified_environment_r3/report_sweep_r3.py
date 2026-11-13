#!/usr/bin/env python3
"""Aggregate build/sweep_r3/results.json into SWEEP_R3.md."""
import json
from pathlib import Path
ROOT=Path(__file__).resolve().parent
d=json.loads((ROOT/'build/sweep_r3/results.json').read_text())
rows=[];unres=[]
for b in d['ran']:
    for tag,r in b['roots']:
        res=b['results'].get(r)
        if res: rows.append((b['tag'],tag,r,res['status'],res['constants_visited'],sorted({u['name'] for u in res['unknown']}),Path(b['receipt']).parent.name))
        else: unres.append((b['tag'],tag,r,'batch exit %s: %s'%(b['exit_code'],'; '.join(e.split('error: ')[-1] for e in b['errors'])) if b['exit_code'] else 'root not in environment'))
for b in d['skipped']:
    for tag,r in b['roots']: unres.append((b['tag'],tag,r,'imports absent from unified_r3: '+', '.join(b['missing_imports'][:6])+(' …' if len(b['missing_imports'])>6 else '')))
P=[x for x in rows if x[3]=='PASS'];F=[x for x in rows if x[3]!='PASS']
uniq=lambda xs:len({x[2] for x in xs})
L=['# SWEEP_R3 — accepted roots under unified_r3','',
 'Source: every `ACCEPT` / `EXPECT_OK` / `ROOT_OK` line of `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept/*/build/*.log`. '
 'One probe per log (its source snapshot imports + unchanged `walk.lean` + `checkRoots`), environment `environment/unified_r3.json`, runner `dev/probe/run.py`. '
 'A log is swept iff all its imports are modules of unified_r3. Raw data: `build/sweep_r3/results.json`; script `sweep_r3.py`; this file by `report_sweep_r3.py`.','',
 f'**Totals:** {len(rows)+len(unres)} (log, root) entries ({uniq(rows+unres)} distinct roots). Swept {len(rows)} entries ({uniq(rows)} distinct roots): '
 f'**PASS {len(P)} ({uniq(P)} distinct), FAIL {len(F)}**. Not resolvable in unified_r3: {len(unres)} entries ({uniq(unres)} distinct roots). '
 f'Unknown constants reached by any swept root: {sorted({n for x in rows for n in x[5]}) or "none"}.','',
 '## Swept roots','','| Log | Tag | Root | Status | Constants | Unknown | Probe run |','|---|---|---|---|---|---|---|']
for x in rows: L.append(f'| {x[0]} | {x[1]} | `{x[2]}` | {x[3]} | {x[4]} | {", ".join(x[5]) or "—"} | {x[6]} |')
L+=['','## Not resolvable in unified_r3 (not swept)','','| Log | Tag | Root | Reason |','|---|---|---|---|']
for x in unres: L.append(f'| {x[0]} | {x[1]} | `{x[2]}` | {x[3]} |')
(ROOT/'SWEEP_R3.md').write_text('\n'.join(L)+'\n')
print('entries',len(rows)+len(unres),'swept',len(rows),'PASS',len(P),'FAIL',len(F),'distinct swept',uniq(rows),'distinct pass',uniq(P),'unresolved',len(unres),'distinct unresolved',uniq(unres),'distinct total',uniq(rows+unres))
