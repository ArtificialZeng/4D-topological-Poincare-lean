from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,re
r=Path(__file__).resolve().parents[2]
hashof=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
mods=['OriginalAccumulatedCapFingerStepTarget','OriginalAccumulatedCapFingerStepLiteral','OriginalAccumulatedCapFingerIterationTarget']
assert {p.stem for p in (r/'source').glob('*.lean')}==set(mods)
e=read(r/'environment/environment.json');parent=Path(e['parent_environment']['path']).parent.parent
pe=read(parent/'environment/environment.json')
assert hashof(parent/'environment/environment.json')==e['parent_environment']['sha256']
assert e['LEAN_PATH'].split(':')==[str(r/'objects'),str(parent/'objects'),*pe['LEAN_PATH'].split(':')]
for k in ['lean','watchdog','explicit_module_aliases','compatibility_overlay_sha256']:assert e[k]==pe[k]
assert (r/'environment/build.py').read_bytes()==(parent/'environment/build.py').read_bytes()
assert e['watchdog']['timeout_seconds']==240 and e['watchdog']['rss_limit_bytes']==8589934592

def bind(a):
 assert a['source_sha256']==a['source_sha256_after']==a['source_snapshot_sha256']==hashof(a['source_snapshot'])
 assert a['log_sha256']==hashof(a['log_path'])
 assert a['environment_sha256']==a['environment_sha256_after']==hashof(a['environment_snapshot'])
 return a
probes=[dict(path=str(p),sha256=hashof(p),**bind(read(p))) for p in sorted((r/'dev/probe').glob('*-*.json'))]
assert probes[0]['module']=='ImportProbe' and probes[0]['exit_code']==0
assert all(a['started_at']>=probes[0]['finished_at'] for a in probes[1:])
attempts=[dict(path=str(p),sha256=hashof(p),**bind(read(p))) for p in sorted((r/'build').glob('*.json'))]
accepted=[]
for m in mods:
 src=r/'source'/(m+'.lean'); obj=r/'objects'/(m+'.olean')
 rows=[a for a in attempts if a['module']==m]
 assert sum(a['exit_code']!=0 for a in rows)<3
 a=next(a for a in reversed(rows) if a['exit_code']==0 and a['source_sha256']==hashof(src))
 assert a['raw_exit_code']==0 and not a['watchdog_reason']
 assert a['olean_sha256']==hashof(obj) and Path(a['olean_path'])==obj
 assert a['environment_sha256']==hashof(r/'environment/environment.json')
 assert a['wrapper_sha256']==hashof(r/'environment/build.py')
 assert any(p['module']==m and p['exit_code']==0 and p['source_sha256']==hashof(src) and p['finished_at']<=a['started_at'] for p in probes)
 assert not re.search(r'\b(?:error:|warning:|sorryAx\b)',Path(a['log_path']).read_text())
 source=src.read_text()
 assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial|implemented_by|native_decide)\b',source)
 accepted.append(a)
for m in set(p['module'] for p in probes):assert sum(p['module']==m and p['exit_code']!=0 for p in probes)<15
lit=(r/'source'/f'{mods[1]}.lean').read_text().split('def originalAccumulatedCapFingerStepFullLiteralTarget : Prop :=',1)[1].split('theorem originalAccumulatedCapFingerStep_full_literal_iff',1)[0]
assert all(name not in lit for name in ['capFingerStateRead','capFingerHistoryRead','capFingerStepRead'])
assert 'Iff.rfl' in (r/'source'/f'{mods[1]}.lean').read_text()
assert 'originalAccumulatedCapFingerStepTarget →' in (r/'source'/f'{mods[2]}.lean').read_text()
freeze=''.join(hashof(r/'source'/(m+'.lean'))+'  source/'+m+'.lean\n' for m in mods)
with (r/'TARGET_FREEZE.sha256').open('x') as f:f.write(freeze)
out=dict(status='PHASE1_FROZEN_FOR_INDEPENDENT_RAW_REVIEW',created_at=datetime.now(timezone.utc).isoformat(),producer_proved=False,iteration_proved=False,core_authorized=False,original_theorem_complete=False,scope=str(r),modules=mods,official=accepted,all_official_attempts=attempts,probes=probes,official_failed_per_module={m:sum(a['module']==m and a['exit_code']!=0 for a in attempts) for m in mods},probe_failed_per_module={m:sum(a['module']==m and a['exit_code']!=0 for a in probes) for m in set(p['module'] for p in probes)},environment_sha256=hashof(r/'environment/environment.json'),environment_copy_record=read(r/'dev/probe/ENVIRONMENT_COPY.json'),supplier_pins=read(r/'DEPENDENCIES.json'),freeze_sha256=hashof(r/'TARGET_FREEZE.sha256'),task_sha256=hashof(r/'TASK.md'),new_producer_or_induction_proof_modules=False)
with (r/'VERIFICATION.json').open('x') as f:f.write(json.dumps(out,indent=2,ensure_ascii=False)+'\n')
rows='\n'.join('| '+Path(a['path']).name+' | '+str(a['exit_code'])+' |' for a in attempts)
files=sorted(p for p in r.rglob('*') if p.is_file())
manifest='\n'.join('- `'+str(p.relative_to(r))+'` — `'+hashof(p)+'`' for p in files)
text='''# LEAD-CX-Q2 phase 1 handoff

Status: DONE — FROZEN FOR INDEPENDENT RAW REVIEW.

Only statements were frozen. The step producer and finite iteration are UNPROVED; no Core or producer/induction proof module was written. The sole equivalence proof is the required literal `Iff.rfl`. The original theorem is INCOMPLETE. STOP after phase 1; phase 2 requires the lead's reviewed authorization.

Scope: '''+str(r)+'''.

`TASK.md` gives the exact statement in words, complete input/output map, mixed-pair measure, proof DAG, nonclaims and supplier pins. `source/OriginalAccumulatedCapFingerStepTarget.lean` contains the data record, three explicit read predicates and original step target. The full Literal expands every owned proposition helper on both sides. IterationTarget only states the future finite induction, with the complete step supplier as an explicit premise.

## Official exit codes

| Receipt | Exit |
|---|---:|
'''+rows+'''

Official failed builds per module: `'''+json.dumps(out['official_failed_per_module'])+'''`.
Probe failures: `'''+json.dumps(out['probe_failed_per_module'])+'''`. All probe logs and snapshots are retained. The initial ImportProbe passed before target work, using the exact copied/extended environment. No environment repair, dependency rebuild, Git mutation or write outside this new scope occurred.

## Three independent-review priorities

1. Verify that EVERY output state field is achievable from Q1 plus the named generic suppliers and is sufficient to call the SAME step again: full same-F witness, historical value/germ/frontier reads, original β₀ collision read, compact support inside the cap ball, exact mixed ledger and punctured source equation. In particular check the additional accumulated-image containment and the fixed historical exit t₀ hypotheses; existence/initialization of those genuine inputs is not proved in this packet.
2. Check same-witness geometry: Q1's single γ/B/U/A₂ and its supplied a/b/Ewin must feed the generic current-cap move unchanged. The native double-ledger supplier parametrized by D on the historical cap cannot simply be called as though D were on the current f. Check the whole-K and whole-lens reads, all-time protection, exact Pnew/Pacc/Removed updates, same-F transfer and signed double ledger against the named generic helpers.
3. Check the measure and finite endpoint: the decrement is of remaining lens–cap mixed pairs, while the cap gains two physical self-double images/four ordered pairs per step. Confirm that n rounds from any valid state with n remaining mixed pairs imply the stated zero mixed ledger and Removed_n = M₀; no embedding or original Poincaré completion is asserted. IterationTarget is a definition, not an induction proof.

## Frozen target hashes

```
'''+freeze+'''
```

## All phase-1 files and SHA-256

The list below includes all files created before this handoff. The handoff itself is hashed by `HANDOFF.sha256`; neither file can include its own SHA-256 without a circular dependency.

'''+manifest+'\n'
with (r/'HANDOFF.md').open('x') as f:f.write(text)
with (r/'HANDOFF.sha256').open('x') as f:f.write(hashof(r/'HANDOFF.md')+'  HANDOFF.md\n')
print(json.dumps({'status':out['status'],'official_exit_codes':{a['module']:a['exit_code'] for a in accepted},'freeze_sha256':out['freeze_sha256'],'handoff':str(r/'HANDOFF.md')},indent=2))
