from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parents[2]
hashof=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
v=json.loads((root/'VERIFICATION.json').read_text())
initial=json.loads((root/'dev/probe/initial_manifest.json').read_text())
reasons={
 'OriginalAccumulatedSphereQtMatchedWindowAudit-002.json':'Probe watchdog TIME_LIMIT at 240 s (exit 124), before observable audit output. Split the audit into Owned, Contract and Consumption gates and an aggregate; did not raise caps or rerun unchanged.',
 'OriginalAccumulatedSphereQtMatchedWindowAudit-001.json':'Audit metaprogram counter was inferred as MessageData due to error interpolation; added an explicit Nat annotation before rerunning.',
 'OriginalAccumulatedSphereQtMatchedWindowCore-001.json':'Local let abbreviations were erased by dsimp; subsequent intro names shifted. Corrected without changing the frozen target.',
 'OriginalAccumulatedSphereQtMatchedWindowCore-002.json':'intro skips unused class lets; two placeholder names consumed R and K. Removed the two placeholders.',
 'OriginalAccumulatedSphereQtMatchedWindowCore-003.json':'simp did not match the let-abbreviated Qsafe complement equality. Rewrote an explicitly typed membership instead. Also replaced deprecated diff_subset with sdiff_subset.',
 'OriginalAccumulatedSphereQtMatchedWindowTransport-001.json':'Historical attempt failed with unknown identifier βc at line 208:59. Retained byte-identically and superseded by Transport-002.'}
rows=[]
for r in v['official_attempts']:
 p=Path(r['receipt']); rows.append(f"| [{p.stem}]({p.relative_to(root)}) | {r['exit_code']} | {r['peak_rss_bytes']/2**30:.3f} |")
failed=[]
for r in v['official_attempts']+v['probe_attempts']:
 if r['exit_code']:
  p=Path(r['receipt']);failed.append(f"- [{p.stem}]({p.relative_to(root)}), exit {r['exit_code']}: {reasons.get(p.name,'See retained log for exact diagnosis.')} Log: [{Path(r['log_path']).name}]({Path(r['log_path']).relative_to(root)}).")
report='''# LEAD-CX-Q1 report

Status: DONE (author compiled and audited; lead acceptance pending).

The packet proves the unchanged `originalAccumulatedSphereQtMatchedWindowTarget` for an arbitrary admissible cumulative state of the original `T/hT/w/F/g/f` data. One B1 invocation chooses γ. One ambient invocation uses that γ. One original relative-lens invocation constructs the same H/B/U/A₂ used by transport and the supplied matcher. The entire raw tuple, including native tube and inverse axis reads, historical transport, cumulative source/image equations, mixed ledger, and matched strip, is retained. No γ, U, B or A₂ is chosen a second time.

`OriginalAccumulatedSphereQtMatchedWindowCore` proves the raw supplier. `OriginalAccumulatedSphereQtMatchedWindowMain` states the frozen expanded literal verbatim and consumes Core through the frozen literal equivalence. Ambient and Transport are the preserved pre-existing sources and objects.

This is one stage-C bridge. It does not prove the next cap move, finite repetition, updates of Pacc/Removed, embedded Whitney disks, DET, Casson standardness, or `poincare_4d_topological`. The original theorem remains INCOMPLETE. No independent fresh-context review or independent rebuild is claimed.

## Verification

All new Lean modules were first compiled by the no-official-receipt probe using the identical Lean 4.35.0 binary, identical ordered 1738-entry LEAN_PATH, 8M heartbeats and 240 s / 8 GiB watchdog. Source snapshots, output objects, logs and probe evidence stay in `dev/probe/`. Only a passing source was copied into `source/` and sent to the unchanged official driver.

The audit was split into AuditOwned, AuditContract and AuditConsumption plus the importing Audit aggregate to stay inside the unchanged cap. The throwing audit checks all declarations (including generated/private declarations) of Target, Literal, Ambient, Transport, Core and Main, then their actual dependency closure for standard axioms and safety. It checks exact raw type, literal equivalence, expanded literal consumer, supplier origins, and a unique consuming declaration for each required supplier through generated proof/match auxiliaries, with one Core source invocation per required supplier. The binder binds sources, objects, receipts, logs, environment, first-resolved suppliers and raw review; it also verifies all initial files remain byte-identical. No missing environment directory was repaired, no dependency rebuilt, no Git state command run, and no file outside this scope written.

Audit counts: '''+json.dumps(v['counts'])+'''. Standard axioms: `propext`, `Classical.choice`, `Quot.sound`.

## Official receipts (all history retained)

| Receipt | Exit | Peak GiB |
|---|---:|---:|
'''+ '\n'.join(rows)+'''

## Every failed attempt

'''+ '\n'.join(failed)+'''

- Before the first Lean probe, the newly written probe wrapper had a Python closing-parenthesis syntax error. It was corrected before Lean started; no Lean compile or official build occurred in that attempt.

Audit probe -002 hit TIME_LIMIT; no official watchdog kill occurred. Official failed build counts per module (including history): `'''+json.dumps(v['official_failed_builds_per_module'])+'''`.
Failed probe counts: `'''+json.dumps(v['failed_probes_per_module'])+'''`.

## Lead review

Please review exact same-witness assembly and the audited raw/literal consumer, then commit the preserved Ambient/Transport WIP and the new packet artifacts on agent/codex-desk. This run made no commit. No CX-Q2 work was started. Independent semantic acceptance remains the lead's decision.
'''
with (root/'REPORT.md').open('x') as f:f.write(report)
allfiles=sorted(p for p in root.rglob('*') if p.is_file())
new=[p for p in allfiles if str(p.relative_to(root)) not in initial]
changed=[p for p in allfiles if str(p.relative_to(root)) in initial and hashof(p)!=initial[str(p.relative_to(root))]]
assert not changed
manifest='\n'.join(f"- `{p.relative_to(root)}` — `{hashof(p)}`" for p in new)
handoff='''# LEAD-CX-Q1 handoff

Status: DONE

Raw supplier, full literal consumer, throwing audit and evidence binder are complete. Author verification only; independent lead review pending. The original 4D topological Poincaré theorem is INCOMPLETE. No CX-Q2 work, Git mutation, external write, dependency rebuild or environment repair occurred.

The 27 pre-existing files are byte-identical to the initial manifest. Ambient and Transport remain unchanged, uncommitted WIP for the lead to commit alongside this delivery. Their source hashes are:

'''+ '\n'.join(f"- `{prefix}` — `{hashof(root/prefix)}`" for prefix in ('source/OriginalAccumulatedSphereQtMatchedWindowAmbient.lean','source/OriginalAccumulatedSphereQtMatchedWindowTransport.lean'))+'''

## Official receipts

| Receipt | Exit | Peak GiB |
|---|---:|---:|
'''+ '\n'.join(rows)+'''

Official failed builds per module, including historical Transport-001: `'''+json.dumps(v['official_failed_builds_per_module'])+'''`.

Failed probes per module: `'''+json.dumps(v['failed_probes_per_module'])+'''`. Every failed attempt and its diagnosis is recorded in REPORT.md and retained evidence. No stop threshold was reached.

Open review points: exact same γ/B/U/A₂ discipline and mathematical scope; independent source semantics and acceptance; lead-owned Git commit/integration. There is no reported mathematical obstruction within this frozen target. This packet is one bridge of stage C, not the original theorem or a finite-iteration theorem.

## All files added in this run (SHA-256)

No initially existing file changed. Probe drafts include the failed snapshots as well as the final passing sources. The following list covers every new file other than this self-referential handoff and its checksum sidecar. `HANDOFF.sha256` records this handoff's final hash.

'''+manifest+'\n'
with (root/'HANDOFF.md').open('x') as f:f.write(handoff)
with (root/'HANDOFF.sha256').open('x') as f:f.write(hashof(root/'HANDOFF.md')+'  HANDOFF.md\n')
print('Wrote REPORT.md and HANDOFF.md; added files:',len(new)+2)
