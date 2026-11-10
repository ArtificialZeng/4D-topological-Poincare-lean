from pathlib import Path
import json,hashlib
r=Path(__file__).resolve().parents[3]
v=json.loads((r/'PHASE2_VERIFICATION.json').read_text());h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
reasons={
'CapFingerTypes-001':'TIME_LIMIT at 240 s for combined window/move type interface; split interfaces.',
'CapFingerTypes-002':'TIME_LIMIT at 240 s with original-state import; generalized the state output predicate.',
'CapFingerTypes-003':'TIME_LIMIT at 240 s with project geometry imports; own-process stack sample located importModules/findOLean/stat. Replaced them by minimal Mathlib imports and generic lens/axis/source arguments.',
'CapFingerTypes-004':'Missing half-space model definitions after import reduction; added Mathlib.Geometry.Manifold.Instances.Real.',
'CapFingerWindow-001':'Reserved omega binder token; renamed it win.',
'CapFingerWindow-002':'TIME_LIMIT at 240 s in the large projection consumer; reduced unused context and adjusted the existing transparency setting.',
'CapFingerWindow-003':'TIME_LIMIT at 240 s; own-process stack sample located deep RCases/FVarSubst. Changed all long patterns to shallow five-field groups.',
'CapFingerWindow-004':'Extra safety slot copied from the older second-finger matcher caused projection mismatch. Removed the slot to match the accepted Q1 target exactly.',
'CapFingerWindow-005':'Middle-support compactness hPC shadowed cumulative Pacc compactness. Renamed the latter hPaccCompact.',
'CapFingerFinish-001':'Set.ncard_sdiff_singleton_add_one attempted its default finite-set parameter before the following tactic. Passed the history/ledger finiteness proof explicitly.'}
rows='\n'.join('| `'+Path(a['receipt']).name+'` | '+str(a['exit_code'])+' | '+str(round(a['peak_rss_bytes']/2**30,3))+' |' for a in v['all_official_attempts'])
failed=[]
for a in v['probes']:
 if a['exit_code']:
  stem=Path(a['receipt']).stem
  failed.append('- `'+stem+'`, exit '+str(a['exit_code'])+': '+reasons.get(stem,'See preserved log.')+' Log: `'+str(Path(a['log_path']).relative_to(r))+'`.')
report='''# LEAD-CX-Q2 phase 2 report

Status: DONE — author compiled, source bound and throwing audits passed. Independent implementation review/lead acceptance remain pending. The frozen phase-1 files remain byte-identical.

The frozen raw step supplier `originalAccumulatedCapFingerStepTarget_holds` is proved. From an admissible cumulative state and a chosen remaining interior lens–cap mixed pair, it constructs the actual same-window compact cap finger and the complete next state, exact Pacc/Removed updates, exact cap self-pair/double-image/triple ledgers, native signed new pairs, and an exact one-element decrease of the mixed-pair ledger. It consumes one Q1 window and retains its same γ/B/U/A₂/Ewin.

**The decreasing set consists of remaining interior lens–cap mixed pairs. Each finger ADDS two physical cap double images and four ordered self-pairs.** This is not an embedding theorem. The literal consumer uses the unchanged frozen full-literal equivalence. The frozen iteration target is proved by finite induction with the step contract as its only geometric input: any valid initial state with n remaining mixed pairs admits n actual transitions to an empty mixed set and Removed = M₀.

**Initialization is assumed. No unconditional application to the original data is supplied.** `INITIAL_STATE.md` gives every initial field's existing generic/conditional supplier or exact NO SUPPLIER obligation on the same tuple. In particular, the corrected disk's regularity and lens self-pair finiteness have conditional suppliers and are not counted as wholly absent. The joint original mixed-position/sphere/exit binding remains open. A simultaneous final signed-chart ledger is not a field of the frozen state; no extra such corollary is claimed. The original four-dimensional topological Poincaré theorem remains INCOMPLETE.

## Implementation and consumption

- CapFingerTypes: minimal generic window record/read; imports only the needed Mathlib geometry/model/complex files.
- CapFingerWindow: one accepted Q1 invocation, output-to-input re-entry and same selected window. Long projections use shallow groups after the measured RCases bottleneck.
- CapFingerUpdate: one accumulated-room invocation; exact cumulative source/support/deletion identities and next-state ledger algebra.
- CapFingerFinish: the current-cap native clearance/ledger consumer, actual same-F witness transfer, all-source protected iff/germs, next-state assembly and exact ncard decrease.
- CapFingerCore and CapFingerMain: frozen raw supplier and full-literal consumer.
- CapFingerFiniteWalk: generic finite induction, adapted with attribution from independent reviewer ReviewInduction.lean. CapFingerIteration instantiates it at the exact frozen types and imports no implementation geometry.
- Four separate throwing audit gates check all owned declarations and their actual closure, exact frozen types/literal equivalence, actual provider origins and unique consumption through generated auxiliaries, then aggregate the checks. The aggregate verifies the meta-only gates export no unchecked declarations.

The named accepted native move itself consumes the actual compact clearance and generic double/signed-ledger suppliers, all origin checked; no historical-D cap theorem was applied as though D belonged to the current f. No second γ, B, U, A₂ or matched Ewin is chosen.

## Verification

Audit counts: '''+json.dumps(v['counts'])+'''. Only `propext`, `Classical.choice`, `Quot.sound`; all owned and transitive closure declarations safe. All thirteen audited consuming edges have one consuming declaration, following generated proof/match auxiliaries; the binder also verifies a single source invocation per edge. The iteration's implementation does not consume the concrete geometric implementation internally: its step is a bound hypothesis.

Each module had a successful no-receipt probe before its official build; the official build and handoff update completed before the next module. Original Lean 4.35.0, exact unchanged 1740-entry LEAN_PATH, 8M heartbeats, 240 s and 8 GiB throughout. No dependency rebuild, environment repair, toolchain change, new model/sub-agent, Git mutation, external message, public push or write outside this scope. Independent raw review was read first; the implementation has not been independently reviewed or rebuilt.

`verification_binder.py` checks the original frozen files and all phase-1 evidence (except the expressly updated handoff, archived byte-identically), command/config hashes, snapshots, logs, final objects, first object resolution, supplier source commits/receipts, probe/build order, audit results and single source invocations. `PHASE2_VERIFICATION.json` preserves all attempt records and the exact provider bindings. The historical phase-1 VERIFICATION.json is unchanged.

## Every official receipt

| Receipt | Exit | Peak GiB |
|---|---:|---:|
'''+rows+'''

Official failed counts per module: `'''+json.dumps(v['official_failed_per_module'])+'''`.

## Every failed probe

'''+ '\n'.join(failed)+'''

Failed probe counts: `'''+json.dumps(v['probe_failed_per_module'])+'''`. Guard hits: '''+str(v['guard_hits'])+''' (all retained in their own receipts/logs; no unchanged killed source was rerun). All failed sources, logs, objects that were produced, and own-process samples remain in dev/probe. No strike threshold was reached.

## Remaining work for the lead

Review/commit the scoped implementation and evidence. Use INITIAL_STATE.md to allocate the jointly bound initialization/mixed-position/exit packets; none was started here. Retain the distinction between conditional mixed-pair clearing, cap self-double creation and the still-unproved original theorem.
'''
with (r/'REPORT.md').open('x') as f:f.write(report)
# Preserve the last incremental handoff before replacing it by the final delivery.
(r/'dev/probe/phase2/handoff-before-final.md').write_bytes((r/'HANDOFF.md').read_bytes())
files=sorted(p for p in r.rglob('*') if p.is_file() and p not in (r/'HANDOFF.md',r/'HANDOFF.sha256'))
manifest='\n'.join('- `'+str(p.relative_to(r))+'` — `'+h(p)+'`' for p in files)
text='''# LEAD-CX-Q2 phase 2 final handoff

Status: DONE — AUTHOR COMPILED / SOURCE BOUND / THROWING AUDITS PASS.

The frozen raw step supplier, literal consumer and frozen iteration supplier are proved. Initial state remains assumed; no unconditional original application. The decreasing set is the remaining interior lens–cap mixed pairs; each finger ADDS two physical cap double images and four ordered self-pairs. No simultaneous final signed-chart ledger or original Poincaré completion is claimed. Independent implementation review and lead commit/integration remain pending. No next packet was started.

Entry points:

- `source/CapFingerCore.lean`: `originalAccumulatedCapFingerStepTarget_holds`.
- `source/CapFingerMain.lean`: `exact_raw_original_accumulated_cap_finger_step`.
- `source/CapFingerIteration.lean`: `originalAccumulatedCapFingerIterationTarget_holds`.
- `source/CapFingerAudit.lean`: final aggregate (with Owned/Contracts/Consumption gates).
- `INITIAL_STATE.md`: per-field supplier / NO SUPPLIER accounting and next packet boundary.
- `REPORT.md`, `PHASE2_VERIFICATION.json`, `verification_binder.py`: proof scope, all failures and reproducible source binding.

All three frozen sources and phase-1 evidence are preserved; the phase-1 handoff/checksum and every incremental phase-2 handoff are archived under dev/probe/phase2/. No Git state or other scope changed.

## Official receipts

| Receipt | Exit | Peak GiB |
|---|---:|---:|
'''+rows+'''

Official failure counts: `'''+json.dumps(v['official_failed_per_module'])+'''`.
Probe failure counts: `'''+json.dumps(v['probe_failed_per_module'])+'''`. Every failure/diagnosis is recorded in REPORT.md; all evidence is retained. No three-strikes threshold was reached.

Audit: '''+json.dumps(v['counts'])+'''. Standard axioms only; safe owned declarations and actual closure. Exact frozen step/literal/iteration types, thirteen origin-checked single consuming edges through generated auxiliaries, and bound-step-only induction checked. Binding file SHA-256: `'''+h(r/'PHASE2_VERIFICATION.json')+'''`.

Open lead review points: mathematical same-window/state update semantics; jointly bound initialization and fixed exit (still external, see INITIAL_STATE.md); implementation peer review and commit. The conditional implementation has no reported mathematical obstruction.

## Delivery file hashes

All scope files except the updated handoff/checksum are listed below, including immutable phase-1 evidence and preserved WIP. The handoff itself is hashed in HANDOFF.sha256; neither can include its own checksum without circularity.

'''+manifest+'\n'
(r/'HANDOFF.md').write_text(text)
(r/'HANDOFF.sha256').write_text(h(r/'HANDOFF.md')+'  HANDOFF.md\n')
print('DONE',str(r/'HANDOFF.md'))
