#!/usr/bin/env python3
"""Validate existing bounded receipts and freeze this scope's handoff/manifest.
No compiler calls, environment changes, or writes outside the current scope.
"""
import collections, hashlib, json, pathlib, re

root = pathlib.Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
modules = ['CompletionEndControl', 'CompletionProper', 'CompletionCompactChart',
           'CompletionLocalShrinking', 'SingleFlatCellCompletion', 'AuditSingleFlatCellCompletion']
config = root / 'environment/environment.json'
e = json.loads(config.read_text())
receipts = []
previous_end = ''
for module in modules:
    rs = sorted((root / 'build').glob(module + '-*.json'))
    assert len(rs) == 1, (module, rs)
    p = rs[0]
    d = json.loads(p.read_text())
    assert d['exit_code'] == 0 and d['watchdog_kill'] is None, p
    assert d['source_sha256'] == d['source_sha256_after'] == sha(root / 'source' / (module + '.lean')), p
    assert d['source_snapshot_sha256'] == sha(pathlib.Path(d['source_snapshot'])), p
    assert d['source_snapshot_sha256'] == d['source_sha256'], p
    assert d['log_sha256'] == sha(pathlib.Path(d['log_path'])), p
    assert d['olean_sha256'] == sha(pathlib.Path(d['olean_path'])), p
    assert d['environment_sha256'] == sha(config), p
    assert d['command'][0] == e['lean'] and '-DmaxHeartbeats=8000000' in d['command'], p
    assert d['peak_rss_kb'] <= 8 * 1048576, p
    assert d['started_at'] >= previous_end, (module, 'overlapping official sequence')
    previous_end = d['finished_at']
    receipts.append((p, d))
assert e['max_seconds'] == 240 and e['max_rss_gb'] == 8
probe_counts = collections.defaultdict(lambda: {'passed': 0, 'failed': 0})
probe_runs = []
for p in sorted((root / 'dev/probe/runs').iterdir()):
    if not p.is_dir():
        continue
    text = (p / 'log.txt').read_text()
    match = re.search(r'exit=(-?\d+) killed=(\S+) peak_rss_kb=(\d+) secs=(\d+) run=(\S+)', text)
    assert match, p
    code, killed, rss, secs, run = match.groups()
    code = int(code)
    module = p.name.split('-', 1)[1]
    probe_counts[module]['passed' if code == 0 and killed == 'None' else 'failed'] += 1
    assert killed == 'None' and int(rss) <= 8 * 1048576 and int(secs) <= 240, p
    probe_runs.append({'run': run, 'module': module, 'exit_code': code, 'watchdog_kill': killed})
assert all(v['failed'] < 15 for v in probe_counts.values())
assert probe_runs[0]['run'] == '001-Imp' and probe_runs[0]['exit_code'] == 0
assert probe_runs[-1]['module'] == 'FinalInventory' and probe_runs[-1]['exit_code'] == 0
inventory_log = (root / 'dev/probe/runs' / probe_runs[-1]['run'] / 'log.txt').read_text()
assert 'AUDIT_MODULE_CONSTANTS 0' in inventory_log and 'ALL_SIX_SOURCE_MODULES_COVERED_PASS' in inventory_log
log = pathlib.Path(receipts[-1][1]['log_path']).read_text()
for marker in ['OWNED_CONSTANTS 27', 'EXACT_FROZEN_TYPE_AND_PROVENANCE_PASS',
               'SINGLE_FLAT_CELL_COMPLETION_SAFE_STD3_PASS',
               'depends on axioms: [propext, Classical.choice, Quot.sound]']:
    assert marker in log, marker
provenance = json.loads((root / 'PROVENANCE.json').read_text())
for name, digest in provenance['files'].items():
    assert sha(pathlib.Path(name)) == digest, ('external input changed', name)

validation = {
    'status': 'DONE', 'target': 'Poincare4D.IdealHandleModel.singleFlatCellCompletionTarget',
    'theorem': 'Poincare4D.IdealHandleModel.singleFlatCellCompletion_holds',
    'original_theorem': 'INCOMPLETE', 'official_exit_codes': {d['module']: d['exit_code'] for _, d in receipts},
    'probe_counts': dict(probe_counts), 'probe_runs': probe_runs,
    'owned_constants': 27, 'audit_constants': 0,
    'exact_frozen_type': 'PASS', 'frozen_target_module': 'IdealHandleTargets',
    'safety_and_transitive_axioms': 'PASS: propext, Classical.choice, Quot.sound only',
    'official_source_snapshot_object_log_environment_hash_binding': 'PASS',
    'official_module_order': 'PASS: every module completed before the next started',
    'read_only_input_hashes': 'UNCHANGED', 'watchdog_kills': 0,
    'independent_semantic_review': 'NOT PERFORMED in this no-subagent scope',
}
(root / 'VALIDATION.json').write_text(json.dumps(validation, indent=2) + '\n')
rows = '\n'.join(f'| `{d["module"]}` | [{p.name}](build/{p.name}) | {d["exit_code"]} | 0 | {probe_counts[d["module"]]["failed"]} |'
                 for p, d in receipts)
receipt_table = ('| Module | Official receipt | Exit | Failed official | Failed probes |\n'
                 '|---|---|---:|---:|---:|\n' + rows)
report = '''# LEAD-CX-OB-COMPLETION — proof report

**DONE: the exact frozen generic completion target is proved.**

```lean
Poincare4D.IdealHandleModel.singleFlatCellCompletion_holds :
  Poincare4D.IdealHandleModel.singleFlatCellCompletionTarget
```

There are no added target hypotheses or new axioms. The source and target metric
spaces may be noncompact. This discharges only this obligation of the ideal
Theorem 8.1 reduction. Theorem 8.1 and the original four-dimensional topological
Poincare theorem remain INCOMPLETE. Independent semantic review is still for the
lead; this packet reports author compilation and an executable declaration audit.

## Proof and reusable lemmas

1. `CompletionEndControl` identifies the punctured target with the complement of
   the deleted value. It extends a punctured homeomorphism by that value on C,
   proves the exact exceptional fibre, singleton other fibres and surjectivity,
   and proves both radial bounds and continuity.
2. `CompletionProper` chooses the punctured error below both η(x)/2 and
   dist(q(x), y₀)/2. The extension F satisfies
   dist(F(x), y₀) ≤ 2 dist(q(x), y₀) and the converse bound
   dist(q(x), y₀) ≤ 2 dist(F(x), y₀). For a closed set S, the converse bound
   and closedness of q show that any new limiting value y₀ of F(S) is already
   in F(S). Away from y₀ the punctured homeomorphism gives closedness. Thus F
   is closed; its fibres are compact, hence it is proper and quotient. This
   direct closed-map argument controls escape without any compactness assumption
   on the whole source or target. F agrees with q on A and uses less than half
   the final error budget.
3. `CompletionCompactChart` restricts a star-like chart to a compact neighborhood
   K lying inside its original source, with C contained in interior K. The supplied
   `CompactInjectiveChart.exists_chart_of_injOn_compact` builds the restricted
   chart on the compact subtype. Its domain uses interior K, so no Euclidean
   chart at the boundary of the compact piece is assumed.
4. `CompletionLocalShrinking.majorant_of_single_flatFourCell` chooses K inside
   the star-like chart source intersected with A-complement. All nontrivial
   fibres lie in C, so K is saturated and supports the decomposition. The compact
   relative star-like shrinking theorem applies to K → F(K), relative to A and
   the complement of interior K. `MajorantLocalization.majorant_of_supported_core`
   then glues to F outside K, fixes the frontier, and supplies arbitrary positive
   continuous source-majorant approximation. It uses a minimum only on compact K.
5. `SingleFlatCellCompletion` applies the preceding result to the controlled
   extension F. The triangle inequality combines the two strict half-budget
   errors, and the two agreement equations give the exact relative equation on A.

The compact single-flat-cell theorem is not applied directly to the original q:
q may have many nontrivial fibres outside C. It is the controlled extension F
that has exactly one possibly nontrivial fibre. No manifold hypothesis, uniform
continuity on a noncompact space, or desired quotient recognition is inserted.
The frozen statement, definitions and other authors' sources were unchanged.

## Compilation and audit

Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
All official builds used the supplied unchanged `python3 environment/build.py`
runner, under 240 s / 8 GiB / 8M-heartbeat caps, in the following order.

''' + receipt_table + '''

`AuditSingleFlatCellCompletion` throws unless the endpoint is a theorem whose
stored type is syntactically `mkConst` of the frozen target. It checks the target
is a Prop definition originating in module `IdealHandleTargets`, and enumerates
all 27 constants of all five mathematical modules, including generated constants.
It rejects owned axioms, unsafe/partial/implementedBy declarations, and every
transitive axiom except `propext`, `Classical.choice`, `Quot.sound`. It also checks
that the endpoint actually consumes both controlled completion and local shrinking.
The official output contains both PASS markers and prints exactly the three
standard axioms for the endpoint. A final import probe verifies the audit module
itself introduces zero declarations, covering all six delivered source modules.

The mandatory first import probe passed (exit 0). Four development probes failed:
two in CompletionEndControl (set/coercion/decidability setup, then a rewrite and
an API spelling), one in CompletionCompactChart (record-layout syntax), one in
CompletionLocalShrinking (unfolding a local set). Every corrected probe passed.
No official build failed, no watchdog killed a process, and no strike threshold
was reached. Remaining warnings are style/unused-section-variable lints only.
Probe archives are development evidence; official evidence is in `build/`.

`VALIDATION.json` checks every official receipt's source snapshot, current source,
object, log and environment hashes, official sequential order, caps and all
read-only input hashes. `PROVENANCE.json` binds the frozen source and the
first-resolved supplied import objects. `HANDOFF.md` and `MANIFEST.sha256` provide
the file inventory and digests. No supplier rebuild or independent whole-library
rebuild is claimed.

## Boundaries

All writes stayed inside `lead_handle_cell_completion`. No Git mutations,
installation, configuration edits, sub-agents, session control or external
messages were used. The original theorem remains INCOMPLETE.
'''
(root / 'REPORT.md').write_text(report)

handoff = '''# LEAD-CX-OB-COMPLETION — HANDOFF

**Status: DONE.** Author-compiled and audited proof of the exact frozen target:

```lean
Poincare4D.IdealHandleModel.singleFlatCellCompletion_holds :
  Poincare4D.IdealHandleModel.singleFlatCellCompletionTarget
```

Endpoint source: `source/SingleFlatCellCompletion.lean`.
Audit source: `source/AuditSingleFlatCellCompletion.lean`.
Original four-dimensional topological Poincare theorem: **INCOMPLETE**.
This packet is one generic obligation of the ideal reduction, not Theorem 8.1.
Independent semantic acceptance remains with the lead.

## Receipts and failure counters

''' + receipt_table + '''

All six official exit codes are 0. Total failed official builds: 0.
Total failed probe compiles: 4. Thresholds (3 official / 15 probe failures per
module) were never reached. Import probe, endpoint probe, audit probe and final
inventory probe all exited 0. There were no watchdog kills. No caps were raised.
The four development failures and their diagnoses are recorded in REPORT.md and
preserved under `dev/probe/runs/`. There is no last unresolved error.

The formal audit covers all 27 owned mathematical constants, including generated
ones; the audit module adds zero constants. Exact frozen type, target module
provenance, declaration safety and standard-three transitive axiom checks PASS.
Source/snapshot/object/log/environment binding and unchanged read-only input
hashes PASS; see `VALIDATION.json`.

## Remaining work / next consumer

No remaining proof obligation for this assigned target. Import
`SingleFlatCellCompletion` into the ideal reduction and consume
`singleFlatCellCompletion_holds`. Other frozen targets and all actual Casson,
Theorem 8.1 and original Poincare obligations retain their independent statuses.
No old queue, goal, heartbeat, Git state, environment or other author's source
was changed. No sub-agents or external messages were used.

## Leaf lemmas for a weak prover

None outstanding. No unproved leaf has been assumed by the endpoint or its
intermediate lemmas.

## SHA-256 inventory

The table below binds every other delivered file except `MANIFEST.sha256`.
`MANIFEST.sha256` separately binds every delivered file including this HANDOFF,
and excludes only its own digest to avoid an impossible self-reference.
All paths are relative to this scope. External inputs have their own exact
source/object digest ledger in `PROVENANCE.json`.

| File | SHA-256 |
|---|---|
'''
files = sorted(p for p in root.rglob('*') if p.is_file() and p.name != 'MANIFEST.sha256')
for p in files:
    if p == root / 'HANDOFF.md':
        continue
    handoff += f'| `{p.relative_to(root)}` | `{sha(p)}` |\n'
(root / 'HANDOFF.md').write_text(handoff)
files = sorted(p for p in root.rglob('*') if p.is_file() and p.name != 'MANIFEST.sha256')
manifest = '\n'.join(f'{sha(p)}  {p.relative_to(root)}' for p in files) + '\n'
(root / 'MANIFEST.sha256').write_text(manifest)
for line in manifest.splitlines():
    digest, name = line.split('  ', 1)
    assert sha(root / name) == digest, name
print(f'DONE: {len(receipts)} official exit codes 0; 27 constants SAFE/STD3; exact frozen type PASS.')
print(f'Probe failures: {sum(v["failed"] for v in probe_counts.values())}; official failures: 0; watchdog kills: 0.')
print(f'Manifest verified: {len(files)} files. MANIFEST.sha256 SHA256={sha(root / "MANIFEST.sha256")}')
print(f'HANDOFF={root / "HANDOFF.md"}')
