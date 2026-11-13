"""Finalize local evidence only after every official build and throwing audit passed."""
import hashlib,json,pathlib
root=pathlib.Path(__file__).resolve().parent.parent
modules=['HLFLocalBase','HLFLocalNormalize','HLFLocal','HLFGlueClocks','HLFGlueScalar','HLFGlue','HLFMain','HLFAudit']
hashof=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
records=[]
for m in modules:
    p=root/'build'/(m+'-001.json')
    r=json.loads(p.read_text())
    assert r['exit_code']==0 and r['watchdog_kill'] is None,m
    src=root/'source'/(m+'.lean')
    assert hashof(src)==r['source_sha256']==r['source_sha256_after'],m
    assert hashof(r['source_snapshot'])==r['source_snapshot_sha256']==r['source_sha256'],m
    assert hashof(r['log_path'])==r['log_sha256'],m
    assert hashof(r['olean_path'])==r['olean_sha256'],m
    assert r['peak_rss_kb']<=8*1048576,m
    records.append({'module':m,'receipt':str(p.relative_to(root)),'receipt_sha256':hashof(p),'source_sha256':r['source_sha256'],'olean_sha256':r['olean_sha256'],'exit_code':0,'peak_rss_kb':r['peak_rss_kb']})
audit=(root/'build/HLFAudit-001.log').read_text()
for marker in ['EXACT_UNCONDITIONAL_TARGET_TYPES 4 PASS','CLOSURE_CONSTANTS 52611; ROOTS 14','ALL_OWNED_SAFE_STD3_KNOWN_CLOSURE PASS']:
    assert marker in audit,marker
config=json.loads((root/'environment/environment.json').read_text())
upstream=[]
base=pathlib.Path('/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h1_analytic_suppliers')
for m in ['HA1Mixed','HA2Statements','HA3Flow','HA3Collar']:
    src=base/'source'/(m+'.lean')
    obj=next(pathlib.Path(d)/(m+'.olean') for d in config['LEAN_PATH'].split(':') if (pathlib.Path(d)/(m+'.olean')).is_file())
    upstream.append({'module':m,'source_path':str(src),'source_sha256':hashof(src),'object_path':str(obj),'object_sha256':hashof(obj)})
manifest={'task':'LEAD-CX-H1-LEVELFIELD','status':'AUTHOR_VERIFIED','original_theorem_complete':False,'official_environment_sha256':hashof(root/'environment/environment.json'),'lean_binary':config['lean'],'records':records,'read_only_upstream':upstream,'audit':{'owned_declarations':14,'closure_constants':52611,'exact_unconditional_targets':4,'axioms':['Quot.sound','Classical.choice','propext']}}
(root/'PROVENANCE.json').write_text(json.dumps(manifest,indent=2)+'\n')
rows='\n'.join('| '+r['module']+' | `'+r['receipt']+'` | 0 |' for r in records)
report='''# LEAD-CX-H1-LEVELFIELD report

Status: **AUTHOR_VERIFIED** for the exact frozen supplier 1 targets. Claude remains lead; independent review and integration have not been performed. The original `poincare_4d_topological` theorem is **INCOMPLETE**.

## Proved

In `Poincare4D.H1.Handle`, for `{P : Type}` with the target's `TopologicalSpace`, `T2Space`, `ChartedSpace Euclidean4`, and `IsManifold 𝓘(ℝ,Euclidean4) ∞` instances, and arbitrary `{U : Opens P}`:

- `ha_localLevelFieldTarget_holds : ha_localLevelFieldTarget U` (`HLFLocal`).
- `ha_glueLevelFieldTarget_holds : ha_glueLevelFieldTarget U` (`HLFGlue`).
- `ha_levelFieldTarget_holds : ha_levelFieldTarget U` (`HLFMain`).
- `hcCompactLevelCollarsTarget_holds : hcCompactLevelCollarsTarget U` (`HLFMain`).

The first, third, and fourth results have no extra analytic-supplier hypotheses. The second has precisely the frozen implication S1-L → S1-F. No target definition was changed.

## Construction

At interior points, negate the existing chart-based unit-speed local field. At a bottom point, use `exists_local_horizontal_transport` for the bottom clock with zero height term; at a top point use the product of the open-subtype chart of U and the interval chart, followed by the capped-cylinder chart. A horizontal vector at an end lies in the derivative range of that end inclusion, so its rho derivative equals its clock derivative. Shrink to the open set where the rho derivative is negative and divide by it. The local clock derivative is then strictly positive. Neighborhoods have the exact height and U restrictions of the frozen S1-L.

For S1-G choose one smooth bump with support in each local domain. Compactness extracts finitely many interiors of the sets where bumps equal 1. Put D = sum of these bumps, theta = smoothTransition(4 D - 1), and g = theta / (D + 1 - theta). The denominator is positive everywhere; g D = 1 on {D > 1/2}, which contains K. Each bump-weighted field is globally smooth, the finite sum is tangent to both ends, and its support is contained in the finite union of the compact bump supports. Normalize this sum by g.

Small simplification to the SPEC: the bottom and top clock neighborhoods are chosen *after* gluing from positive-rate sets. At points of K on either end, tangency and d rho(Z) = 1 give clock derivative 1. Smoothness and continuity make the positive-rate sets open (for the top, relative to the open set over U). This avoids subtracting interior bump supports while retaining every frozen output field. No sigma compactness assumption is used.

The compact-collar result applies the existing `hcCompactLevelCollarsTarget_of_levelField` from frozen `HA3Collar`. This work proves supplier 1 only; it does not prove the remaining tubular supplier or the original Poincare theorem.

## Official verification

Every source was successfully probed with `python3 dev/probe/run.py dev/probe/<Module>.lean` before its official command `python3 environment/build.py <Module>`. All official builds used the provided Lean 4.35.0 environment and 240 s / 8 GiB caps. All eight passed on attempt 001; no official strikes or watchdog kills.

| Module | Official receipt | Exit |
|---|---|---:|
'''+rows+'''

`HLFAudit` throws on exact-type mismatch, missing owned modules, forbidden owned declarations, or any nonstandard transitive axiom. It checked four exact unconditional target types, all 14 declarations owned by the seven proof modules, and a complete closure of 52,611 constants. Its axiom set is exactly `Quot.sound`, `Classical.choice`, `propext`. The audit module introduces no mathematical declarations. It includes generated/private constants if present through module ownership enumeration.

Only ordinary unused-section-variable linter warnings occurred in helper modules. No admissions, new axioms, unsafe declarations, native decision procedures, partial definitions, or implemented-by overrides were introduced. Audit code inspects the forbidden declaration flags.

`PROVENANCE.json` records hashes of local sources, objects, receipts, environment, and the read-only HA upstream sources/objects. `dev/finalize.py` checked official source/snapshot/log/object hashes against the current files. Upstream objects were reused exactly as authorized; they were not rebuilt. No Git state changes, installs, network calls, subagents, or writes outside this scope were made.
'''
(root/'REPORT.md').write_text(report)
(root/'HANDOFF.md').write_text('''# Handoff to Claude — LEAD-CX-H1-LEVELFIELD

**Status: AUTHOR_VERIFIED, supplier 1 complete for the frozen targets.** Original `poincare_4d_topological` remains **INCOMPLETE**. No worker blocker remains.

Import `HLFMain`. Exact unconditional terminals in `Poincare4D.H1.Handle`:

- `ha_localLevelFieldTarget_holds : ha_localLevelFieldTarget U`
- `ha_glueLevelFieldTarget_holds : ha_glueLevelFieldTarget U`
- `ha_levelFieldTarget_holds : ha_levelFieldTarget U`
- `hcCompactLevelCollarsTarget_holds : hcCompactLevelCollarsTarget U`

The gluing target is the frozen implication from the local target; the main level-field and collar theorems have that input discharged. Assumptions match `HA2Statements` exactly, as checked by the throwing audit. No target or frozen dependency was edited.

Read `REPORT.md` for the proof and the clock-neighborhood simplification to the SPEC. All eight modules have first-attempt official exit **0**: `HLFLocalBase`, `HLFLocalNormalize`, `HLFLocal`, `HLFGlueClocks`, `HLFGlueScalar`, `HLFGlue`, `HLFMain`, `HLFAudit`. Receipts are `build/<Module>-001.json`. The audit checked all 14 owned declarations and 52,611 transitive constants; only `propext`, `Classical.choice`, `Quot.sound` occur.

Local source import order is the module order above. Existing read-only dependencies are on the unchanged provided LEAN_PATH. Successful probes precede every official build. `PROVENANCE.json` and `dev/finalize.py` provide hash verification. No commits were made under this task boundary.

Ready for Claude's independent review and integration. Supplier 2, other H1 obligations, and the original theorem are outside the proved claim.
''')
p=root/'PLAN.md';s=p.read_text().replace('Official audit and final handoff are the final checks.','Official audit passed and final REPORT.md/HANDOFF.md were written; source and receipt hashes verified.');p.write_text(s)
print('FINAL_EVIDENCE_PASS: 8 official exits 0; 14 declarations; 52611 closure constants; reports written')
