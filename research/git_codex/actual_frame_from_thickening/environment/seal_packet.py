#!/usr/bin/env python3
"""Validate frozen exact targets, source-bound receipts, owned gate, and manifest."""
import datetime,hashlib,json,pathlib,re
root=pathlib.Path(__file__).resolve().parent.parent
H=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(pathlib.Path(p).read_text())
now=datetime.datetime.now(datetime.timezone.utc);stamp=now.isoformat()
prov=load(root/'PROVENANCE.json');elapsed=(now-datetime.datetime.fromisoformat(prov['started_at'])).total_seconds()
assert elapsed<=prov['run_bound_seconds'],elapsed
for file in ['TARGET_FREEZE.json','ASSEMBLY_TARGET_FREEZE.json']:
    frozen=load(root/file);assert H(frozen['source'])==frozen['sha256']
for pin in load(root/'environment/SOURCE_PIN_CHECK.json'):
    assert pin['matches'];assert H(pin['source'])==pin['actual_sha256']
for supplier in load(root/'environment/FIRST_RESOLUTION_SUPPLIERS.json'):
    assert H(supplier['task_named_source'])==supplier['source_sha256']
    assert H(supplier['first_resolved_object'])==supplier['object_sha256']
    assert supplier['source_matched_success_receipts'],supplier['module']
    for p in supplier['source_matched_success_receipts']:assert H(p['path'])==p['sha256']
modules=sorted(p.stem for p in (root/'source').glob('*.lean'))
latest={};attempts=[]
for p in root.glob('build/*.json'):
    d=load(p)
    if 'command' not in d or 'module' not in d:continue
    d['receipt_path']=str(p);attempts.append(d)
    assert H(d['source_snapshot'])==d['source_snapshot_sha256']==d['source_sha256']
    assert H(d['log_path'])==d['log_sha256']
    assert H(d['environment'])==d['environment_sha256']
    assert d['source_sha256']==d['source_sha256_after']
    assert d['timeout_seconds']==240 and d['rss_bound_bytes']==6*1024**3
    assert d['rss_bound_verified'] and not d['live_rss_cap_enforced']
for module in modules:
    src=root/'source'/(module+'.lean')
    matches=[d for d in attempts if d['module']==module and d['exit_code']==0 and d['source_sha256']==H(src)]
    assert matches,module
    d=max(matches,key=lambda d:d['finished_at']);assert H(d['olean_path'])==d['olean_sha256'];latest[module]=d
log=pathlib.Path(latest['FrameThickeningAudit']['log_path']).read_text()
assert 'FRAME_THICKENING_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS' in log
assert 'FRAME_THICKENING_F_B_G_FROZEN_TARGETS_PROVED' in log
assert 'FRAME_THICKENING_EXACT_EXPANDED_NATIVE_CONSUMERS_PASS' in log
assert 'G_ENDPOINT_HYPOTHESES_EXPLICIT_CLI4_K_NOT_CONSTRUCTED' in log
count=int(re.search(r'^COUNT\t(\d+)$',log,re.M).group(1))
module_rows=[l.split('\t') for l in log.splitlines() if l.startswith('MODULE\t')]
assert sorted(row[1] for row in module_rows)==modules
rows=[l.split('\t') for l in log.splitlines() if l.startswith('AUDIT\t')]
private=sum(row[3]=='true' for row in rows);internal=sum(row[4]=='true' for row in rows)
failures=[{'module':d['module'],'exit_code':d['exit_code'],'receipt':d['receipt_path'],'source_snapshot':d['source_snapshot']} for d in attempts if d['exit_code']]
current_warning_count=sum(pathlib.Path(d['log_path']).read_text().count('warning:') for d in latest.values())
summary={'status':'PASS','sealed_at':stamp,'elapsed_seconds':elapsed,'run_bound_seconds':1800,'frozen_F_B_G_types_unchanged':True,'F1_F4_all_FreeImmersion_fields_proved':True,'B_prescribed_change_and_radii_proved':True,'G_conditional_exact_endpoint_assembly_proved':True,'K_endpoint_inputs_eliminated':False,'K_owner':'CLI4; untouched','owned_modules':modules,'owned_declarations':count,'private_count':private,'internal_generated_count':internal,'allowed_axioms':['propext','Classical.choice','Quot.sound'],'latest_source_matched_successes':{m:{k:d[k] for k in ['receipt_path','source_sha256','olean_path','olean_sha256']} for m,d in latest.items()},'compiler_attempts':len(attempts),'preserved_failures':failures,'compile_failure_count':len(failures),'current_source_style_warning_count':current_warning_count,'max_compiler_peak_rss_bytes':max(d['peak_rss_bytes'] for d in attempts),'live_rss_cap_enforced':False,'dependency_rebuild_count':0,'new_models':False,'git_used':False,'foreign_writes':False,'honest_remaining_DAG':['CLI4 produces F=G.H composed with K1 and discharges canonical endpoint laws','compose with actual original sign/orientation suppliers where needed','reuse reported root same-r cut/image realization 3e2a1d50 without duplicating it','source-disk relocation and full original boundary marking require genuine disk hypotheses','Whitney framing-zero/DET, arbitrary Casson standardness, marked cancellation, proper product, original Poincare remain open']}
(root/'build/PACKET_CHECK.json').write_text(json.dumps(summary,indent=2)+'\n')
prov.update({'sealed_at':stamp,'elapsed_seconds':elapsed,'all_owned_declarations':count,'final_gate_receipt':latest['FrameThickeningAudit']['receipt_path'],'compiler_attempts':len(attempts),'preserved_compile_failures':len(failures),'actual_closed_leaves':['F1','F2','F3','F4','B','G conditional endpoint assembly'],'mathematical_inputs_still_external':['actual smooth/full-rank F and zero law','actual same-sign canonical endpoint laws for G; CLI4 K producer'],'false_full_theorem_claim':False})
(root/'PROVENANCE.json').write_text(json.dumps(prov,indent=2)+'\n')
d=latest['FrameThickeningAudit'];(root/'build/CHECKPOINT_FINAL.json').write_text(json.dumps({'status':'PASS','sealed_at':stamp,'receipt':d['receipt_path'],'source_sha256':d['source_sha256'],'olean_sha256':d['olean_sha256'],'owned_declarations':count,'no_scope_writes_outside_assignment':True},indent=2)+'\n')
report=f'''F1–F4, B, and the preauthorized conditional G assembly are proved. The raw native frame producer constructs every `FreeImmersion` field from the actual F; it assumes no successful frame, quotient basis, complement, or full jet. This is an author packet for coordinator commit; no Git, new models, push, or foreign writes were used.

Contract reported: `{prov['contract_reported']}`. Existing session and exclusive scope were retained. The preceding orientation packet was reported host-committed `af8b35bac`, independently PASS `18c29ce9`; it and every other predecessor were only read.

The exact F/B targets were frozen before proof sources in `TARGET_FREEZE.json`; target compilation `build/FrameThickeningTarget-001.json` exited 0. After F/B compiled, the exact G target was separately compiled and frozen in `ASSEMBLY_TARGET_FREEZE.json`, with `build/FrameThickeningAssemblyTarget-002.json` exit 0. Both frozen source hashes remain unchanged.

- F1: `horizontal_derivative` differentiates F(z,0)=d(z) on the OPEN Ω neighborhood only. It uses native chain rule and eventual-equality derivative congruence, retaining equality-certified tangent transport. Receipt: `build/FrameThickeningHorizontal-001.json`.
- F2: the actual transported full-rank derivative is upgraded by `LinearEquiv.ofBijective` and `.toContinuousLinearEquiv`, using the proved real dimension equality 4=4. The swapped actual derivative, generic `normalQuotientEquiv`, and `Submodule.quotEquivOfEq` map the LITERAL `Complex.basisOneI` into the original disk normal quotient. `normalComplexEquiv` is never identified with that basis. Receipt: `build/FrameThickeningQuotient-001.json`.
- F3: `nativeColumn` is the equality-transported vertical derivative on Ω and zero outside Ω. Its actual total tangent section is smooth ON Ω: a smooth native source tangent section is composed with the local smooth tangentMap of F, then equality-transported in the total tangent bundle. The source section is checked with native bundle trivialization coordinates. No global smoothness of the exterior zero extension is claimed. Receipt: `build/FrameThickeningColumns-003.json`.
- F4: `actualFrameFromThickeningTarget_holds` fills every original record field and retains E.H=F, E.Omega=Ω, E.rho=ρ and the specified transported columns. Horizontal and vertical jet identities and the actual quotient basis are produced. Receipt: `build/FrameThickeningMain-002.json`. F checkpoint: `build/CHECKPOINT_F.json`; F std3/safety: `build/FrameThickeningAuditF-001.json`.
- B: `actualPrescribedBranchJetTarget_holds` retains the supplied C and both positive radii. It derives local smoothness from equality on the open original room, and differentiates that equality with an explicit native ICoord→IPlane.prod IPlane translation derivative. It proves original_axis, center_eq, and the exact casted native_full_jet. The local equation is an explicit intermediate hypothesis. Receipt: `build/FrameThickeningBranch-002.json`.
- G: `actualNormalizedPacketFromEndpointsTarget_holds` applies F and B to the actual F, with Ω'=G.Omega∩G.jets.free.Omega, δ'=min G.delta (ε/2), ρ'=min G.rho (ε/2). Both NEW maps equal F, the original rooms are retained, and both prescribed changes equal canonicalChange(σ_i). The proved canonical transition is the genuine signedSwap(σ_i), using the SAME σ_i. Smoothness/rank and source-room bounds are proved by restriction, and actual_local_transition supplies the record's unchanged chart identity. Receipt: `build/FrameThickeningAssembly-003.json`.

G is explicitly CONDITIONAL on native F smoothness/full rank/zero and the two canonical endpoint equations on the closed polydisk ε. These are intermediate actual-map inputs, not an asserted completed normalization. CLI4 exclusively owns producing them for F=G.H∘K1. This scope constructs no K and does not equate the old final map and old free map. Its new free derivative columns are obtained from F itself.

The three literal expanded native/raw consumers compile at `build/FrameThickeningConsumers-001.json`. The final all-owned gate passed at `build/FrameThickeningAudit-001.json` and `.log`: {count} declarations in {len(modules)} owned modules, including {private} private and {internal} internal/generated declarations. It scans by owning module, checks standard-three-axiom dependencies, and rejects new axioms, unsafe, partial and implementedBy. Exact F/B/G producers and all expanded consumers are asserted present, with producer axiom outputs. There is no sorry/admit/sorryAx or new mathematical axiom in accepted code. Machine summary: `build/PACKET_CHECK.json`.

All 22 task source pins match. Eleven named project supplier objects have first-resolution source/object hashes and source-matched successful receipt paths in `environment/FIRST_RESOLUTION_SUPPLIERS.json`. No dependency was rebuilt and no whole dependency bank was hashed. Existing objects and the preceding environment were reused read-only.

Compiler: {prov['compiler_version']}. Every attempt used official435, 240-second timeout and wrapper maximum 8,000,000 heartbeats; gate uses its local 600,000 limit. Peak RSS is checked after exit against 6 GiB, with largest observed value {summary['max_compiler_peak_rss_bytes']} bytes. A live RSS cap is unavailable in the inherited sandbox and is not claimed. This packet sealed after {elapsed:.1f}s, inside the 1800-second run bound.

All {len(attempts)} compiler attempts, snapshots and logs remain, including {len(failures)} failures: two tangent-section source-atlas elaborations, the initial CL-equivalence API mismatch, the first branch calculus API application, the G target binder syntax, and two extensionality tactic attempts. Current source-matched builds have {current_warning_count} style warnings, primarily unused names in deliberately explicit raw signatures; they are preserved rather than represented as zero diagnostics.

Remaining DAG: CLI4 must produce F and eliminate the canonical endpoint hypotheses; original sign/orientation suppliers then remain to be composed as required by that application. The task reports the stronger same-r cut/image realization already available at root `3e2a1d50`; it was not duplicated or newly claimed here. Generic S was never reinterpreted as a disk. Actual source-disk relocation and full original boundary marking still require genuine disk geometry. This packet does not prove a standard finite disk pair, Whitney framing zero, DET, arbitrary Casson standardness, marked geometric cancellation, proper product recognition, or the original topological Poincare theorem.

`ARTIFACTS.json` lists every regular file in this scope with SHA256, excluding the manifest itself. Seal time: {stamp}.
'''
(root/'REPORT.md').write_text(report)
files=[{'path':str(p.relative_to(root)),'bytes':p.stat().st_size,'sha256':H(p)} for p in sorted(root.rglob('*')) if p.is_file() and not p.is_symlink() and p.name!='ARTIFACTS.json']
manifest={'scope':str(root),'sealed_at':stamp,'status':'AUTHOR_F_B_AND_CONDITIONAL_G_PROVED_STD3_SAFETY_PASS','host_commit':'Coordinator-owned; no Git used','files':files,'excludes':['ARTIFACTS.json (self)']}
(root/'ARTIFACTS.json').write_text(json.dumps(manifest,indent=2)+'\n')
for p in files:assert H(root/p['path'])==p['sha256']
print(json.dumps({'status':'PASS','owned_declarations':count,'owned_modules':len(modules),'manifest_files':len(files),'manifest_sha256':H(root/'ARTIFACTS.json'),'elapsed_seconds':elapsed,'compile_attempts':len(attempts),'preserved_compile_failures':len(failures),'remaining':'CLI4 K→canonical endpoints; standard source/boundary marking and deep theorem DAG remain open.'},indent=2))
