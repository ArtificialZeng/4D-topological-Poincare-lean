#!/usr/bin/env python3
"""Validate actual scoped kernel receipts, exact frozen types, and the host allowlist."""
import datetime,hashlib,json,pathlib,re
root=pathlib.Path(__file__).resolve().parent.parent
H=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(pathlib.Path(p).read_text())
now=datetime.datetime.now(datetime.timezone.utc);stamp=now.isoformat()
prov=load(root/'PROVENANCE.json');elapsed=(now-datetime.datetime.fromisoformat(prov['started_at'])).total_seconds()
assert elapsed<=1800
assert H(prov['compiler'])==prov['compiler_sha256']
for file in ['TARGET_FREEZE.json','FINITE_TARGET_FREEZE.json']:
    frozen=load(root/file);assert H(frozen['source'])==frozen['sha256']
for pin in load(root/'environment/SOURCE_PIN_CHECK.json'):
    assert pin['matches'] and H(pin['source'])==pin['actual_sha256']
for supplier in load(root/'environment/FIRST_RESOLUTION_SUPPLIERS.json'):
    assert H(supplier['source'])==supplier['source_sha256']
    assert H(supplier['first_resolved_object'])==supplier['object_sha256']
    if supplier.get('canonical_loaded_source'):
        assert supplier['canonical_loaded_source_matches_task_pin']
        assert H(supplier['canonical_loaded_source'])==supplier['source_sha256']
    assert supplier['source_matched_success_receipts'] or supplier.get('inherited_lake_evidence')
    for d in supplier['source_matched_success_receipts']:assert H(d['path'])==d['sha256']
    for d in supplier.get('inherited_lake_evidence',[]):assert H(d['path'])==d['sha256']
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
for m in modules:
    src=root/'source'/(m+'.lean')
    matches=[d for d in attempts if d['module']==m and d['exit_code']==0 and d['source_sha256']==H(src)]
    assert matches,m
    d=max(matches,key=lambda d:d['finished_at']);assert H(d['olean_path'])==d['olean_sha256'];latest[m]=d
log=pathlib.Path(latest['LocalSignedAudit']['log_path']).read_text()
markers=['LOCAL_SIGNED_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS','LOCAL_SIGNED_CP1_EXACT_EQVGEN_KERNEL_PASS','LOCAL_SIGNED_CP2_SAME_PSI_BOTH_FACTORS_PASS','LOCAL_SIGNED_EVERY_TUBE_AND_FULL_OUTER_PORT_PARAMETER_PASS','LOCAL_SIGNED_FINITE_SIGMA_EXPLICIT_SIGN_REINDEX_PASS']
for marker in markers:assert marker in log
count=int(re.search(r'^COUNT\t(\d+)$',log,re.M).group(1))
mods=[l.split('\t')[1] for l in log.splitlines() if l.startswith('MODULE\t')]
assert sorted(mods)==modules
rows=[l.split('\t') for l in log.splitlines() if l.startswith('AUDIT\t')]
private=sum(row[3]=='true' for row in rows);internal=sum(row[4]=='true' for row in rows)
failures=[{'module':d['module'],'exit_code':d['exit_code'],'receipt':d['receipt_path'],'source_snapshot':d['source_snapshot'],'log':d['log_path']} for d in attempts if d['exit_code']]
warnings=sum(pathlib.Path(d['log_path']).read_text().count('warning:') for d in latest.values())
summary={'status':'PASS','sealed_at':stamp,'elapsed_seconds':elapsed,'run_bound_seconds':1800,'exact_frozen_raw_types_unchanged':True,'CP1_exact_original_EqvGen_kernel_proved':True,'CP1_homeomorphism_and_both_every_parameter_generators_proved':True,'CP1_global_S_compactness_or_Confined_assumed':False,'CP2_arbitrary_same_psi_transport_proved':True,'CP2_both_full_outer_ports_including_normal_rim':True,'finite_Sigma_consumer_and_explicit_sign_reindex_proved':True,'normal_radius':'r/2','r_over_2_lt_a_retained_as_input':True,'radial_psi_supplier_constructed_here':False,'whole_finite_pair_or_outside_comparison_claimed':False,'owned_modules':modules,'owned_declarations':count,'private_count':private,'internal_generated_count':internal,'allowed_axioms':['propext','Classical.choice','Quot.sound'],'latest_source_bound_successes':{m:{k:d[k] for k in ['receipt_path','source_sha256','olean_path','olean_sha256']} for m,d in latest.items()},'compiler_attempts':len(attempts),'compiler_failure_count':len(failures),'preserved_failures':failures,'accepted_source_style_warning_count':warnings,'max_compiler_peak_rss_bytes':max(d['peak_rss_bytes'] for d in attempts),'live_rss_cap_enforced':False,'dependency_rebuild_count':0,'task_source_pins_matched':9,'Git_used':False,'new_models':False,'foreign_writes':False,'remaining_scope_boundary':['Root supplies/composes actual psi and cut radius inequality r/2<a; no assertion existing cut exports this bound','local finite Sigma comparison is only the local half of the future global comparison','outside source disk comparison and complete outer marking are not supplied here','specified Whitney framing zero, DET, Casson standardness/shrinking, cancellation, proper product, full original theorem are not proved by this packet']}
(root/'RECEIPT.json').write_text(json.dumps(summary,indent=2)+'\n')
prov.update({'sealed_at':stamp,'elapsed_seconds':elapsed,'all_owned_declarations':count,'all_owned_modules':len(modules),'final_gate_receipt':latest['LocalSignedAudit']['receipt_path'],'compiler_attempts':len(attempts),'preserved_compile_failures':len(failures),'closed_leaves':['CP1 exact kernel and unscaled comparison','CP2 supplied-psi comparison and every full port','optional finite Sigma comparison with original sign reindex'],'false_full_theorem_claim':False})
(root/'PROVENANCE.json').write_text(json.dumps(prov,indent=2)+'\n')
for name,module in [('FINITE','LocalSignedFinite'),('FULL_PORTS','LocalSignedFullPorts'),('FINAL','LocalSignedAudit')]:
    d=latest[module]
    (root/'build'/('CHECKPOINT_'+name+'.json')).write_text(json.dumps({'status':'PASS','sealed_at':stamp,'receipt':d['receipt_path'],'source_sha256':d['source_sha256'],'olean_sha256':d['olean_sha256']},indent=2)+'\n')
report=f'''CP1, CP2, and the optional finite Sigma local consumer are proved, with exact original every-parameter tube and full outer-port formulas. This is an author packet for host commit after writer exit; no Git, push, new models, foreign writes, or predecessor edits were used.

Contract reported: `{prov['contract_reported']}`. The native target, helper parameter definitions and output-only comparison records were compiled and frozen before proof sources: `TARGET_FREEZE.json`, success `build/LocalSignedTarget-002.json`. The later optional finite target was separately frozen before its proof: `FINITE_TARGET_FREEZE.json`, success `build/LocalSignedFiniteTarget-001.json`. Both frozen sources are unchanged. Mathlib has no `Complex.conj` identifier here; the actual raw target expresses exact complex conjugation using `Complex.conjCLE`, the same conjugation used by `planeTwist true`. This is a syntax repair to the uncompiled template, not a hypothesis change.

CP1 is independent of psi. `branchParameter` uses the literal original center+base and the literal compact normal radius r/2, with membership derived from `source_interior_radius G ha`. The two translated tube ranges are disjoint by `actual_source_disjoint G`; no separation certificate is an input. The continuous bijection from their compact disjoint union is the actual `parameterHomeomorph` onto SAME LocalDomain G i a r. It proves local compactness without assuming IsCompact S.

`physical` sends the left tube to (u,w), the right to signedSwap sigma (u,w). `physical_kernel` proves EXACTLY that the original localSetoid's EqvGen relation is physical equality. One direction excludes wrong-branch generators using actual G source separation, then inducts through EqvGen; the converse handles both same-branch and both cross-branch cases, producing an actual generating step or its symmetry. This is stronger than merely descending a map. The quotient is continuously bijective to the actual Hausdorff closed crossing, hence homeomorphic, and composition with closedPlumbingHomeomorph.symm gives the actual unscaled comparison. Left is lower; right is cell. Both generator laws hold for EVERY tube parameter. Receipts: `build/LocalSignedParameters-003.json`, `build/LocalSignedKernel-002.json`, `build/LocalSignedUnscaled-001.json`. CP1 seal and separate scoped gate within this run: `build/CHECKPOINT_CP1.json`, `build/LocalSignedAuditCP1-001.json` (92 owned declarations at that checkpoint).

CP2 consumes ONE genuinely arbitrary supplied psi. The two exact closed-ball image equations restrict psi×psi to both tube legs and to the trace port. `sphereTransport` is derived from homeomorphism preservation of frontier and frontier_closedBall', not assumed. Conjugation commutation proves psi×psi commutes with signedSwap. Existing adjunctionHomeomorph then yields the actual radial transport, with SAME tube map in both legs. Composing CP1 supplies LocalSignedComparison: its tube/sphere/disk values are literally psi, it retains psi0, and its left/right generator laws and original full-port fields are all proved. The ports quantify over every u:sphere 0 a and every w:closedBall 0 (r/2), INCLUDING the normal rim. Receipts: `build/LocalSignedRadial-002.json`, `build/LocalSignedMain-001.json`; checkpoint `build/CHECKPOINT_CP2.json`. No radial producer is claimed by this scope.

The optional finite-family theorem is also proved. Its primary input signs are indexed by Fin n, and the original sign at i is EXPLICITLY sign(kappa i). The actual map is Sigma.map kappa of the produced single-piece homeomorphisms; IsHomeomorph.sigmaMap gives its homeomorphism. Every original trace parameter is carried to the standard finite localPorts parameter. `expanded_original_sign_finite_consumer` explicitly starts with original sigma:P.representatives→Bool and uses sign=sigma∘kappa.symm. This removes any implicit sign-reindex convention. Receipt: `build/LocalSignedFinite-001.json`.

Literal expanded raw consumers compile in `build/LocalSignedConsumers-001.json`. The bare single-piece homeomorphism/full-port corollary and the original-sign finite consumer compile in `build/LocalSignedFullPorts-001.json`. They retain every Boolean side, every sphere point, and every closed normal-disk parameter. These consumers call actual proved producers; they do not assume successful quotient comparisons.

Final all-owned std3/safety PASS: `build/LocalSignedAudit-001.json` and `.log`, {count} declarations in {len(modules)} modules ({private} private, {internal} Lean-internal/generated; generated record recursors/projections are also scanned by module regardless of name). Every owned declaration, including private/generated declarations, is checked with Lean.collectAxioms and allowed only propext/Classical.choice/Quot.sound; new axioms, unsafe, partial, and implementedBy are rejected. Exact kernel, both checkpoint targets, finite target, raw consumers, and full-port consumers are asserted present, with producer axiom lists printed. Machine receipt: `RECEIPT.json`.

All nine task source pins match. `environment/FIRST_RESOLUTION_SUPPLIERS.json` records each exact first-resolved object and SHA256. Four project suppliers have source-matched standalone success receipts; the five canonical formal/DG references have pinned inherited Lake build traces and object companions. The loaded canonical source bytes are independently checked equal to the task source pins. Source hashes and object/trace hashes are recorded separately; no unavailable historical SHA256 binding is invented. No dependency was rebuilt or whole bank hashed.

Official compiler: {prov['compiler_version']}. All {len(attempts)} Lean attempts used the wrapper's 240-second bound and maximum 8,000,000 heartbeats; the audits have their local 600,000-heartbeat limit. Post-exit peak RSS is checked against 6 GiB; largest observed {summary['max_compiler_peak_rss_bytes']} bytes. The inherited sandbox cannot enforce a live RSS cap, and none is claimed. Sealing occurred after {elapsed:.1f} seconds within the 1800-second run bound.

Every attempt, source snapshot and log remains, including {len(failures)} failed compiler attempts: unavailable conjugation identifier; two parameter-injectivity/section-variable elaborations; the initial physical-kernel namespace/membership elaboration; and a conjugation simplifier mismatch. The failed kernel elaboration emitted recovery sorry/unused-tactic warnings in an exit-1 attempt. Accepted audited declarations have no sorry dependency. Current source-bound accepted builds retain {warnings} style warnings, mainly unused raw-signature names. Failures and warnings are not erased or reported as zero diagnostics.

There is no remaining gap in the frozen CP1/CP2/finite targets. Their raw inputs remain explicit: SAME G and representative, CutRadius G a, r>0, r/2<a, literal signed transition, and for CP2 the supplied psi with its image/zero/conjugation equations. This packet does NOT assert the existing cut already exports r/2<a; root owns supplying that bound and the radial producer/composition. The finite result is ONLY the local half of a future whole comparison. Generic S is not a disk. Outside source comparison, whole finite pair, corrected outer attaching mark, ambient isotopy, smooth corners, prescribed Whitney framing zero, DET, arbitrary Casson standardness/shrinking, actual cancellation, proper product and the original topological Poincare conclusion are not supplied here.

See `host_commit_files.json` for the exact worktree-relative host allowlist, and `ARTIFACTS.json` for every regular scoped file hash except its own self-hash. Seal time: {stamp}.
'''
(root/'REPORT.md').write_text(report)
worktree=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex')
paths={str(p.relative_to(worktree)) for p in root.rglob('*') if p.is_file() and not p.is_symlink()}
paths.update(str((root/n).relative_to(worktree)) for n in ['ARTIFACTS.json','host_commit_files.json'])
host={'schema_version':1,'worktree':str(worktree),'scope':str(root.relative_to(worktree)),'status':'WRITER_COMPLETE_READY_FOR_HOST_COMMIT','Git_used_by_writer':False,'files':sorted(paths)}
(root/'host_commit_files.json').write_text(json.dumps(host,indent=2)+'\n')
files=[{'path':str(p.relative_to(root)),'bytes':p.stat().st_size,'sha256':H(p)} for p in sorted(root.rglob('*')) if p.is_file() and not p.is_symlink() and p.name!='ARTIFACTS.json']
manifest={'scope':str(root),'sealed_at':stamp,'status':'AUTHOR_CP1_CP2_FINITE_RAW_AND_FULL_PORT_STD3_SAFETY_PASS','host_commit':'Coordinator-owned; no Git used','files':files,'excluded':['ARTIFACTS.json (self)']}
(root/'ARTIFACTS.json').write_text(json.dumps(manifest,indent=2)+'\n')
for p in files:assert H(root/p['path'])==p['sha256']
actual={str(p.relative_to(worktree)) for p in root.rglob('*') if p.is_file() and not p.is_symlink()}
assert actual==set(host['files'])
for f in host['files']:assert root in (worktree/f).parents
print(json.dumps({'status':'PASS','owned_declarations':count,'modules':len(modules),'manifest_files':len(files),'host_files':len(host['files']),'manifest_sha256':H(root/'ARTIFACTS.json'),'compiler_attempts':len(attempts),'preserved_failures':len(failures),'elapsed_seconds':elapsed,'remaining':'Root radial/radius inputs and outside/global/marked/deep theorem assembly remain external.'},indent=2))
