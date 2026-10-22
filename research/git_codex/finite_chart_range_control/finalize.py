from pathlib import Path
from datetime import datetime,timezone
import json,hashlib,re
p=Path(__file__).resolve().parent
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
stems=['FiniteChartRangeTarget-001','FiniteChartRangeControl-002','FiniteChartRangeConsumers-001','AuditFiniteChartRange-001']
receipts=[]
for stem in stems:
 r=json.loads((p/'build'/f'{stem}.json').read_text());n=r['module']
 assert r['exit_code']==0 and r['source_stable']
 assert sha(p/f'{n}.lean')==r['source_sha256']==r['source_sha256_after']
 assert sha(Path(r['source_snapshot']))==r['source_snapshot_sha256']==r['source_sha256']
 assert sha(Path(r['log_path']))==r['log_sha256']
 assert sha(Path(r['olean_path']))==r['olean_sha256']
 assert sha(p/'environment.json')==r['environment_sha256']
 log=Path(r['log_path']).read_text()
 assert not re.search(r'^.*\.lean:[0-9]+:[0-9]+: error:',log,re.MULTILINE)
 warnings=len(re.findall(r'^.*\.lean:[0-9]+:[0-9]+: warning:',log,re.MULTILINE))
 assert warnings==(1 if n=='FiniteChartRangeControl' else 0)
 receipts.append({'module':n,'receipt':str(p/'build'/f'{stem}.json'),'source_sha256':r['source_sha256'],'olean_sha256':r['olean_sha256'],'seconds':r['seconds'],'warnings':warnings})
log=(p/'build/AuditFiniteChartRange-001.log').read_text()
assert 'UNIQUE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS' in log
count=int(re.search(r'^COUNT\t([0-9]+)$',log,re.MULTILINE).group(1))
(p/'TARGET_FREEZE.json').write_text(json.dumps({'raw_source':'FiniteChartRangeTarget.lean','source_sha256':sha(p/'FiniteChartRangeTarget.lean'),'first_success_receipt':'build/FiniteChartRangeTarget-001.json','compiled_before_Main':True,'unchanged_through_final_gate':True,'targets':['Poincare4D.ManifoldRelativeCompletion.FiniteRangeControl.finiteChartMarginTarget','Poincare4D.ManifoldRelativeCompletion.FiniteRangeControl.finiteChartPreservationTarget']},indent=2)+'\n')
dep=Path('/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/manifold_relative_immersion')
(p/'SUPPLIER_REUSE.json').write_text(json.dumps({'scope':str(dep),'source_and_current_object_hashes_observed_not_recompiled':{str(f):sha(f) for n in ['ChartCoordinateExtension','ChartRelativePasting'] for f in [dep/'source'/f'{n}.lean',dep/'objects'/f'{n}.olean']},'consumed_proofs':['segment_norm_bound','chartPath_endpoints'],'consumed_definitions':['chartPath','chartPaste','coordinateSegment','JFour','ICoord'],'existing_margin_shape_limit':'exists_chart_margin requires globally continuous c; e composed with delta is only continuous on the compact chart-source set under the raw data. New inverse-open margin uses the same actual compact-image/metric-cthickening primitive, and requires no global chart extension.','no_dependency_rebuild':True},indent=2)+'\n')
v={'task':'FINITE-CHART-RANGE-CONTROL','status':'EXACT_RAW_MARGIN_AND_ACTUAL_PATH_PASTE_PRESERVATION_AUTHOR_COMPILED_STD3_SAFETY_PASS','verified_at':datetime.now(timezone.utc).isoformat(),'mathematical_author':'Codex','full_bounded_task_proved':True,'global_manifold_relative_immersion_proved_here':False,'original_freedman_theorem_complete':False,'peer_semantic_review':'PENDING_ROOT','human_expert_review':'NOT_REVIEWED','all_owned_logical_declarations':count,'all_owned_private_generated_safety':'PASS','axiom_allowlist':['propext','Classical.choice','Quot.sound'],'compiled_receipts':receipts,'namespace':'Poincare4D.ManifoldRelativeCompletion.FiniteRangeControl','exports':['exists_compact_inverse_chart_margin','exists_finite_chart_margin','finiteChartMarginTarget_holds','chartPath_preserves_finite_constraints','preserve_future_chart_sources'],'raw_success_margin_or_preservation_input':False,'empty_index_and_empty_compacts_allowed':True,'Boundaryless_input':False,'commit_sha':None,'commit_owner':'root','next_real_consumer':'C2 finite smoothing/immersion induction: keep each future compact Ai in its actual next chart source throughout every local replacement path'}
(p/'FINAL_VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
report=f'''# Finite chart-source range control

The exact bounded task is **proved and author-compiled** on the inherited official Lean 4.35.0 C2 environment. Four current modules compile successfully. Target, Consumers and Audit have zero warnings; Main has one harmless unused-section-instance warning on its generic single-compact helper. All **{count}** owned logical declarations, including private/generated ones, pass the executed module-provenance standard-three axiom/safety gate.

## Actual exports

Import `FiniteChartRangeControl`, namespace `Poincare4D.ManifoldRelativeCompletion.FiniteRangeControl`.

`exists_finite_chart_margin e δ hδ B hB hchart A O hA hO hAO` proves a positive uniform ε from only the actual compact original geometry:

```lean
∃ ε > 0,
  (∀ z ∈ B, ∀ y, ‖y-e (δ z)‖ < ε → y ∈ e.target) ∧
  ∀ i z, z ∈ A i ∩ B → ∀ y,
    ‖y-e (δ z)‖ < ε → y ∈ e.target ∧ e.symm y ∈ O i
```

Inputs are the actual C2 partial diffeomorphism e, continuous δ, compact B with δ(B)⊆e.source, finite compact family A_i, open O_i, and the original MapsTo δ A_i O_i. There is no supplied margin, successful final range, or desired replacement. The extra whole-B target clause ensures the entire current chart path is meaningful, even for an empty future family.

`chartPath_preserves_finite_constraints` derives one such ε and proves that any actual C2 coordinate perturbation g, on an open V⊆B with c=e∘δ on V and ‖g-c‖<ε on all V, satisfies:

1. `coordinateSegment c g (t,z) ∈ e.target` for all z∈V and t∈I;
2. `MapsTo (fun z => chartPath e δ c g V (t,z)) (A i) (O i)` for every i and every t;
3. `MapsTo (chartPaste e δ g V) (A i) (O i)` for every i.

`preserve_future_chart_sources` in `FiniteChartRangeConsumers` specializes O_i to the ACTUAL `(future i).source` of arbitrary future partial diffeomorphisms, using their proved `open_source`. Thus C2's finite induction can keep all next-chart domains valid, rather than assuming their preservation.

## Genuine compact/finite proof

For one compact constraint C⊆δ⁻¹(e.source), use the actual open set
`T = e.target ∩ e.symm ⁻¹' O`. It is open because e.symm is continuous on its open target. The compact image `(e∘δ) '' C` is contained in T by the actual inverse law and original MapsTo δ C O. Metric `exists_cthickening_subset_open` supplies a genuine positive uniform coordinate margin. No metric or global chart is imposed on X.

For the finite family use C=A_i∩B. Each is compact, even though A_i need not lie entirely in the current source. A finite induction takes successive minima with the whole-B margin. Positivity is proved and the empty-family base retains that whole-B margin; no Nonempty-index, Nonempty-A_i or Nonempty-B assumption is added. Overlapping A_i impose compatible original open constraints and all survive the chosen common minimum.

At z∈V, the actual imported C2 `segment_norm_bound` bounds the entire coordinate segment by ‖g(z)-c(z)‖. The new margin puts its inverse chart value in every relevant O_i. At z∉V the literal chartPath definition is δ(z). Actual paste preservation follows from the imported `chartPath_endpoints` theorem at t=1, not from a postulated preservation predicate.

## Reuse and scope

C2's existing `ChartCoordinateExtension.exists_chart_margin` requires a globally continuous coordinate extension c. Under the specified raw data, e∘δ is continuous only on B/current source, so it cannot simply be passed as that c. The new single-compact theorem is the needed inverse-open/ContinuousOn extension of the same compact-image and metric-thickening argument. It reuses C2's actual partial charts, chartPath, chartPaste, coordinateSegment, segment bound and endpoint theorem without redoing any smoothing, immersion or coordinate extension construction. `SUPPLIER_REUSE.json` records the exact direct source/object hashes, observed read-only; dependencies were not rebuilt.

No global Boundaryless-X assumption is used; X retains C2's true four-dimensional half-space model. The pointwise preservation theorem needs no extra smoothness/continuity hypotheses on c,g beyond the stated norm bound: C2's existing replacement theorems separately supply continuity, relative germs and smoothness when used in the induction. This packet does not replace those requirements or prove the full manifold-valued relative immersion theorem.

## Actual verification and remaining work

The raw Target compiled before Main and remains unchanged. Exact raw consumers and an independently expanded literal requested margin compile. Actual `#print axioms` for all exported consumers is exactly `propext`, `Classical.choice`, `Quot.sound`. The executed gate covers every owned target/proof/consumer declaration by module provenance and rejects new axioms, unsafe, partial or implementedBy declarations. Initial failed elaboration/source snapshot is preserved; it concerned partial-map coercions and substitution under coordinateSegment, not a changed mathematical contract.

`FINAL_VERIFICATION.json` lists current receipts and source/object hashes; `READY_FOR_COMMIT.json` lists exact owned files. The genuine next consumer is C2's finite smoothing/immersion induction with all future source constraints retained. Global immersion, actual Whitney disks, DET, geometric cancellation and the complete Freedman theorem remain outside this packet.

No Git, model spawning, foreign write, dependency rebuild or account/provider change was performed. Root owns commit and integration; independent semantic acceptance is pending root.
'''
(p/'REPORT.md').write_text(report)
(p/'HANDOFF.json').write_text(json.dumps({'task':v['task'],'status':v['status'],'namespace':v['namespace'],'exports':v['exports'],'receipt':'FINAL_VERIFICATION.json','manifest':'READY_FOR_COMMIT.json','commit_sha':None,'commit_owner':'root','next_consumer':v['next_real_consumer']},indent=2)+'\n')
root=p.parents[2]
files=sorted(x for x in p.rglob('*') if x.is_file() and 'objects' not in x.relative_to(p).parts and '__pycache__' not in x.relative_to(p).parts and x.name!='READY_FOR_COMMIT.json')
manifest={**v,'files':[str(x.relative_to(root)) for x in files]+[str((p/'READY_FOR_COMMIT.json').relative_to(root))],'file_sha256':{str(x.relative_to(root)):sha(x) for x in files}}
(p/'READY_FOR_COMMIT.json').write_text(json.dumps(manifest,indent=2)+'\n')
print('PACKAGED',len(files)+1,'files;',count,'owned logical declarations; exact source/snapshot/log/environment/object hashes verified')
