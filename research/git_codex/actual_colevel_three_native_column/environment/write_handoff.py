#!/usr/bin/env python3
"""Write final local report/handoff from the completed exact source binder."""
import json,pathlib,hashlib
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
v=json.loads((r/'VERIFICATION.json').read_text());assert v['status']=='ACTUAL_SAME_A_INTERIOR_C3_NATIVE_COLUMN_AND_COMPLETE_OLD_FORGET_SOURCE_BOUND_STD3'
b=v['parent_baseline'];d={x['module']:x for x in v['accepted']};main=d['ColevelThreeNativeColumnMain'];gate=d['AuditColevelThreeNativeColumn']
order=['ColevelThreeNativeColumnTarget','ColevelThreeCoreIdentity','ColevelThreeNativeColumnCore','ColevelThreeNativeColumnMain','AuditColevelThreeNativeColumn']
rows='\n'.join(f"| `{m}` | `{pathlib.Path(d[m]['receipt']).stem}` | `{d[m]['source_sha256']}` |" for m in order)
runtime='\n'.join(f"- `{x['constant']}` → `{x['implementation']}`" for x in v['actual_runtime_mappings'])
ret=v['entire_old_property_retention']
report=f'''# Actual SAME-A interior C3 native column — complete

The complete unchanged frozen `colevelThreeNativeColumnTarget` is supplied. For SAME original `F`, `JointRoundings A`, actual `a`, original interior `p/h₃`, smooth `g`, actual `R/B/hband/t/ht` and `t≤c-A.cut.δ`, it returns the ENTIRE original native boundary packet and the actual C3 basis-single connecting-map column. There is no successful native packet, desired LES formula, favorable core class, nonempty eligible family, basis isomorphism or native-flow success input.

```lean
import ColevelThreeNativeColumnMain

Poincare4D.ActualColevelThreeNativeColumn.actual_colevel_three_native_column
  : Poincare4D.ActualColevelThreeNativeColumn.colevelThreeNativeColumnTarget

Poincare4D.ActualColevelThreeNativeColumn.actual_colevel_three_native_column_forget
  : Poincare4D.ActualColevelThreeNativeColumn.colevelThreeNativeColumnForgetTarget
```

The second contract is a separate logical forget consumer, whose input is the new property and whose output is the COMPLETE specialized old property. It is not an extra premise of the unconditional geometric producer. Both public contracts and both complete output literals are Kernel checked. The producer literal visibly inlines the full new output body, including every old field; the forget literal visibly inlines the entire old output body. Eligible interior indices may be empty; the contracts quantify over original `p/h₃` without assuming an eligible witness exists.

## Exact retained packet and new column

The baseline is exactly `nativeThreeBoundaryProperty F A.cut a hg p h₃ lo hi R hband B t ht`. Its original general T/Y body is retained byte for byte under ONLY `T→A.cut` and `Y→upperCarrier F A`. Every original witness/formula remains: actual old-level bound, K and its original whole3-cast point formula, hK, ℓ and lowerCopy/a formula, native n with originalAttachingFamily point/value, SAME bOld/bNative, whole radialH, hgap, entire trajectory with both endpoints, literal flow and B.maps formulas, level and physical-end data, transportedH and both original LES values.

Only four conclusions are appended within those SAME witnesses:

1. `K = allUpperCore3 F A a ⟨.inl p,h₃⟩`.
2. The actual original pair-map image `H₃(K)(coreFundamentalClass)` equals the literal `colevelThreeBasisMap F A a (Finsupp.single ⟨.inl p,h₃⟩ 1)`.
3. The true relative connecting map applied to that basis single equals `H₂(bNative)(integralCanonicalSphereClass)` for the SAME native sphere witness.
4. The same connecting value also equals `H₂(bOld)(integralCanonicalSphereClass)` for the SAME old boundary witness.

`ColevelThreeCoreIdentity` proves the negative-dimension index cast equals the original WHOLE 3+2 handle index cast by equality elimination. The dimension2 positive zero is exactly preserved. It proves the full pointwise canonical-core identity and `allUpperCore3 = normalizedThreeCore`; no range equality, source reparametrization, reflection, selected sphere homeomorphism or orientation-factor premise is used. The actual old point formula identifies its original K with that same core. On the class, Finsupp single evaluation and proof irrelevance identify the actual pair map without changing its source generator or lower pair.

`ColevelThreeNativeColumnCore` calls public `actual_native_three_boundary` internally with the exact original `F/A.cut/a/hg/p/h₃/R/B/t` geometry and literal t bound. It obtains the actual 27 old fields/witnesses and returns those same fields; it does not replace K, ℓ, n, either sphere, either homotopy, hgap or the trajectory. The four appended conclusions follow from the exact K/class identity and the old producer's real LES outputs, through congruence of the genuine connecting map. The forget proof discards only those four additions and returns all 27 original fields, including the original two LES values.

The existing source generator, C3 basis, collar construction and native flow are reused, not reproved. The published C3 basis theorem is pinned as a predecessor; the new class-column proof uses its fixed actual map definition and single formula. It does not falsely claim the basis-bijection proof is needed as a direct dependency of this class identity. Source normalization and native flow/LES naturality are actual transitive dependencies through the called native producer.

This is an A-specific specialization of the old property, not an expansion or new supplier of the entire older generic-T raw. It does not construct a new original StageWitness/rounding or replace the original realized tuple. The statement is the actual eligible INTERIOR C3 column; it does not claim native-column collection for the entire all-strata C3 index set.

## Actual official validation

Four mathematical modules and one strict gate are accepted. Every current accepted module has zero warnings and matching actual successful source/object receipts, immutable source snapshots, compiler logs, exact environment snapshots and unchanged official driver.

| Module | Selected actual receipt | Source SHA-256 |
|---|---|---|
{rows}

Main001 source `{main['source_sha256']}`, object `{main['object_sha256']}`, receipt SHA `{main['receipt_sha256']}`. Final gate source `{gate['source_sha256']}`, object `{gate['object_sha256']}`, receipt SHA `{gate['receipt_sha256']}`.

The final gate checks ALL {v['owned']} owned declarations, including {v['private']} private and {v['generated']} generated declarations; actual closure {v['actual_closure']}; {len(v['suppliers'])} required genuine suppliers; two exact raw interfaces and two complete output literals. The two raw interfaces are one unconditional geometric producer and one separate logical complete-old-property forget. All allowed axioms are exactly `propext`, `Classical.choice`, `Quot.sound`. Own axioms, unsafe/partial/implemented-by replacements are rejected. The whole actual closure rejects unsafe/partial/nonstandard axioms and every mathematical implemented-by replacement; only the five named inherited runtime entries are permitted, with each actual mapping printed:

{runtime}

There are {v['official_compiler_calls']} official calls, {v['failed_attempts']} failed attempts and {v['guard_hits']} watchdog hits, with {v['heartbeat_limited_attempts']} heartbeat-limited attempts. All attempts/logs/source snapshots remain. Identity001 proved the exact cast and normalized-core identity but left one proof-irrelevance goal and reported unused section variables; Identity002 supplied the final reflexivity proof and was actual exit0, retaining one unused-T2 warning. Identity003 explicitly omits the unused class and is the accepted warning-free source; it also makes the whole normalized-core equality a direct dependency of the old K identity. Neither failed nor warning-bearing provisional source is accepted as current. No counter reset, new generator, sorry/admit/new axiom/unsafe substitute or hidden successful packet is used.

## Byte retention, provenance and environment

Raw Target001 actually compiled before suppliers. Root froze source `{v['raw_source_sha256']}` at `beec40d1ea96815912b120ebd9ccf85583308b33`; raw source and object remain unchanged. The historical first checkpoint and subsequent exact freeze ACK are both preserved. Task integration was Root-reported `6a24b6ed3`. The parent C3 publication was proof `{b['parent_proof_root_reported']}` / source `{b['parent_source_root_reported']}`, with exact predecessor verification SHA `{b['parent_verification_sha256']}` checked.

`environment/verify_source_bindings.py` passes. `VERIFICATION.json` SHA is `{sha(r/'VERIFICATION.json')}`; binder SHA is `{sha(r/'environment/verify_source_bindings.py')}`. It compares the original property body and new body exactly after only the specified T/Y substitutions; removing only the appended tail restores the specialized entire old body BYTE FOR BYTE. No whitespace normalization is used for old-body retention. Old body SHA `{ret['old_body_sha256']}`; specialized body SHA `{ret['specialized_body_sha256']}`; appended tail SHA `{ret['appended_tail_sha256']}`. Full raw-prefix + entire output literal comparison uses whitespace normalization only, separately for both contracts. Kernel checks validate both raw types and literal/forget outputs.

The environment is strict own2 + the ENTIRE unchanged C3 parent. No new provider or inherited supplement was appended. Parent SHA `{v['parent_environment_sha256']}`; current environment SHA `{v['environment_sha256']}`. All own attempts use this same environment and official driver `{v['driver_sha256']}`, with Lean4.35 / 240 s / 8 GiB live-RSS fail-closed / 8M heartbeat protections, old aliases and histories preserved. Actual parent C3 Main, old native Target/Main and normalized-core Core sources/objects/successful receipts were pinned before the new raw compile. The binder further pins actual selected primary source/object/receipt suppliers and inherited first aliases. Current library sources and actual inherited first objects are pinned independently; no fresh whole-library rebuild or undocumented historical source/object identity is claimed.

No other scope, parent, cache, source mirror, global alias or provider was modified. No Git, network or new model was used. This author compilation/gate/binder is computational source validation, not independent mathematical review of inherited proofs. All current math bytes/objects are fixed and this exclusive writer is released to Root.

This closes exactly the actual SAME-A eligible interior C3 native column and complete specialized old-property forget. The whole original integer boundary matrix, actual incidence vanishing/unit, framing zero, Whitney/DET/Casson/cancellation and original theorem remain outside this result.
'''
(r/'REPORT.md').write_text(report)
h=dict(status='COMPLETE_ACTUAL_SAME_A_INTERIOR_C3_NATIVE_COLUMN_RELEASED_TO_ROOT',task=v['task'],scope=str(r),public_import='ColevelThreeNativeColumnMain',producer='Poincare4D.ActualColevelThreeNativeColumn.actual_colevel_three_native_column',producer_target='Poincare4D.ActualColevelThreeNativeColumn.colevelThreeNativeColumnTarget',forget='Poincare4D.ActualColevelThreeNativeColumn.actual_colevel_three_native_column_forget',forget_target='Poincare4D.ActualColevelThreeNativeColumn.colevelThreeNativeColumnForgetTarget',full_literals=2,literal_names=['Poincare4D.ActualColevelThreeNativeColumn.actual_colevel_three_native_column_literal','Poincare4D.ActualColevelThreeNativeColumn.actual_colevel_three_native_column_forget_literal'],main=main,gate=gate,accepted=v['accepted'],owned=v['owned'],private=v['private'],generated=v['generated'],actual_closure=v['actual_closure'],suppliers=len(v['suppliers']),exact_targets=2,full_literals_count=2,contracts=v['contracts'],standard_axioms=v['standard_axioms'],official_calls=v['official_compiler_calls'],failed=v['failed_attempts'],guard_hits=v['guard_hits'],current_warnings=0,math_sources_objects_fixed=True,raw_freeze_root_reported=v['raw_freeze_root_reported'],whole_specialized_old_property_byte_retention=True,whole_old_generic_T_raw_expansion_claimed=False,successful_packet_original_input=False,environment=str(r/'environment/environment.json'),environment_sha256=v['environment_sha256'],parent_environment_sha256=v['parent_environment_sha256'],own2_full_parent=True,new_provider_append=False,verification=dict(path=str(r/'VERIFICATION.json'),sha256=sha(r/'VERIFICATION.json')),binder=dict(path=str(r/'environment/verify_source_bindings.py'),sha256=sha(r/'environment/verify_source_bindings.py')),report=dict(path=str(r/'REPORT.md'),sha256=sha(r/'REPORT.md')),Git_operations=False,independent_review_claimed=False,original_theorem_complete=False,scope_boundary=v['scope_boundary'],remaining_work='Root final Git publication and adjacent original integer 3-to-2 boundary-matrix consumer; no author work remains in this exclusive scope.')
(r/'HANDOFF.json').write_text(json.dumps(h,indent=2)+'\n')
print(json.dumps({x:sha(r/x) for x in ['REPORT.md','HANDOFF.json','VERIFICATION.json']},indent=2))
