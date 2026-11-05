#!/usr/bin/env python3
"""Generate final local report and handoff from the completed exact binder."""
import json,pathlib,hashlib
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
v=json.loads((r/'VERIFICATION.json').read_text());assert v['status']=='ACTUAL_ALL_STRATA_SAME_A_C3_BASIS_SUPPLIED_SOURCE_BOUND_STD3'
b=v['parent_baseline'];d={x['module']:x for x in v['accepted']};main=d['ColevelThreeBasisMain'];gate=d['AuditColevelThreeBasis']
rows='\n'.join(f"| `{m}` | `{pathlib.Path(d[m]['receipt']).stem}` | `{d[m]['source_sha256']}` |" for m in ['ColevelThreeBasisTarget','ColevelThreeLocalPair','ColevelThreeCellExcision','ColevelThreeCoordinates','ColevelThreeAssembly','ColevelThreeBasisCore','ColevelThreeBasisMain','AuditColevelThreeBasis'])
runtime='\n'.join(f"- `{x['constant']}` → `{x['implementation']}`" for x in v['actual_runtime_mappings'])
report=f'''# Actual ALL-strata degree-three colevel basis — complete

Task `CX-COLEVEL-THREE-BASIS-20261105` supplies the entire unchanged frozen `colevelThreeBasisTarget`. For the SAME original `JointFamily F`, `JointRoundings A`, actual `a : A.cut.adjunction ≃ₜ upperCarrier F A` and continuous `g`, the literal `colevelThreeBasisMap F A a` is bijective onto integral relative H3 of `transportedLowerCut F A a`. The basis index is ALL `j : Index F c` of actual Morse degree three, including interior, bottom and top, arbitrary mixed degrees and the empty index. No n3 isomorphism, successful excision/basis, primitive class, Nonempty, all-degree3 or no-boundary hypothesis is added.

```lean
import ColevelThreeBasisMain

Poincare4D.ActualColevelThreeBasis.actual_colevel_three_basis
  : Poincare4D.ActualColevelThreeBasis.colevelThreeBasisTarget
```

`actual_colevel_three_basis_literal` writes the entire frozen universal interface explicitly, ending in bijectivity of the actual named map; there is no hidden named output property left to expand. Root can use the exact final environment as an inherited parent. No supplement or provider path was appended in this scope.

## Exact class, maps and proof

The fixed source is literally the existing `Poincare4D.ActualOriginalHandleBoundary.coreFundamentalClass` from `SourceDiskClass`. No source generator is redefined, chosen by the wanted output, reconstructed or reproved. The existing `coreFundamentalClass_primitive` supplies its true primitivity. The existing `coreFundamentalClass_boundary` retains its actual connecting-map normalization to `coreBoundaryClass`, and is separately checked as an explicit audit root. The report does not mislabel that standalone boundary theorem as a direct dependency of the basis-bijection proof.

`allCellCore3` retains the actual original negative-dimension equality cast. Its point formula is `(e q,0)` for interior and `((e q,0),0)` for BOTH physical boundary strata: positive vectors and original physical inward coordinates are literally zero. `allUpperCore3` is SAME `a` after the actual original `cellCopy` after this core. `colevelThreeBasisMap` is exactly `Finsupp.linearCombination ℤ` of the true integral relative-H3 pair maps of those cores applied to the existing source class. It is not an abstract favorable isomorphism or a basis selected by output.

1. `ColevelThreeLocalPair` reuses the existing all-degree `handleCore_relative_bijective` and `halfHandleCore_relative_bijective`; the positive-disk and physical-time contractions and pair homotopy equivalences are reused unchanged. Equality elimination specializes the true core map to degree three. It proves bijectivity of the exact frozen `allCellCore3` relative map for all three actual branches.
2. Off degree three, the module reuses `diskValue_relative_bijective k 3`. Dimensions 0, 1 and 2 use the existing local-homology vanishing above finrank; larger off-three dimensions use actual Euclidean local vanishing. Thus every off-three local relative H3 is subsingleton, without dropping any cell or assuming an empty/nonempty exception.
3. `ColevelThreeCoordinates` composes the true local core pair map with the existing source primitive class. It reuses the already proved generic finite mixed-family coordinate algebra from the C2 scope, with predicate `cellDegree=3`; all off-degree components are actually zero. The finite coordinate map is bijective including empty families. Its exact single-self and single-other values are proved.
4. `ColevelThreeCellExcision` defines `allDegreeCellSum T n` as the literal finite sum of the original relative pair inclusion maps in degree `n`. It generalizes the immutable R1 n2 inclusion-sum/base-expansion/assembly proof to arbitrary `n`, using the existing actual generic R1 helpers. The published R1 raw remains n2 and unchanged; its n2 conclusion is NOT used as a fake n3 result. The new `allDegreeCellSum_bijective T hg n` is genuinely proved internally from the actual local/global collars, exact lower-neighborhood pullback, fixed-lower homotopy, actual open disjoint cell images, true relative comparisons and disjoint open excision. No successful n3 map/collar/iso appears as an input.
5. `ColevelThreeAssembly` uses the genuine pair-homeomorphism map of SAME `a` in degree three, with the real inverse pair map. It composes that map after the true n3 cell inclusion sum and the true mixed coordinates. On single generators, the original `integralRelativeHomologyMap_comp` proves exact equality with the frozen actual upper-core class. Finsupp homomorphism extensionality proves `colevelThreeAssembly_eq_basis`, equality with the ENTIRE literal frozen Finsupp map. Actual n3 excision is supplied internally to prove the full bijection.
6. Core and Main supply the complete frozen target and its full literal with every original parameter and geometric assumption retained.

This is the actual transported original lower pair under SAME `a`; no identification with a larger entire literal sublevel is asserted.

## Actual official checks

Seven mathematical modules and one gate module are accepted, all with zero warnings and matching actual successful source/object receipts, immutable source snapshots, compiler logs, exact environment snapshots and unchanged official driver hash.

| Module | Selected actual receipt | Source SHA-256 |
|---|---|---|
{rows}

Main001 source is `{main['source_sha256']}`, object `{main['object_sha256']}`, receipt SHA `{main['receipt_sha256']}`. Final Audit source is `{gate['source_sha256']}`, object `{gate['object_sha256']}`, receipt SHA `{gate['receipt_sha256']}`.

The actual gate checks ALL {v['owned']} owned declarations, including {v['private']} private and {v['generated']} generated declarations; actual supplier closure {v['actual_closure']}; {len(v['suppliers'])} concrete supplier requirements; one exact raw and one full literal. Allowed axioms are exactly `propext`, `Classical.choice`, `Quot.sound`. Own axioms, unsafe, partial and implemented-by replacements are rejected. The whole actual closure rejects unsafe/partial/nonstandard axioms and every mathematical implemented-by replacement. Only the inherited core-runtime names `Lean.Name.anonymous`, `Lean.Name.str`, `Nat.repr`, `List.attachWith`, `Array.foldlM` are permitted, and every actually encountered mapping is printed:

{runtime}

There are {v['official_compiler_calls']} actual compiler calls, {v['failed_attempts']} failed attempts and {v['guard_hits']} watchdog hits, with {v['heartbeat_limited_attempts']} heartbeat-limited attempts. All historical receipts/logs/source snapshots remain. Assembly001 was an ordinary elaboration failure: `rw` already closed one exact single-generator goal, so the following redundant `rfl` reported no goals. Assembly002 removes that one redundant command and actually proves the full equality/bijection. No counter reset, failed provisional acceptance, sorry/admit/new axiom/unsafe substitute or hidden success is used.

## Exact environment and source provenance

Raw Target001 actually compiled before suppliers; Root then froze exact source `{v['raw_source_sha256']}` at `3721a984633fe2bd38b4716884152f481f7fe8ea`. Raw source and object remain unchanged throughout. The historical first checkpoint record is preserved and the subsequent Root freeze ACK is separately recorded. Task integration was Root-reported `acba2c956`; parent C2 publication was proof `{b['parent_proof_root_reported']}` / source `{b['parent_source_root_reported']}`. R1 and local R2 publication pins are retained in `environment/BASELINE.json`.

The environment is exact own2 + the COMPLETE verified C2 parent, including every inherited existing provider and supplement once, with no appended new provider. Parent SHA is `{v['parent_environment_sha256']}`. Final environment SHA is `{v['environment_sha256']}`. All actual own receipts use this same environment and official driver `{v['driver_sha256']}`. Lean4.35, 240-second / 8-GiB live-RSS fail-closed / 8M-heartbeat protections, explicit aliases and old histories are unchanged. No parent/library/cache/global-alias mutation, Git operation, network or new model was used.

`environment/verify_source_bindings.py` passed. `VERIFICATION.json` SHA is `{sha(r/'VERIFICATION.json')}`; binder SHA is `{sha(r/'environment/verify_source_bindings.py')}`. It checks all eight accepted sources/objects and every historical actual attempt, complete raw/literal source equality (whitespace only), exact all-three core/zero-coordinate/SAME-a/Finsupp hooks, reuse of the existing source generator, true internal n3 excision, actual selected source/object/receipt providers and inherited first aliases. SourceDiskClass actual source/object/002 receipt is pinned without rebuilding that old producer. Selected library primary sources and inherited first objects are independently pinned; no fresh whole-library compilation or unrecorded historical source/object identity is claimed. This gate/binder is computational source validation, not independent mathematical review of inherited R1/axis/choice/shell or other authors' proofs.

This closes exactly the genuine ALL-strata SAME-a integral H3 core basis. The actual original integer boundary matrix, incidence vanishing/unit results, prescribed framing zero, Whitney/DET/Casson/cancellation and the full original theorem are not supplied by this result. Mathematical bytes and objects are fixed; this exclusive writer is released to Root for publication and downstream use.
'''
(r/'REPORT.md').write_text(report)
h=dict(status='COMPLETE_ACTUAL_ALL_STRATA_C3_BASIS_RELEASED_TO_ROOT',task=v['task'],scope=str(r),public_import='ColevelThreeBasisMain',public_theorem='Poincare4D.ActualColevelThreeBasis.actual_colevel_three_basis',target='Poincare4D.ActualColevelThreeBasis.colevelThreeBasisTarget',literal='Poincare4D.ActualColevelThreeBasis.actual_colevel_three_basis_literal',additional_actual_general_degree_supplier='Poincare4D.ActualColevelThreeBasis.allDegreeCellSum_bijective',existing_source_class='Poincare4D.ActualOriginalHandleBoundary.coreFundamentalClass',main=main,gate=gate,accepted=v['accepted'],owned=v['owned'],private=v['private'],generated=v['generated'],actual_closure=v['actual_closure'],required_suppliers=len(v['suppliers']),exact_raw=1,full_literal=1,standard_axioms=v['standard_axioms'],official_calls=v['official_compiler_calls'],failed=v['failed_attempts'],watchdog_hits=v['guard_hits'],heartbeat_limited_attempts=v['heartbeat_limited_attempts'],current_warnings=0,math_sources_objects_fixed=True,raw_freeze_root_reported=v['raw_freeze_root_reported'],parent_environment_sha256=v['parent_environment_sha256'],environment=str(r/'environment/environment.json'),environment_sha256=v['environment_sha256'],own2_full_parent=True,new_provider_append=False,verification=dict(path=str(r/'VERIFICATION.json'),sha256=sha(r/'VERIFICATION.json')),binder=dict(path=str(r/'environment/verify_source_bindings.py'),sha256=sha(r/'environment/verify_source_bindings.py')),report=dict(path=str(r/'REPORT.md'),sha256=sha(r/'REPORT.md')),source_generator_rebuilt=False,actual_n3_excision_input=False,Git_operations=False,independent_review_claimed=False,original_theorem_complete=False,scope_boundary=v['scope_boundary'],remaining_work='Root final Git publication and downstream original integer 3-to-2 boundary-matrix consumer. No further author work remains in this exclusive scope.')
(r/'HANDOFF.json').write_text(json.dumps(h,indent=2)+'\n')
print(json.dumps({x:sha(r/x) for x in ['REPORT.md','HANDOFF.json','VERIFICATION.json']},indent=2))
