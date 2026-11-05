#!/usr/bin/env python3
"""Write the local final report and handoff from the completed source binder."""
import hashlib,json,pathlib
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
v=json.loads((r/'VERIFICATION.json').read_text())
assert v['status']=='ACTUAL_FROZEN_R1_SUPPLIED_SOURCE_BOUND_STD3'
by={x['module']:x for x in v['accepted']}
main=by['ColevelCellPairMain'];core=by['ColevelCellPairCore'];gate=by['AuditColevelCellPair']
rows=[]
for m in ['ColevelCellPairTarget','ColevelFiniteSigmaPair','ColevelFiniteDisjointExcision','ColevelBaseHomotopy','ColevelCellPairComparison','ColevelCellInteriors','ColevelInclusionDiagram','ColevelComponentPairMaps','ColevelCellPairCore','ColevelCellPairMain','AuditColevelCellPair']:
 x=by[m]
 rows.append(f"| `{m}` | `{pathlib.Path(x['receipt']).stem}` | `{x['source_sha256']}` |")
runtime='\n'.join(f"- `{x['constant']}` → `{x['implementation']}`" for x in v['actual_inherited_core_implementations'])
report=f'''# Actual ALL-strata colevel cell-pair excision — complete

Task `CX-COLEVEL-CELL-PAIR-EXCISION-20261105` is supplied on the original frozen raw. The actual finite inclusion sum is bijective for every original `CutFamily F c ε` and continuous `g`, over the entire `Index F c` (interior, bottom and top), with arbitrary mixed degrees and the empty index included. No collar, lower-openness, excision success, basis, homology isomorphism or nonempty-index premise was added.

The public entry point is:

```lean
import ColevelCellPairMain

Poincare4D.ActualColevelCellPairExcision.actual_colevel_cell_sum
  : Poincare4D.ActualColevelCellPairExcision.colevelCellSumTarget
```

The alias `actual_colevel_cell_pair_excision`, complete raw literal `actual_colevel_cell_sum_literal`, and exact value theorem `actual_colevel_cell_sum_value` are also supplied. The target's entire original universal interface is written explicitly in the literal; there is no remaining named output property to expand. The value theorem identifies the output map with the sum of the genuine original pair maps, not merely an abstract isomorphism.

## Exact map and proof

`cellIntoAdjunction T j q` is literally `T.cellCopy ⟨j,q⟩`, with its actual continuous quotient inclusion. Its negative face maps to `range T.lowerCopy` by `adjunction_coherence T.inclusion T.attaching`. `colevelCellSum T` is the genuine sum of these integral relative-H₂ maps; it was defined before any isomorphism was constructed. Raw source remains byte-for-byte `{v['raw_source_sha256']}`; Raw004 object remains `e364a2185cdfc7fdf8febed3c876e2c70357d6d32b9c920d58607e9b3ed5c1b6`, frozen by Root commit `722b8464b9de4ceb427970310e535179655058f0`.

Let `X=T.adjunction`, `L=range T.lowerCopy`, `S=lowerNeighborhood T`, and `Uⱼ` be the actual image of the cell interior (the complement of its entire negative face). The proof constructs the commuting square

```text
Πⱼ H₂(cellⱼ, faceⱼ)  --actual local transfers-->  Πⱼ H₂(Uⱼ, Uⱼ∩S)
         | literal colevelCellSum                         | actual inclusion sum
         v                                                v
       H₂(X,L)                 --identity pair map-->    H₂(X,S).
```

All maps on the top, right and bottom are proved bijective, and the square is proved with the original `integralRelativeHomologyMap_comp`. This proves the original left map bijective.

- `ColevelFiniteSigmaPair` supplies a genuine all-degree finite sigma-pair decomposition, the exact inclusion-sum formula, actual inverse component maps, and both inverse identities. It uses the existing relative sigma coproduct isomorphism and its inclusion law. The integral scalar bridge is the actual additive-to-ℤ-linear construction via `map_intCast_smul`.
- `ColevelFiniteDisjointExcision` supplies the exact finite sum for disjoint open components covering the ambient space together with an open base. It consumes the real existing `disjointRelativeHomologyIso` and its original inclusion-cofan law. Its cover hypotheses are generic helper hypotheses; the final Core produces them on the same original adjunction.
- `ColevelBaseHomotopy` and `ColevelCellPairComparison` construct the actual inclusion homotopy equivalence from a fixed-base deformation, then use original absolute/subspace comparison to prove the identity ambient pair map bijective. The local face-to-collar map uses Root's real all-strata collar supplier; local interior excision uses `integralRelativeOpenExcisionIso` for the actual collar and actual face complement.
- `ColevelCellInteriors` proves quotient-preimage formulas, actual openness and pairwise disjointness of the images, and that the original lower copy together with those images covers the entire adjunction. The component homeomorphism uses the actual `T.unionHomeomorph hg` and the literal cell inclusion embedding. No openness of the lower copy is assumed.
- `ColevelInclusionDiagram` and `ColevelComponentPairMaps` prove the literal finite-sum base-expansion diagram and local naturality squares. A local transfer is exactly face-to-collar, inverse of the proved actual local open-excision map, then the real component homeomorphism. It is not an arbitrary selected map with a desired output.
- `ColevelCellPairCore` obtains Root's actual global `lowerNeighborhood` deformation internally. It supplies the open base, original lower containment, exact same-cell collar pullback and fixed-lower homotopy. It then applies genuine disjoint excision and the exact sum square. The empty index requires no separate nonempty witness.

The standalone finite-sigma bijection and component inverse identities are additional actual gate roots. The R1 proof uses the real disjoint-excision theorem; the report does not mislabel the standalone sigma wrapper as a direct R1 proof dependency.

## Actual compilation and gate

There are ten fixed mathematical modules and one final gate module. Each accepted current source/object has a matching actual successful official receipt, unchanged source snapshot, compiler log, exact environment snapshot and unchanged official driver hash. Every accepted current log has zero warnings.

| Module | Selected actual receipt | Source SHA-256 |
|---|---|---|
{chr(10).join(rows)}

Main001 source is `{main['source_sha256']}`, object `{main['object_sha256']}`, receipt SHA `{main['receipt_sha256']}`. Core002 source is `{core['source_sha256']}`, object `{core['object_sha256']}`.

Final Audit003 is actual exit 0, source `{gate['source_sha256']}`, object `{gate['object_sha256']}`, receipt SHA `{gate['receipt_sha256']}`. It checks ALL {v['owned']} owned declarations, including {v['private']} private and {v['generated']} generated declarations; actual supplier closure {v['actual_closure']}; {len(v['suppliers'])} concrete supplier requirements; one exact frozen raw and one full literal. Allowed axioms are exactly `propext`, `Classical.choice`, `Quot.sound`.

All owned declarations reject new axioms, unsafe, partial and implemented-by substitutions. The entire actual closure rejects unsafe, partial and nonstandard axioms, and rejects all implemented-by substitutions except the exact inherited runtime whitelist `Lean.Name.anonymous`, `Lean.Name.str`, `Nat.repr`, `List.attachWith`, `Array.foldlM`. Audit003 prints each actual exception mapping. Actual exceptions are:

{runtime}

`Array.foldlM` is permitted by the inherited whitelist but is not encountered in this actual closure. The gate does not whitelist mathematical providers.

## Environment and source binding

`environment/verify_receipts.py` passed. `VERIFICATION.json` SHA is `{sha(r/'VERIFICATION.json')}`; binder SHA is `{sha(r/'environment/verify_receipts.py')}`. It binds all eleven accepted modules and every historical attempt, exact full raw/literal source (whitespace only), literal cell-copy/coherence/sum hooks, actual Root collar sources/objects/receipts, selected existing library providers and compatibility aliases. It is computational/source validation, not an independent mathematical source-semantics review.

The full original parent environment is unchanged: parent SHA `{v['parent_environment_sha256']}`, 1431 paths. The raw environment is strict own2 + complete parent (1433 paths). Root explicitly authorized two append-only provider pairs after the complete prior prefix: `actual_all_strata_cell_face_collar/{{objects,source}}`, then `actual_colevel_lower_collar/{{objects,source}}`, giving 1435 then 1437 paths. No inherited supplement was appended twice and no previous first provider was shadowed. Exact manifest records prove prior absence and pin all four local-collar and all seven global-collar mathematical sources, objects and successful receipts.

Final environment SHA is `{v['environment_sha256']}`. Raw004 and earlier successful suppliers retain their original immutable environment snapshots; no final-environment rebuild of those objects is claimed. The three exact environment versions and their complete path lineage are verified in `VERIFICATION.json`. The official driver remains `{v['driver_sha256']}` and retains 240 s, 8 GiB live-RSS fail-closed monitoring and the outer 8M heartbeat limit. Local diagnostic lower heartbeat caps in the final component helper do not raise or disable those protections.

Current primary library sources and actual inherited first objects are independently pinned. Existing `Relative.Coproduct`, `Relative.DisjointExcision` and `Relative.Map` were already present in the earliest actual DG namespace forest. No library/cache rebuild or new historical source/object-equivalence claim is made. No Git, network, model, shared-source, parent-environment, alias or cache mutation was performed. Root manages final Git publication; Root-reported parent/raw provenance is recorded without inventing a local Git verification.

## Preserved history and boundary

All {v['official_compiler_calls']} official compiler receipts remain, including {v['failed_attempts']} failed attempts. Four watchdog terminations are retained (Comparison002/003 and Component003/004, each TIME_LIMIT 240 s). Two failed component diagnostic builds also hit lower local heartbeat limits, producing three diagnostic messages; those are recorded separately from the four watchdog hits. Six old warning messages remain in historical logs; every accepted current module has zero warnings.

Concrete repairs retained in history include ℤ-module scalar-instance bridges, omitted proof-only section variables, missing homotopy notation scope, dependent pair-map rewriting, and a final beta-redex in the injectivity rewrite. The formerly stalled generic equality of bundled linear maps was replaced by an explicitly typed pointwise pair-map equality; Component007, Core002 and Main001 are actual successful proofs. Audit001 rejected inherited Lean runtime metadata; Audit002 was a successful provisional gate with an insufficiently strict implementation check and is not accepted. Audit003 restores the exact five-name inherited runtime whitelist with mathematical implementation replacement rejected. No failed or provisional attempt is hidden, reset or accepted as final.

This closes exactly R1, the actual ALL-strata colevel cell-pair inclusion-sum relative-H₂ bijection. Full basis assembly, a normalized matrix, orientation/unit assertions, Whitney/DET/Casson/cancellation and the original theorem are not proved by this scope. No independent acceptance of inherited own axis/choice/shell producers is claimed. All current mathematical bytes are fixed; the scope is released to Root for publication and downstream use.
'''
(r/'REPORT.md').write_text(report)
handoff=dict(status='COMPLETE_ACTUAL_R1_GATE_BOUND_RELEASED_TO_ROOT',task=v['task'],scope=str(r),task_integration_root_reported=v['parent_baseline']['task_integration_commit_root_reported'],parent_proof_root_reported=v['parent_baseline']['parent_proof_root_reported'],parent_source_root_reported=v['parent_baseline']['parent_source_root_reported'],raw_freeze_root_reported=v['raw_freeze_root_reported'],import_module='ColevelCellPairMain',public_theorem='Poincare4D.ActualColevelCellPairExcision.actual_colevel_cell_sum',alias='Poincare4D.ActualColevelCellPairExcision.actual_colevel_cell_pair_excision',exact_target='Poincare4D.ActualColevelCellPairExcision.colevelCellSumTarget',literal='Poincare4D.ActualColevelCellPairExcision.actual_colevel_cell_sum_literal',value='Poincare4D.ActualColevelCellPairExcision.actual_colevel_cell_sum_value',main=main,core=core,gate=gate,accepted_modules=v['accepted'],all_owned=v['owned'],private=v['private'],generated=v['generated'],actual_closure=v['actual_closure'],suppliers=len(v['suppliers']),exact_raw=1,full_literals=1,standard_axioms=v['standard_axioms'],inherited_runtime_whitelist=v['inherited_core_implementedBy_whitelist'],actual_runtime_mappings=v['actual_inherited_core_implementations'],official_calls=v['official_compiler_calls'],failed_attempts=v['failed_attempts'],watchdog_hits=v['guard_hits'],heartbeat_limited_attempts=v['heartbeat_limited_attempts'],heartbeat_timeout_diagnostics=v['heartbeat_timeout_diagnostics'],historical_warning_messages=sum(x['warnings'] for x in v['attempts_preserved']),accepted_current_warnings=0,environment=str(r/'environment/environment.json'),environment_sha256=v['environment_sha256'],environment_path_counts=dict(parent=1431,raw=1433,with_local_collar=1435,final=1437),environment_lineage=v['environment_lineage'],downstream_environment_instruction='Use this complete final environment as inherited parent, or preserve your entire current first-provider prefix and append only actually missing exact provider paths after absence checks; never duplicate inherited supplements or shadow existing providers.',math_sources_objects_fixed=True,verification=dict(path=str(r/'VERIFICATION.json'),sha256=sha(r/'VERIFICATION.json')),source_binder=dict(path=str(r/'environment/verify_receipts.py'),sha256=sha(r/'environment/verify_receipts.py')),report=dict(path=str(r/'REPORT.md'),sha256=sha(r/'REPORT.md')),Git_operations_invoked=False,independent_review_claimed=False,original_theorem_complete=False,scope_boundary=v['scope_boundary'],remaining_work='Root final Git publication and downstream basis assembly; no further author work in this exclusive scope is pending.')
(r/'HANDOFF.json').write_text(json.dumps(handoff,indent=2)+'\n')
print(json.dumps({'REPORT.md':sha(r/'REPORT.md'),'HANDOFF.json':sha(r/'HANDOFF.json'),'VERIFICATION.json':sha(r/'VERIFICATION.json')},indent=2))
