#!/usr/bin/env python3
"""Write local completion report/handoff from the exact successful binder."""
import pathlib,json,hashlib
r=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
v=json.loads((r/'VERIFICATION.json').read_text());assert v['status']=='ACTUAL_REAL_COMPLEX_TWO_ARBITRARY_OPEN_DOMAIN_SMOOTH_INVERSE_SOURCE_BOUND_STD3'
b=v['parent_baseline'];d={x['module']:x for x in v['accepted']};main=d['ComplexTwoOpenInverseMain'];gate=d['AuditComplexTwoOpenInverse']
rows='\n'.join(f"| `{m}` | `{pathlib.Path(d[m]['receipt']).stem}` | `{d[m]['source_sha256']}` |" for m in ['ComplexTwoOpenInverseTarget','ComplexTwoOpenInverseCore','ComplexTwoOpenInverseMain','AuditComplexTwoOpenInverse'])
report=f'''# Actual real-two complex open-domain inverse — complete

The unchanged frozen `complexTwoOpenInverseTarget` is supplied. For arbitrary `F : ℂ→ℂ`, open `V`, arbitrary `x∈V`, real `ContDiffOn ℝ ∞ F V` and invertible actual real derivative `fderiv ℝ F x`, it produces

```lean
∃ P : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞,
  x∈P.source ∧ P.source⊆V ∧ (∀ z,P z=F z)
```

The public direct consumer is:

```lean
import ComplexTwoOpenInverseMain
Poincare4D.ActualComplexTwoOpenInverse.actual_complex_two_open_inverse
  : Poincare4D.ActualComplexTwoOpenInverse.complexTwoOpenInverseTarget
```

`actual_complex_two_open_inverse_literal` writes the entire frozen raw interface and full output. `IPlane` is the actual existing `Poincare4D.ManifoldRelativeImmersion.IPlane := 𝓘(ℝ,ℂ)`, not the ambient ℂ×ℂ model. `PartialDiffeomorph` structurally supplies open source and target, both genuine inverse identities on those domains, forward smoothness on the whole source and inverse smoothness on the whole target. No successful inverse, chosen chart or smooth inverse is a caller premise. The real derivative permits general real-smooth complex-plane functions; no complex-analytic hypothesis is introduced.

## Actual proof

The proof adapts the preserved earlier project template while using the already loaded genuine mathlib normed inverse theorem directly in ℂ at arbitrary x.

1. Actual open-domain smoothness gives `ContDiffAt ℝ ∞ F x` and the actual derivative at x. The invertibility input supplies its real continuous linear equivalence A.
2. Continuity of the actual derivative and the real open neighborhood of invertible continuous linear maps provide an open U about x where every derivative is actually invertible.
3. The genuine `ContDiffAt.toOpenPartialHomeomorph` yields E with forward function F and x in its source. Restricting to `V∩U` gives R with x in R.source and R.source⊆V.
4. Forward smoothness is the restriction of the original hF. For EVERY z in R.target, `R.map_target` puts R.symm z in R.source⊆V∩U. The actual derivative B there and actual smoothness of F there allow `R.contDiffAt_symm`. Thus inverse smoothness is proved throughout the open target, not merely at F(x).
5. R is assembled into the actual `PartialDiffeomorph IPlane IPlane ℂ ℂ ∞`. Its underlying forward function is F globally, so the full point formula is reflexive. Source containment is explicitly returned.

The existing Ambient4D-only `SmoothInverse.smooth_inverse_on_open` at 0 is not instantiated, changed or shadowed. The final actual dependency closure explicitly rejects a reference to `Poincare4D.ActualDoublePointNormalForm.smooth_inverse_on_open`. Its original source and first object remain pinned as template context only. No new provider is appended and no inverse-function mathematics is reproved.

## Official validation and source binding

Three mathematical modules and one strict gate are accepted; all are actual exit0 with zero warnings and standard axioms only.

| Module | Actual selected receipt | Source SHA-256 |
|---|---|---|
{rows}

Main001 source `{main['source_sha256']}`, object `{main['object_sha256']}`, receipt SHA `{main['receipt_sha256']}`. Final gate source `{gate['source_sha256']}`, object `{gate['object_sha256']}`, receipt SHA `{gate['receipt_sha256']}`.

The gate checks ALL {v['owned']} owned declarations ({v['private']} private, {v['generated']} generated), actual closure {v['actual_closure']}, {len(v['suppliers'])} actual suppliers, one exact raw and one complete literal. Allowed axioms are precisely `propext`, `Classical.choice`, `Quot.sound`. Own axioms/unsafe/partial/implemented-by replacement are rejected. The whole closure rejects unsafe/partial/nonstandard axioms and mathematical implemented-by replacement, permitting only the five named inherited core runtime entries with actual mappings logged. Normed inverse/source-membership/restriction/whole-target inverse-smoothness/linear-equivalence-neighborhood/derivative-continuity suppliers are actual closure members, as are the actual IPlane and PartialDiffeomorph definitions.

All {v['official_compiler_calls']} actual official compiler calls passed: {v['failed_attempts']} failures, {v['guard_hits']} watchdog hits and {v['heartbeat_limited_attempts']} heartbeat-limited attempts. No attempt or counter is reset. No sorry/admit/new axiom/unsafe substitute/hidden inverse-success hypothesis is used.

`environment/verify_source_bindings.py` passes. `VERIFICATION.json` SHA `{sha(r/'VERIFICATION.json')}`; binder SHA `{sha(r/'environment/verify_source_bindings.py')}`. It binds exact current sources/objects and all successful receipt/log/snapshot/environment/driver data, compares the complete literal to the frozen raw modulo whitespace only, verifies arbitrary x/real ℂ/source⊆V/global F/all-target proof hooks, and pins the true inverse/model providers. The IPlane primary source and actual first object match the preserved successful `ManifoldRelativeTarget-003` source/object receipt. Current primary library sources and actual inherited first objects are independently pinned; no fresh library rebuild or undocumented historical source/object identity is claimed. This is author compilation/computational source validation, not independent mathematical review.

## Immutable parent and scope boundary

Root froze exact raw source `{v['raw_source_sha256']}` at proof `d15b8906af5d51eeee07f575d60bc57bc4d078cc` / source `509726c4901133be10618c792cf5aff5396f430a`. Raw bytes and object remain unchanged. The initial checkpoint and later exact freeze ACK are both retained.

Root-created environment is exact own2 + the ENTIRE pinned `actual_original_protected_field_euler` parent: {b['parent_paths']} parent paths, {b['new_paths']} total. Parent environment SHA `{v['parent_environment_sha256']}`; own environment SHA `{v['environment_sha256']}`. Official driver `{v['driver_sha256']}` remains unchanged, preserving Lean4.35 / 240 s / 8-GiB live-RSS fail-closed / 8M-heartbeat protections. No parent, environment, library/cache, provider, global alias, old SmoothInverse or other scope was changed. No Git, network or new model was used. Parent legacy NativeInteriorCharts alias metadata is retained as inherited context, not relabeled as a new source-bound build; no ancestor counts are merged.

Public math/audit sources and objects are fixed and this writer is released to Root. The direct SAME cap/g/G/Q mixed-hit continuation is a separate Root consumer. This leaf establishes no global ambient inverse, mixed-hit theorem or original topological theorem; the original full theorem remains unproved.
'''
(r/'REPORT.md').write_text(report)
h=dict(status='COMPLETE_ACTUAL_COMPLEX_REAL_TWO_OPEN_INVERSE_RELEASED',task=v['task'],scope=str(r),public_import='ComplexTwoOpenInverseMain',public_theorem='Poincare4D.ActualComplexTwoOpenInverse.actual_complex_two_open_inverse',target='Poincare4D.ActualComplexTwoOpenInverse.complexTwoOpenInverseTarget',literal='Poincare4D.ActualComplexTwoOpenInverse.actual_complex_two_open_inverse_literal',main=main,gate=gate,accepted=v['accepted'],owned=v['owned'],private=v['private'],generated=v['generated'],actual_closure=v['actual_closure'],required_suppliers=len(v['suppliers']),exact_targets=1,full_literals=1,standard_axioms=v['standard_axioms'],official_calls=v['official_compiler_calls'],failed=v['failed_attempts'],guard_hits=v['guard_hits'],current_warnings=0,math_sources_objects_fixed=True,raw_freeze_root_reported=v['raw_freeze_root_reported'],raw_source_commit_root_reported=v['raw_source_commit_root_reported'],source_subset_V=True,arbitrary_x=True,real_complex_two=True,whole_open_target_inverse_smoothness=True,actual_partial_inverse_identities=True,old_Ambient4D_theorem_not_in_actual_closure=True,SmoothInverse_unchanged_not_shadowed=True,environment=str(r/'environment/environment.json'),environment_sha256=v['environment_sha256'],parent_environment_sha256=v['parent_environment_sha256'],own2_full_parent=True,new_provider_append=False,verification=dict(path=str(r/'VERIFICATION.json'),sha256=sha(r/'VERIFICATION.json')),binder=dict(path=str(r/'environment/verify_source_bindings.py'),sha256=sha(r/'environment/verify_source_bindings.py')),report=dict(path=str(r/'REPORT.md'),sha256=sha(r/'REPORT.md')),Git_operations=False,independent_review_claimed=False,original_theorem_complete=False,scope_boundary=v['scope_boundary'],remaining_work='Root final Git publication and SAME-g mixed-hit continuation consumer; no author work remains in this exclusive scope.')
(r/'HANDOFF.json').write_text(json.dumps(h,indent=2)+'\n')
print(json.dumps({x:sha(r/x) for x in ['REPORT.md','HANDOFF.json','VERIFICATION.json']},indent=2))
