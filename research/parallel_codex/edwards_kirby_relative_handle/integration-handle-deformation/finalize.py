"""Finalize measured canonical nine-source integration, not mathematical peer review."""
from common import *
import subprocess
assert EV.resolve()==INTENDED.resolve() and not (EV/'FINAL_PROMOTION_FREEZE.json').exists()
authorization()
fresh=load(EV/'fresh-verification.json');lake=load(EV/'default-lake-build.json');native=load(EV/'default-native-verification.json')
assert fresh['pass'] and not fresh['staged_only'] and lake['pass'] and native['pass']
plan=load(EV/'manifest.json');reviews={n:peer_record(n) for n in NAMES}
assert all(reviews[r['original_module']]==r['peer_review'] for r in plan['sources'])
old=load(EV/'old750-canonical-source-hashes.json');oldobjects=load(EV/'old750-native-object-hashes.json')
assert all(sha(ROOT/p)==h for p,h in old.items()) and all(sha(p)==h for p,h in oldobjects.items())
assert all(sha(p)==h for p,h in load(EV/'research-input-hashes.json').items())
actual=source_inventory();assert actual=={**old,**{r['destination']:r['rewritten_sha256'] for r in plan['sources']}}
assert len(actual)==759==native['actual_canonical_source_count']
assert fresh['loaded_name_owner_count']==native['all_canonical_name_owner_count']
assert fresh['new_compiled_count']==native['new_all_compiled_count']
assert native['all_canonical_name_owner_count']-17623==native['new_all_compiled_count']
prior=load(EV/'old17623-name-owners.json');census=load(EV/'default-native-census.json');declarations=load(EV/'default-native-declarations.json')
actualnew={d['name']:d for d in declarations};expected={}
instancefresh=load(EV/'generated-instance-fresh/verification.json')
instancenative=load(EV/'generated-instance-native/verification.json')
instancepeer=load(EV/'generated-instance-peer/verification.json')
assert all(v['pass'] for v in [instancefresh,instancenative,instancepeer])
assert instancepeer['all_eight_anonymous_instances_exact_expression_match']
for field in ['shared_fact_name','isolated_side_owner','isolated_alpha_owner','umbrella_owner',
              'type_expr_sha256','value_expr_sha256']:
 assert instancefresh[field]==instancenative[field]
for field in ['exact_type_expr_equal','exact_value_expr_equal','level_params_equal','axiom_dependencies_equal']:
 assert instancefresh[field] and instancenative[field]
for short,rows in instancefresh['records'].items():
 assert {r['name']:r for r in rows}=={r['name']:r for r in instancenative['records'][short]}
renamings={r['standalone_name']:r for r in instancepeer['comparisons']}
assert len(renamings)==8 and len({r['canonical_name'] for r in renamings.values()})==7
for name in NAMES:
 peerrows=load(GATES[name].parent/'compiled-declarations.json')
 for d in peerrows:
  if d['module']!=name:continue
  newname=d['name'].replace('_private.'+name+'.','_private.'+MAP[name]+'.',1)
  assert newname not in expected
  expected[newname]={**d,'module':MAP[name],'name':newname}
matched=[];collapsed=[];mappednames=set()
for name,d in expected.items():
 renamed=renamings.get(name)
 newname=renamed['canonical_name'] if renamed else name
 assert newname in actualnew,(name,'Missing expected constant')
 a=actualnew[newname];mappednames.add(newname)
 assert a['private']==d['private'] and a['internal']==d['internal'] and set(a['axioms'])==set(d['axioms']),(name,'Changed census/axiom record')
 if a['module']!=d['module']:
  assert renamed and name=='EdwardsKirbyRelativeHandle.instFactLtRealOfNat_sideDoubling'
  assert newname==instancenative['shared_fact_name'] and d['module']==instancenative['isolated_side_owner'] and a['module']==instancenative['umbrella_owner']
  collapsed.append(dict(standalone_name=name,canonical_name=newname,standalone_owner=d['module'],canonical_owner=a['module'],exact_type_value_levels_axioms_equal=True))
 if renamed: matched.append(dict(**renamed,umbrella_owner=a['module']))
assert set(actualnew)==mappednames,'Unexplained new generated declarations'
assert len(expected)==353 and len(actualnew)==352 and len(collapsed)==1
assert len(set(expected)-set(renamings))==345
generated=dict(standalone_inventory_count=len(expected),predicted_new_owner_count=353,canonical_owned_new_count=len(actualnew),
 anonymous_instance_context_renamings=matched,exact_shared_instance_coalescing=collapsed,
 explicit_and_other_nonrenamed_constants_matched=345,no_user_explicit_declaration_omitted=True,
 old_generated_name_owners_preserved=True,private_module_prefixes_normalized=True,actual_counts_measured_not_assumed=True,proof_bodies_edited=False,
 isolated_modules_type_value_exprs_and_axioms_equal=True,default_native_umbrella_owner_verified=True,
 expression_evidence=[str((EV/p).relative_to(ROOT)) for p in ['generated-instance-fresh/verification.json','generated-instance-peer/verification.json','generated-instance-native/verification.json']])
save('generated-ownership-difference.json',generated)
counts=native['module_counts'];newcount=len(actualnew);allcount=len(census);version=subprocess.check_output([str(TOOL),'--version'],text=True).strip()
v=load(EV/'verification.json');v.update(dict(status='FINAL_IMPORT_ONLY_PROMOTION_PASS',recorded_utc=utc(),toolchain=version,integration_agent='supported_avoidance',actual_canonical_filesystem_source_count=759,actual_final_canonical_name_owner_count=allcount,old_canonical_source_count=750,accepted_baseline_name_owner_count=17623,peer_gates_all_pass_exact_hashes=True,peer_records=reviews,canonical_writes_performed=True,default_lake_executed=True,default_native_census_verified=True,new_compiled_count=newcount,module_counts=counts,actual_owner_counts_derived_not_standalone_sums=True,generated_ownership_difference=generated,integrator_authored=[],integrator_peer_reviewed_targets=INTEGRATOR_PEER_REVIEWED,scope='Import-only integration of actual spatial-side doubling, original Emb1 alpha3/conjugation/torus/bounded lift, identity extension/same-slab supported Alexander family, and original index-one handle deformation. No global E-K/Lees/Poincare completion claim.',original_poincare_formalization_complete=False));save('verification.json',v)
rows='\n'.join('| '+r['original_module']+' | '+str(counts[r['module']]['compiled'])+' | '+str(counts[r['module']]['public'])+' | `'+r['source_sha256']+'` |' for r in plan['sources'])
report=f"""# Import-only canonical integration of the actual index-one handle deformation

FINAL PASS for migration and preservation. All nine source bodies are unchanged;
only the exact import lines in promotion.json were rewritten. The umbrella imports
OriginalHandleDeformation and thereby imports the entire nine-source batch.
No Lake configuration, dependency pin, reference source, or old canonical proof
was changed. Frozen research sources and all author/peer receipts remain read-only.

Actual filesystem inventory: 759 canonical sources. Actual native name/owner
census: {allcount}; measured newly owned constants: {newcount}. This measures
verification scope and is not a completion percentage. Old 750 source bodies,
complete native artifact families, and all 17,623 prior names with exact owners
are preserved. Generated/private ownership comparison is recorded separately.

The standalone peer inventories predict 353 constants, while the canonical
umbrella owns 352. Eight anonymous local-instance names change with the module
context and map to seven canonical names. The sole coalescing pair is the two
identical anonymous `Fact (0 < (8 : ℝ))` instances in SideDoubling and
HandleAlphaThree. Separate module imports compare the full raw ConstantInfo
type and value expressions, universe parameters and collected axioms exactly;
the canonical umbrella assigns this shared name to HandleAlphaThree. Native
Lake objects and the isolated fresh objects give identical metadata. All 345
other declarations match individually after private-module-prefix normalization;
no explicit declaration is omitted. The historical 353 prediction is retained,
not adjusted by editing a proof. The measured final census is 17,975.

| Source | New compiled | Public | Frozen source SHA256 |
|---|---:|---:|---|
{rows}

Fresh9 plus the umbrella passed full-source compilation with empty logs.
All new private/generated/public constants have only propext, Classical.choice,
and Quot.sound; own axioms, unsafe/partial and implemented_by are rejected.
Native loader paths rule out research-short and author/development fallback.
The old namespace is exposed through read-only native object links in the
isolated gate, avoiding an incomplete Poincare4D namespace overlay. Old libraries
were reused, not fully rebuilt. The default Lake build really ran without a
research LEAN_PATH and the post-Lake native census/axioms match the fresh run.

Default Lake: exit {lake['exit_code']}, {lake['successful_jobs']} successful jobs,
zero new-source warnings, {lake['inherited_canonical_source_warning_count']}
inherited canonical and {lake['inherited_reference_warning_count']} inherited
reference source warnings, plus {lake['module_system_advisory_count']}
module-system advisories. The full Lake run is not zero-diagnostics; all source
warnings match the accepted750 baseline. The nine new whole-source logs are empty.

The integrator authored none of the nine mathematical targets. It independently
reviewed the first eight; OriginalHandleDeformation has the separate proper_joint
review and root acceptance. This migration is not an additional independent
mathematical review. All exact peer/root receipts and explicit root authorization
were checked before canonical writes.

The accepted local result starts with the actual original Emb1 compact-open
neighbourhood, constructs the mixed-coordinate relative torus and bounded lift,
extends to full E4, performs full-dimensional radial/Alexander operations and
restricts back to the same slab, then deforms the same original embedding with
complete physical source-boundary preservation, central unit-handle identity,
inclusion normalization and arbitrary open-Q full-time control. This is the
concrete index-one setting; global fragmentation, other handle-index producers,
E-K Theorem5.1, Lees/S2 and original Poincare completion remain unclaimed.

Toolchain: {version}. See verification.json, promotion.json,
fresh-verification.json, default-lake-build.json, default-native-verification.json,
loader/census/source-cache-control hashes and FINAL_PROMOTION_FREEZE.json.
"""
(EV/'REPORT.md').write_text(report)
(EV/'HANDOFF.md').write_text(f'Import-only9 complete; actual759/{allcount}, new{newcount}. Old750/17623 preserved. Review REPORT/verification/finalfreeze. Root alone updates main state and accepts. Original Poincare remains incomplete.\n')
progress('canonical_promotion_verified_handoff_ready',status='complete',canonical_writes_performed=True,canonical_source_count=759,canonical_name_owner_count=allcount,new_compiled_count=newcount)
files={str(p.relative_to(EV)):sha(p) for p in sorted(EV.rglob('*')) if p.is_file() and not p.is_symlink() and '__pycache__' not in p.parts and p.name!='FINAL_PROMOTION_FREEZE.json'}
save('FINAL_PROMOTION_FREEZE.json',dict(status='FINAL_IMPORT_ONLY_PROMOTION_PASS',recorded_utc=utc(),files=files,exact_source_hashes=EXPECTED,actual_canonical_source_count=759,actual_name_owner_count=allcount,new_compiled_count=newcount,integrator_peer_reviewed_targets=INTEGRATOR_PEER_REVIEWED,original_poincare_formalization_complete=False))
print('FINAL_IMPORT_ONLY_PROMOTION_PASS',759,allcount,newcount,flush=True)
