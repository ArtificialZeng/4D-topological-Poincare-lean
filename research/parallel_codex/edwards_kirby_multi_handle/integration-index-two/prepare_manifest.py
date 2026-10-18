from common import *
assert EV.resolve() == INTENDED.resolve()
old,native,census=old_accepted()
assert load(EV/'old759-canonical-source-hashes.json')==old
assert load(EV/'old759-native-object-hashes.json')==native
assert load(EV/'old17975-name-owners.json')==census
records=[]
for name in NAMES:
 text,changes,imports=rewritten(name)
 dest=FORMAL/Path(*MAP[name].split('.')).with_suffix('.lean')
 assert not dest.exists()
 records.append(dict(original_module=name,source=str(SOURCES[name].relative_to(ROOT)),source_sha256=EXPECTED[name],module=MAP[name],destination=str(dest.relative_to(ROOT)),rewritten_sha256=hashlib.sha256(text.encode()).hexdigest(),import_changes=changes,imports_after=imports,only_import_lines_changed=True,peer_review=peer_record(name)))
base=['root-acceptance.json','verification.json','promotion.json','default-native-census.json','old750-canonical-source-hashes.json','old750-native-object-hashes.json','default-native-new-object-hashes.json','FINAL_PROMOTION_FREEZE.json','default-lake-build.json','default-lake-build.log']
evidence=[dict(path=str((PREV/name).relative_to(ROOT)),sha256=sha(PREV/name)) for name in base]
for p in sorted(set(ROOT_GATES.values())):evidence.append(dict(path=str(p.relative_to(ROOT)),sha256=sha(p)))
plan=dict(status='PREPARATION_ONLY',created_utc=utc(),intended_integration_directory=str(INTENDED),canonical_writes_performed=False,actual_filesystem_source_count=len(old),accepted_name_owner_count=len(census),added_source_count=len(records),projected_source_count_not_yet_promoted=len(old)+len(records),root_modules=ROOT_MODULES,sources=records,baseline_evidence=evidence,umbrella_source='stable435/formal/Poincare4D.lean',umbrella_before_sha256=sha(FORMAL/'Poincare4D.lean'),planned_umbrella_imports=['import '+m for m in ROOT_MODULES],integrator_authored=[],integrator_peer_reviewed_targets=INTEGRATOR_PEER_REVIEWED,integrator_peer_review_claim=False,new_source_warning_count=0,inherited_canonical_source_warning_count=1,inherited_reference_warning_count=18,compiled_counts_to_be_derived_from_actual_census=True)
save('manifest-preparation.json',plan)
save('peer-gates.json',{row['original_module']:row['peer_review'] for row in records})
progress('manifest_prepared',status='preparing',canonical_writes_performed=False,old_sources=len(old),old_names_owners=len(census))
print('Prepared exact import-only9 against actual baseline',len(old),len(census),flush=True)
