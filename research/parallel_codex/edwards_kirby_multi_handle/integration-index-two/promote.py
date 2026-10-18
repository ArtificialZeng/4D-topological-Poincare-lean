from common import *
authorization()
assert EV.resolve() == INTENDED.resolve()
assert not (EV/'promotion.json').exists()
old,native,census=old_accepted();plan=load(EV/'manifest-preparation.json')
assert len(old)==plan['actual_filesystem_source_count']
assert sha(FORMAL/'Poincare4D.lean')==plan['umbrella_before_sha256']
assert all(sha(ROOT/row['path'])==row['sha256'] for row in plan['baseline_evidence'])
records=[];staged=[];inputs={str(ROOT/row['path']):row['sha256'] for row in plan['baseline_evidence']}
for name,previous in zip(NAMES,plan['sources']):
 review=peer_record(name)
 assert review['status']=='PASS' and review==previous['peer_review']
 text,changes,imports=rewritten(name)
 assert hashlib.sha256(text.encode()).hexdigest()==previous['rewritten_sha256']
 assert changes==previous['import_changes'] and imports==previous['imports_after']
 dest=ROOT/previous['destination'];assert not dest.exists() and dest.parent.is_dir()
 staged.append((dest,text));records.append(previous)
 inputs[str(SOURCES[name])]=EXPECTED[name]
 inputs[str(GATES[name])]=review['sha256'];inputs[str(ROOT_GATES[name])]=review['root_acceptance']['sha256']
u=FORMAL/'Poincare4D.lean';body=u.read_bytes();additions=plan['planned_umbrella_imports']
assert additions==['import '+m for m in ROOT_MODULES]
assert all(line not in body.decode().splitlines() for line in additions)
assert load(EV/'old759-canonical-source-hashes.json')==old and load(EV/'old759-native-object-hashes.json')==native and load(EV/'old17975-name-owners.json')==census
save('research-input-hashes.json',inputs);(EV/'umbrella-before.lean').write_bytes(body)
for dest,text in staged:dest.write_text(text)
u.write_bytes(body+(b'' if body.endswith(b'\n') else b'\n')+('\n'.join(additions)+'\n').encode())
actual=source_inventory();assert actual=={**old,**{r['destination']:r['rewritten_sha256'] for r in records}}
assert len(actual)==len(old)+len(records)
save('manifest.json',{**plan,'status':'IMPORT_ONLY_CANONICAL_PROMOTION_PERFORMED','canonical_writes_performed':True,'actual_canonical_source_count':len(actual)})
save('promotion.json',dict(recorded_utc=utc(),old_canonical_source_count=len(old),actual_canonical_source_count=len(actual),old_name_owner_count=len(census),sources=records,root_modules=ROOT_MODULES,umbrella_added_imports=additions,umbrella_sha256=sha(u),proof_bodies_preserved=True,integrator_authored=[],integrator_peer_reviewed_targets=INTEGRATOR_PEER_REVIEWED))
progress('import_only_promotion_performed',status='verifying',canonical_writes_performed=True,canonical_source_count=len(actual))
print('Promoted exact import-only9; actual filesystem inventory',len(actual),flush=True)
