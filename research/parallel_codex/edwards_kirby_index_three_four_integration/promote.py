from common import *
assert not (EV/'promotion.json').exists()
old,objects,owners=old_accepted();records=[];staged=[]
assert PLAN['exact_import_only_line_changes']==15
for row in PLAN['sources']:
 n=row['original_module'];text=rewritten(n);dest=ROOT/row['destination']
 assert not dest.exists() and dest.parent.is_dir()
 assert hashlib.sha256(text.encode()).hexdigest()==row['rewritten_sha256']==sha(EV/row['preview'])
 records.append({**row,'peer_review':peer_record(n),'imports_after':re.findall(r'^import ([\w.]+)$',text,re.M)})
 staged.append((dest,text))
u=FORMAL/'Poincare4D.lean';before=u.read_bytes()
assert sha(u)==load(EV/'baseline-config-and-umbrella-hashes.json')[str(u)]
additions=PLAN['planned_umbrella_imports'];assert len(additions)==2 and all(x not in before.decode().splitlines() for x in additions)
(EV/'umbrella-before.lean').write_bytes(before)
for dest,text in staged:dest.write_text(text)
u.write_bytes(before+(b'' if before.endswith(b'\n') else b'\n')+('\n'.join(additions)+'\n').encode())
assert source_inventory()=={**old,**{r['destination']:r['rewritten_sha256'] for r in records}}
assert len(source_inventory())==777
manifest={**PLAN,'status':'IMPORT_ONLY_CANONICAL_PROMOTION_PERFORMED','root_authorization_received':True,'canonical_writes_performed':True,'actual_canonical_source_count':777,'sources':records,'baseline_evidence':[dict(path=str((EV/'PREFLIGHT_FREEZE.json').relative_to(ROOT)),sha256=sha(EV/'PREFLIGHT_FREEZE.json')),dict(path=str((EV/'ROOT_AUTHORIZATION.json').relative_to(ROOT)),sha256=sha(EV/'ROOT_AUTHORIZATION.json'))]}
save('manifest.json',manifest)
save('promotion.json',dict(recorded_utc=utc(),old_canonical_source_count=768,actual_canonical_source_count=777,old_name_owner_count=18432,sources=records,root_modules=ROOT_MODULES,umbrella_added_imports=additions,umbrella_sha256=sha(u),proof_bodies_preserved=True,integrator_authored=[],integrator_peer_reviewed_targets=INTEGRATOR_PEER_REVIEWED))
progress('import_only_promotion_performed',status='verifying',canonical_source_count=777,canonical_writes_performed=True)
print('Promoted exact import-only9 / 15 rewrites / 2 roots; filesystem777',flush=True)
