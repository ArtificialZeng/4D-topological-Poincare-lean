from common import *
assert not (EV/'promotion.json').exists();old,objects,owners=old_accepted();rows=[];staged=[]
for row in PLAN['sources']:
 n=row['original_module'];text=rewritten(n);dest=ROOT/row['destination'];assert not dest.exists()
 assert hashlib.sha256(text.encode()).hexdigest()==row['rewritten_sha256']==sha(EV/row['preview'])
 rows.append({**row,'peer_review':peer_record(n)});staged.append((dest,text))
u=FORMAL/'Poincare4D.lean';before=u.read_bytes();assert sha(u)==load(EV/'baseline-config-and-umbrella-hashes.json')[str(u)]
additions=PLAN['planned_umbrella_imports'];assert len(additions)==1 and additions[0] not in before.decode().splitlines()
(EV/'umbrella-before.lean').write_bytes(before)
for dest,text in staged:dest.write_text(text)
u.write_bytes(before+(b'' if before.endswith(b'\n') else b'\n')+('\n'.join(additions)+'\n').encode())
assert source_inventory()=={**old,**{r['destination']:r['rewritten_sha256'] for r in rows}}
assert len(source_inventory())==779
save('manifest.json',{**PLAN,'canonical_writes_performed':True,'root_execution_authorization_received':True,'actual_canonical_source_count':779,'sources':rows})
save('promotion.json',dict(recorded_utc=utc(),old_canonical_source_count=777,actual_canonical_source_count=779,old_name_owner_count=18857,sources=rows,root_modules=ROOT_MODULES,umbrella_added_imports=additions,umbrella_sha256=sha(u),proof_bodies_preserved=True,integrator_authored=[],integrator_peer_reviewed_targets=[]))
progress('import_only_promotion_performed',status='verifying',canonical_source_count=779,canonical_writes_performed=True)
print('Promoted exact generic2 / 2import rewrites / 1 root; filesystem779',flush=True)
