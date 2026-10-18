"""Check all final imported objects against the accepted peer008 actual-loader manifest."""
from pathlib import Path
import hashlib,json
R=Path(__file__).resolve().parent;old=R.parent/'resume-008';ev=R/'evidence';ROOT=R.parents[3];peer=R.parent.parent/'periodic_lift/resume-013'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
new=json.loads((ev/'import-provenance.json').read_text())
prior=json.loads((peer/'mathematical-stage-loader.json').read_text())
assert set(new)==set(prior),(set(new)-set(prior),set(prior)-set(new))
for m,n in new.items():
 p=prior[m]
 assert Path(n['source']).resolve()==(ROOT/p['source']).resolve() and n['source_sha256']==p['source_sha256'],(m,'source changed')
 assert Path(n['physical_object']).resolve()==Path(p['physical_object']).resolve(),(m,'object target changed')
 assert n['object_sha256']==p['sha256'],(m,'object hash differs from accepted peer008 loader')
 assert sha(Path(n['source']))==p['source_sha256'] and sha(Path(n['physical_object']))==p['sha256'],m
freeze=json.loads((old/'final-freeze.json').read_text())['sha256']
for f,h in freeze.items():assert sha(old/f)==h,(f,'older author frozen file changed')
accept=R.parent.parent/'periodic_lift/resume-013/root-acceptance.json'
a=json.loads(accept.read_text());assert a['status']=='ROOT_ACCEPTED'
peer=accept.parent
assert sha(peer/'verification.json')==a['verification_sha256']
assert sha(peer/'REPORT.md')==a['report_sha256']
assert sha(peer/'FINAL_REVIEW_FREEZE.json')==a['final_freeze_sha256']
record=dict(status='AUTHOR_FROZEN_DEPENDENCY_PROVENANCE_VERIFIED',accepted_dependency_root_record=str(accept),accepted_dependency_root_record_sha256=sha(accept),all_reused_import_pairs_exactly_match_accepted_peer008_native_loader=True,import_pair_count=len(new),all_frozen008_author_manifest_files_unchanged=True,older_author_frozen_file_count=len(freeze),accepted_peer_verification_report_and_freeze_hashes_match_root_record=True)
(ev/'accepted-prerequisite-pairs.json').write_text(json.dumps(record,indent=2)+'\n')
v=json.loads((R/'verification.json').read_text());v['accepted_prerequisite_pair_audit']=record;(R/'verification.json').write_text(json.dumps(v,indent=2)+'\n')
print('ACCEPTED_PREREQUISITE_PAIRS',len(new),'FROZEN008_FILES',len(freeze))
