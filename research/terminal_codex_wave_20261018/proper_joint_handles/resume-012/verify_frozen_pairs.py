from pathlib import Path
import hashlib,json
R=Path(__file__).resolve().parent;ROOT=R.parents[3];OLD=R.parent/'resume-011';peer=R.parent.parent/'parametric_compactification/resume-019';ev=R/'evidence'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
new=read(ev/'import-provenance.json');prior=read(peer/'evidence/actual-loader-provenance.json');prior={n:d for n,d in prior.items() if n not in ['NativeFiniteAttachmentAxiomAudit','NativeFiniteAttachmentAuditCheck']};assert set(new)==set(prior)
for n,d in new.items():
 p=prior[n];assert Path(d['source']).resolve()==(ROOT/p['source']).resolve() and sha(d['source'])==p['source_sha256']
 assert Path(d['physical_object']).resolve()==Path(p['physical_object']).resolve() and sha(d['physical_object'])==p['sha256']
f=read(OLD/'final-freeze.json')['sha256']
for n,h in f.items():assert sha(OLD/n)==h,('Frozen011 changed',n)
a=read(peer/'root-acceptance.json');assert a['status']=='ROOT_ACCEPTED'
for key,fn in [('verification_sha256','verification.json'),('report_sha256','REPORT.md')]:assert sha(peer/fn)==a[key]
freeze=peer/('FINAL_REVIEW_FREEZE.json' if (peer/'FINAL_REVIEW_FREEZE.json').exists() else 'FINAL_FREEZE.json');assert sha(freeze)==a['final_freeze_sha256']
d=dict(status='AUTHOR_ACCEPTED_DEPENDENCY_PAIRS_VERIFIED',accepted_record=str(peer/'root-acceptance.json'),accepted_record_sha256=sha(peer/'root-acceptance.json'),all_reused_import_pairs_exactly_match_accepted_peer019_native_loader=True,import_pair_count=len(new),all_frozen011_author_manifest_files_unchanged=True,frozen011_author_file_count=len(f),accepted_peer_report_verification_freeze_hashes_match_root=True,old_proof_rebuild_or_recensus=False)
(ev/'accepted-prerequisite-pairs.json').write_text(json.dumps(d,indent=2)+'\n');v=read(R/'verification.json');v['accepted_prerequisite_pair_audit']=d;(R/'verification.json').write_text(json.dumps(v,indent=2)+'\n');print('ACCEPTED_PAIRS',len(new),'FROZEN011',len(f))
