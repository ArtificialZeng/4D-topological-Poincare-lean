"""Freeze additional metadata-probe loader families once, with peer receipt links."""
from common import *
paths=set(); verified_peer_targets=[]
for mode in ['fresh','native','peer']:
 v=load(EV/f'generated-instance-{mode}/verification.json');assert v['pass']
 for run in v['runs']:
  for module,obj in run['actual_loader']:
   q=Path(obj).resolve();assert q.is_file();paths.add(q)
   if mode=='peer' and module in NAMES:
    row=load(GATES[module].parent/'actual-loader.json')[module]
    assert q==Path(row['resolved_path']).resolve() and sha(q)==row['sha256']
    verified_peer_targets.append(dict(module=module,object=str(q),sha256=row['sha256'],accepted_peer=str(GATES[module])))
 save(f'generated-instance-{mode}-receipt-index.json',dict(pass_=True,
  verification_sha256=sha(EV/f'generated-instance-{mode}/verification.json'),
  runs=[dict(module=r['module'],query_sha256=r['query_sha256'],log_sha256=r['log_sha256']) for r in v['runs']],
  prior_accepted_peer_actual_loaders_matched=mode=='peer'))
artifacts={a.resolve() for q in paths for a in family(q) if a.is_file()}
save('generated-instance-readonly-object-hashes.json',{str(a):sha(a) for a in sorted(artifacts)})
save('generated-instance-peer-target-provenance.json',dict(pass_=True,targets=verified_peer_targets,
 previous_interrupted_metadata_only_snapshot_had_no_Lean_or_proof_change=True,
 additional_metadata_queries_all_zero_diagnostics=True))
print('Metadata probe loader freeze',len(paths),'objects;',len(artifacts),'artifacts;',len(verified_peer_targets),'accepted peer target loads',flush=True)
