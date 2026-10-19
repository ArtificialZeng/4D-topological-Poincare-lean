from pathlib import Path
B=Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex'); W=B/'locally_finite_proper_rays'; A=B/'parametric_manifold_embedding'
s=(A/'verify.py').read_text()
def rep(x,y):
 global s
 assert s.count(x)==1,(x,s.count(x));s=s.replace(x,y)
rep('"""Fresh complete parametric manifold embedding audit."""','"""Author empty-prefix locally finite original-space proper curves; old provenance unchanged."""')
rep("mods = ['ParametricManifoldEmbedding']","mods = ['LocallyFiniteProperRays']")
rep("peer = W.parent / 'regular_family_spatial_limit_peer'","peer = W.parent / 'lashof_proper_ray_foundation_peer'")
rep("'4aa39627c63d4685b7a3c08f7cdd69ba42d09a4d261a078f870539256cda1027'","'c6fe44c12e4eda3d611d1f742486bf6e2490d566a4d65654a1938ccdb6482d38'")
rep("bank = read(bankfile)","bank = {m:{**r,'sha256_before':r['object_sha256']} for m,r in read(bankfile).items()}")
rep("""freshfile = peer / 'evidence/fresh-source-object-pairs.json'
pin(freshfile)
for m, row in read(freshfile).items():
    bank[m] = {**row, 'sha256_before':row['object_sha256']}""", """freshfile = peer / 'evidence/verification.json'
pin(freshfile, '8f5aa5dbe98aa2c0590e2f881d116cd9cf524b3a4f347f97943a3e787457ef0d')
for m, row in read(freshfile)['objects'].items():
    bank[m] = {'source':row['source'],'source_sha256':row['source_sha256'],
       'physical_object':str(Path(row['path']).resolve(strict=True)),
       'sha256_before':row['sha256'],'provenance':'PREVIOUS_INTERNAL_NONAUTHOR_FRESH_OBJECT_UNCHANGED'}
current_only = read(peer / 'evidence/native-current-only-provenance.json')
pin(peer / 'evidence/native-current-only-provenance.json')""")
rep("scope='AUTHOR fresh1 actual manifold parametric openness and regular omission bridge; not tube production, B, S2 or Poincare'","scope='AUTHOR fresh1 original-space locally finite whole proper curves; prior peer reused; twenty-one old native snapshots NOT_RECONFIRMED; no embedding/flatness/disjointness/tube/B/S2 claim'")
rep('import LashofHandleContract','import ProperRay')
rep('#[`ParametricManifoldEmbedding]','#[`LocallyFiniteProperRays]')
rep('''#print ParametricManifoldEmbedding.isOpenEmbedding_of_fiberwise_injective
#print ParametricManifoldEmbedding.regular_omission_of_slice_embeddings
#print axioms ParametricManifoldEmbedding.real_translation_example''','''#print LashofLocallyFiniteProperRays.exists_locallyFinite_proper_rays
#print LashofLocallyFiniteProperRays.exists_end_through
#print axioms LashofLocallyFiniteProperRays.real_nat_example
#print axioms LashofLocallyFiniteProperRays.real_general_producer_example''')
rep("for p in [W/'SOURCE_FREEZE.json',W/'TARGET.md',Path(__file__),tool,priorfile,reader,EV/'environment.json']: pin(p)","for p in [W/'SOURCE_FREEZE.json',W/'TARGET.md',W/'PROOF_NOTES.md',Path(__file__),tool,priorfile,reader,EV/'environment.json']: pin(p)")
rep("save('inherited-source-object-pairs.json', pairs)","save('inherited-source-object-pairs.json', pairs)\nsave('native-current-only-provenance.json', {m:current_only[m] for m in current_only if m in prior})")
rep("'status':'AUTHOR_FRESH1_ALL_OWNED_PASS_PENDING_NONAUTHOR'","'status':'AUTHOR_FRESH1_ALL_OWNED_PASS_PENDING_NONAUTHOR','prior_current_native_provenance_not_reconfirmed':sum(m in prior for m in current_only),'prior_fresh_peer_objects_reused':len(read(freshfile)['objects']),'own_prior_single_ray_author_role':True,'no_own_or_opposite_acceptance_of_prior_closure_claimed':True")
(W/'verify.py').write_text(s)
compile(s,str(W/'verify.py'),'exec')
print('AUTHOR runner prepared')
