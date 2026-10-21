from pathlib import Path
import hashlib,json,re
r=Path(__file__).resolve().parent.parent
base=Path('/Users/zeng/Lean4D-worktrees')
roots=[
 ('codex/research/git_codex/native_actual_isolated_pair','source','291b85250da258dcd85fae1dcff456b62102fe49'),
 ('codex/research/git_codex/native_quantitative_moves','source','7e2d5334f4b7f7035a8a276f62811fe584878797'),
 ('codex/research/git_codex/native_single_target_lowering','source',None),
 ('codex/research/git_codex/native_single_target_raising','source','5e57e9bd859552874310670e0b7978124d114ba8'),
 ('codex/research/git_codex/native_restricted_goodpair','source','2cdc4d187912c6ba228be183288d00b6b3d3ec54'),
 ('deepseek-4/research/git_deepseek/DS-179-native-positive-time-change','source','bb3d80fcc461a8dbac701fa1bb44774483127b89'),
 ('deepseek-4/research/git_deepseek/DS-181-native-shrink-basin','source','6b18d37974113bcc97cdddfbbbefa88d15c90dbe'),
 ('deepseek-4/research/git_deepseek/DS-182-native-strip-restriction','source','fc4bccc77ee08a80357af59644226d61113873ae'),
 ('deepseek-4/research/git_deepseek/DS-183-native-isolated-restriction','source','c639314d3ff20d5b0069d9997229c05dda49343b'),
 ('claude/research/git_claude/native_rescaled_strip','source','aaccfbff82d9fb9ec726c2bffde8d0f6a0ce0262'),
 ('claude/research/git_claude/native_indexzero_basin_cutoff','source','e96526d07d06dda05ecb5bc02eeb7843ad5a70dd'),
 ('claude/research/git_claude/native_move_value_bands','source','d1916663d7006f01b546a1669d76394b9aa4b964'),
 ('claude/research/git_claude/native_cutoff_radius','','c9dbc5c1453532d93693e6cf1687708e0cc9684b'),
 ('claude/research/git_claude/native_goodpair_scale','','63063f4d6c6cb57d7486f0830a0b8682238f3d33')]
q_pins={'NativeSingleTargetLowering':'a44daab0f5b098299271602aadf6cac5e4a53650',
 'NativeSingleTargetLoweringFromAllPairs':'a44daab0f5b098299271602aadf6cac5e4a53650',
 'NativeLoweringModelRadii':'aff45fd20c939eb09cbdc3c0da98dce10d1cd27c',
 'NativeQuantitativeLowering':'92b187db32f376b52f2762982ceed15b99203f7c',
 'NativeQuantitativeLoweringRadii':'92b187db32f376b52f2762982ceed15b99203f7c'}
for m in ['NativeLoweringFlowTransport','NativeLoweredStrip','NativeLoweredGoodPair','NativeLoweredGoodPairFromAllPairs']:
 q_pins[m]='0d93bcf07843808cad325b5d0938dee63d7aca77'
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
index={}; owners={}; pins={}; excluded=[]
for root,sub,pin in roots:
 owner=base/root
 for f in (owner/sub).glob('*.lean'):
  if any(x in f.stem.lower() for x in ['audit','gate','probe','check']):continue
  if 'DS-182' in str(f) and f.stem=='Target':excluded.append(str(f));continue
  index.setdefault(f.stem,[]).append(f);owners[f.stem]=owner;pins[f.stem]=q_pins.get(f.stem,pin)
def imports(f):
 return [m for line in f.read_text().splitlines() if line.startswith('import ')
  for m in line.split('--',1)[0][7:].split()]
seen={};boundary=set();stack=['NativeActualIsolatedPair'];collisions={}
while stack:
 m=stack.pop()
 if m in seen:continue
 fs=index.get(m,[])
 if not fs:boundary.add(m);continue
 if len(fs)!=1:collisions[m]=[str(x) for x in fs];continue
 f=fs[0];seen[m]={'source':str(f),'imports':imports(f)};stack.extend(imports(f))
assert not collisions,collisions
assert len(seen)<=40,len(seen)
assert len(seen)==28,len(seen)
order=[];visiting=set();visited=set()
def visit(m):
 if m in visited:return
 assert m not in visiting,('CYCLE',m)
 visiting.add(m)
 for dep in seen[m]['imports']:
  if dep in seen:visit(dep)
 visiting.remove(m);visited.add(m);order.append(m)
visit('NativeActualIsolatedPair')
assert set(order)==set(seen)
basecfg=json.loads((base/'codex/research/git_codex/native_actual_isolated_pair/environment/environment.json').read_text())
oldpaths=basecfg['LEAN_PATH'].split(':');ownerpaths=[base/root for root,_,_ in roots]
def is_owned_path(p):
 try:return any(Path(p).is_relative_to(q) for q in ownerpaths)
 except ValueError:return False
retained=list(dict.fromkeys(p for p in oldpaths if not is_owned_path(p)))
removed=list(dict.fromkeys(p for p in oldpaths if is_owned_path(p)))
leanpath=[str(r/'objects')]+retained
peer=base/'codex/research/git_codex/native_actual_isolated_pair_semantic_review/READY_FOR_ROOT.json'
peerdata=json.loads(peer.read_text());peerhash={k:v['expected_sha256'] for k,v in peerdata['reviewed_source_manifest'].items()}
manifest={}
for m in order:
 f=Path(seen[m]['source']);sha=h(f)
 if str(f) in peerhash:assert sha==peerhash[str(f)],(m,'PEER HASH MISMATCH')
 target=r/'source'/(m+'.lean');assert not target.exists();target.write_bytes(f.read_bytes());target.chmod(0o444)
 assert h(target)==sha
 previous=[]
 for receipt in (owners[m]/'build').glob('*.json'):
  try:v=json.loads(receipt.read_text())
  except (ValueError,OSError):continue
  if v.get('exit_code')==0 and v.get('source_sha256')==sha:
   previous.append({'path':str(receipt),'sha256':h(receipt)})
 manifest[m]={'module':m,'origin':str(f),'staged':str(target),'source_sha256':sha,
  'staged_sha256':h(target),'root_supplied_fixed_commit':pins[m],
  'imports':seen[m]['imports'],'matching_prior_source_bound_receipts':previous}
 assert pins[m],m
bound={}
for m in sorted(boundary):
 rel=Path(*m.split('.')).with_suffix('.olean')
 found=[Path(p)/rel for p in retained if (Path(p)/rel).is_file()]
 assert found,('BOUNDARY OLEAN MISSING',m)
 p=found[0]
 bound[m]={'module':m,'resolved_olean':str(p),'olean_sha256':h(p),
  'scope':'Inherited accepted 57fc507a native bridge L2 or earlier baseline; no ancestor expansion or rebuild'}
cfg={'lean':basecfg['lean'],'LEAN_PATH':':'.join(leanpath),'cwd':str(r),'source':str(r/'source'),'objects':str(r/'objects'),
 'compile_order':order,'owned_modules':order,'mathematical_source_count':len(order),
 'baseline_acceptance':'57fc507a14eb80a918751f34a1a732c142e68833','inherited_boundary_modules':sorted(boundary),
 'removed_owned_object_paths':removed,'proof_edits':False,'full_bank_rebuild':False}
(r/'environment/environment.json').write_text(json.dumps(cfg,indent=2)+'\n')
(r/'evidence/SCOPED_SOURCES.json').write_text(json.dumps(manifest,indent=2)+'\n')
(r/'evidence/INHERITED_BOUNDARY.json').write_text(json.dumps(bound,indent=2)+'\n')
(r/'evidence/IMPORT_DAG.json').write_text(json.dumps({'order':order,'imports':seen,'boundary':sorted(boundary),'basename_collisions':collisions,
 'DS182_legacy_Target_excluded':excluded,'unimported_owner_files_excluded':sorted(set(index)-set(seen)),
 'generic_Target_origin':manifest['Target']['origin'],'commit_provenance':'Root supplied, no Git invocation'},indent=2)+'\n')
(r/'evidence/PEER_REVIEW_POINTER.json').write_text(json.dumps({'ready':str(peer),'ready_sha256':h(peer),'semantic_decision':peerdata['semantic_decision'],
 'candidate_commit':peerdata['candidate_commit'],'human_expert':peerdata['human_expert'],'not_reaudited':True},indent=2)+'\n')
print(json.dumps({'fresh_math_modules':len(order),'inherited_direct_boundaries':len(bound),'compile_order':order,'excluded_owned_object_paths':len(removed)},indent=2))
