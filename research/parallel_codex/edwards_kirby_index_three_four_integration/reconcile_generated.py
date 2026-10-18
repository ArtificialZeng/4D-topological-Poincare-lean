"""Exact generated metadata, including the sole authorized preserved old owner."""
from common import *
import os,subprocess,sys
mode=sys.argv[1];assert mode in ['fresh','native']
assert load(EV/'fresh-verification.json')['pass']
if mode=='native':assert load(EV/'default-native-verification.json')['pass']
out=EV/('generated-'+mode);out.mkdir(exist_ok=False)
actual=load(EV/('fresh-declarations.json' if mode=='fresh' else 'default-native-declarations.json'))
actualby={d['name']:d for d in actual};ownership=load(EV/'ownership-precheck.json');expected=ownership['records']
anonymous={n for row in ownership['anonymous_instance_inventory'] for n in row['standalone_public_instance_names']}
assert len(anonymous)==10
unmatched=[d for d in expected if d['name'] not in actualby or actualby[d['name']]['module']!=d['module']]
assert all(d['standalone_name'] in anonymous or d['name']==ALLOWED_OVERLAP for d in unmatched)
candidates={d['name'] for d in actual if d['name'].startswith(('EdwardsKirbyIndexThree.inst','EdwardsKirbyTopHandle.inst'))}
assert len(candidates)==10
loader='''open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[TARGETS]
  for (n, ci) in env.constants.toList do
    if targets.contains n then
      let owner := match env.getModuleIdxFor? n with
        | some i => env.header.moduleNames[i.toNat]!.toString
        | none => "<none>"
      let ax ← collectAxioms n
      liftIO <| IO.println ("META\\t" ++ (Json.mkObj [
        ("name",toJson n.toString),("owner",toJson owner),
        ("type_expr",toJson (reprStr ci.type)),("value_expr",toJson (reprStr (ci.value? true))),
        ("level_params",toJson (ci.levelParams.map Name.toString)),
        ("internal",toJson n.isInternalDetail),("private",toJson (isPrivateName n)),
        ("axioms",toJson (ax.toList.map Name.toString))]).compress)
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
def probe(kind,group=None):
 raw=group is not None;query=out/(kind+'.lean')
 names=group if raw else NAMES
 targets={d['standalone_name'] for d in expected if d['module'] in {MAP[n] for n in names} and d['standalone_name'] in anonymous} if raw else candidates|{ALLOWED_OVERLAP}
 query.write_text((''.join('import '+n+'\n' for n in names) if raw else 'import Poincare4D\n')+loader.replace('TARGETS',', '.join('`'+n for n in sorted(targets))))
 env=os.environ.copy()
 for k in ['LEAN_PATH','LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(k,None)
 if raw:
  peer=GATES[names[0]].parent;config=peer/('environment.json' if len(names)==8 else 'fresh/environment.json')
  env['LEAN_PATH']=load(config)['LEAN_PATH'];command=[str(TOOL),str(query)]
 elif mode=='fresh':
  env['LEAN_PATH']=load(EV/'fresh-environment.json')['LEAN_PATH'];command=[str(TOOL),str(query)]
 else:command=[str(TOOL.with_name('lake')),'env','lean',str(query)]
 p=subprocess.run(command,cwd=FORMAL,env=env,capture_output=True,text=True)
 text=p.stdout+p.stderr;(out/(kind+'.log')).write_text(text)
 assert p.returncode==0 and all(l.startswith(('META\t','LOAD\t')) for l in text.splitlines()),text
 rows=[json.loads(l.split('\t',1)[1]) for l in text.splitlines() if l.startswith('META\t')]
 assert {d['name'] for d in rows}==targets
 loaded={l.split('\t')[1]:l.split('\t')[2] for l in text.splitlines() if l.startswith('LOAD\t')}
 if raw:
  accepted=load(peer/('actual-loader.json' if len(names)==8 else 'fresh/actual-loader.json'))
  for m,path in loaded.items():
   d=accepted[m];q=Path(path).resolve()
   assert q==Path(d.get('resolved_path',d.get('physical_path'))).resolve() and sha(q)==d['sha256'],(m,q)
 else:
  accepted=load(EV/('fresh-loader.json' if mode=='fresh' else 'default-native-loader.json'))
  assert set(loaded)==set(accepted)
  assert all(Path(q).resolve()==Path(accepted[m]).resolve() for m,q in loaded.items())
  for n in NAMES:
   q=(EV/'fresh-objects' if mode=='fresh' else NATIVE)/Path(*MAP[n].split('.')).with_suffix('.olean')
   assert Path(loaded[MAP[n]]).resolve()==q.resolve() and not q.is_symlink()
  if mode=='native':assert all('/research/' not in str(Path(q).resolve()) for q in loaded.values())
 return dict(rows=rows,actual_loader=loaded,actual_object_hashes={q:sha(q) for q in loaded.values()},query_sha256=sha(query),log_sha256=sha(out/(kind+'.log')),command=command,exit_code=p.returncode)
canonical=probe('canonical')
peers=[probe('peer-index-three',NAMES[:-1]),probe('peer-top',NAMES[-1:])] if mode=='fresh' else load(EV/'generated-fresh/verification.json')['peers']
peerby={d['name']:d for p in peers for d in p['rows']};assert set(peerby)==anonymous
keys=['type_expr','value_expr','level_params','axioms','internal','private'];mapping=[]
for d in expected:
 if d['standalone_name'] not in anonymous:continue
 raw=peerby[d['standalone_name']]
 matches=[r for r in canonical['rows'] if r['owner']==d['module'] and all(r[k]==raw[k] for k in keys)]
 assert len(matches)==1,('Unexplained generated rename/coalescence',d['name'],len(matches))
 mapping.append(dict(standalone_name=d['standalone_name'],canonical_name=matches[0]['name'],canonical_owner=matches[0]['owner'],exact_full_metadata_equal=True))
raw_eq=load(EV/'equation-overlap-check/verification.json')['isolated_loads']['accepted_top']['metadata']
now_eq=next(d for d in canonical['rows'] if d['name']==ALLOWED_OVERLAP)
assert now_eq['owner']==OLD_OVERLAP_OWNER
assert all(now_eq[k]==raw_eq[k] for k in keys)
renaming={r['standalone_name']:r['canonical_name'] for r in mapping};mapped=[]
for d in expected:
 if d['name']==ALLOWED_OVERLAP:continue
 n=renaming.get(d['standalone_name'],d['name']);a=actualby[n]
 assert a['module']==d['module'] and a['internal']==d['internal'] and a['private']==d['private'] and set(a['axioms'])==set(d['axioms'])
 mapped.append(n)
assert set(mapped)==set(actualby) and len(mapped)==len(set(mapped))
if mode=='native':
 prior=load(EV/'generated-fresh/verification.json');assert mapping==prior['anonymous_full_metadata_matches']
 assert {r['name']:r for r in canonical['rows']}=={r['name']:r for r in prior['canonical']['rows']}
v=dict(mode=mode,recorded_utc=utc(),peers=peers,canonical=canonical,anonymous_full_metadata_matches=mapping,
 anonymous_renamed_count=sum(r['canonical_name']!=r['standalone_name'] for r in mapping),
 standalone_prediction_retained=len(expected),actual_new_owner_count=len(actual),
 exact_known_old_generated_overlap=now_eq,old_owner_preserved=True,
 only_one_authorized_equation_overlap=True,no_other_coalescing_or_explicit_declaration_omitted=True,
 unchanged_other_exact_name_owner_flag_axioms_matches=len(expected)-len(mapping)-1,
 proof_bodies_edited=False,pass_=True)
v['pass']=v.pop('pass_');save(str((out/'verification.json').relative_to(EV)),v)
print('GENERATED METADATA PASS',mode,'actual',len(actual),'renamed',v['anonymous_renamed_count'],'one exact old-owner equation retained',flush=True)
