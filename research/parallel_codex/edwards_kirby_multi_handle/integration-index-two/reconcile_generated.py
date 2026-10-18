"""Exact metadata reconciliation, not count-forcing or a change to any proof."""
from common import *
import os,subprocess,sys
mode=sys.argv[1];assert mode in ['fresh','native']
assert load(EV/'fresh-verification.json')['pass']
out=EV/('generated-'+mode);out.mkdir(exist_ok=False)
actual=load(EV/('fresh-declarations.json' if mode=='fresh' else 'default-native-declarations.json'))
actualby={d['name']:d for d in actual}
expected=[]
for n in NAMES:
 for d in load(GATES[n].parent/'compiled-declarations.json'):
  if d['module']==n:
   expected.append({**d,'name':d['name'].replace('_private.'+n+'.','_private.'+MAP[n]+'.',1),
                    'module':MAP[n],'original_module':n,'standalone_name':d['name']})
assert len({d['name'] for d in expected})==len(expected)
unmatched=[d for d in expected if d['name'] not in actualby or actualby[d['name']]['module']!=d['module']]
assert all(d['name'].startswith('EdwardsKirbyMultiHandle.inst') for d in unmatched),unmatched
candidate_names={d['name'] for d in actual if d['name'].startswith('EdwardsKirbyMultiHandle.inst')}
rawcandidate_names={d['standalone_name'] for d in unmatched}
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
        ("axioms",toJson (ax.toList.map Name.toString))]).compress)
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
def probe(kind):
 raw=kind=='peer';query=out/(kind+'.lean')
 targets=rawcandidate_names if raw else candidate_names
 query.write_text((''.join('import '+n+'\n' for n in NAMES) if raw else 'import Poincare4D\n')+
                  loader.replace('TARGETS',', '.join('`'+n for n in sorted(targets))))
 env=os.environ.copy()
 for k in ['LEAN_PATH','LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(k,None)
 if raw:
  env['LEAN_PATH']=load(GATES['IndexTwoDeformation'].parent/'environment.json')['LEAN_PATH']
  command=[str(TOOL),str(query)]
 elif mode=='fresh':
  env['LEAN_PATH']=load(EV/'fresh-environment.json')['LEAN_PATH'];command=[str(TOOL),str(query)]
 else:command=[str(TOOL.with_name('lake')),'env','lean',str(query)]
 p=subprocess.run(command,cwd=FORMAL,env=env,capture_output=True,text=True)
 text=p.stdout+p.stderr;(out/(kind+'.log')).write_text(text)
 assert p.returncode==0 and all(l.startswith(('META\t','LOAD\t')) for l in text.splitlines()),text
 rows=[json.loads(l.split('\t',1)[1]) for l in text.splitlines() if l.startswith('META\t')]
 assert {d['name'] for d in rows}==targets
 loaded={l.split('\t')[1]:l.split('\t')[2] for l in text.splitlines() if l.startswith('LOAD\t')}
 for n in NAMES:
  if raw:
   d=load(GATES[n].parent/'actual-loader.json')[n];q=Path(loaded[n]).resolve()
   assert q==Path(d['resolved_path']).resolve() and sha(q)==d['sha256'],(n,q)
  else:
   q=(EV/'fresh-objects' if mode=='fresh' else NATIVE)/Path(*MAP[n].split('.')).with_suffix('.olean')
   assert Path(loaded[MAP[n]]).resolve()==q.resolve()
 if not raw and mode=='native':assert all('/research/' not in str(Path(q).resolve()) for q in loaded.values())
 return dict(rows=rows,actual_loader=loaded,query_sha256=sha(query),log_sha256=sha(out/(kind+'.log')),command=command,exit_code=p.returncode)
canonical=probe('canonical')
if mode=='fresh':peer=probe('peer')
else:peer=load(EV/'generated-fresh/verification.json')['peer']
mapping=[]
for old in unmatched:
 raw=next(r for r in peer['rows'] if r['name']==old['standalone_name'])
 matches=[r for r in canonical['rows'] if r['owner']==old['module'] and
          all(r[k]==raw[k] for k in ['type_expr','value_expr','level_params','axioms'])]
 assert len(matches)==1,('Metadata differs or ownership coalesces: stop and require isolated-module proof',old['name'],len(matches))
 mapping.append(dict(standalone_name=old['standalone_name'],canonical_name=matches[0]['name'],
                     original_module=old['original_module'],canonical_owner=matches[0]['owner'],
                     exact_type_value_levels_axioms_equal=True))
renaming={d['standalone_name']:d for d in mapping};mapped=[]
for d in expected:
 n=renaming.get(d['standalone_name'],{}).get('canonical_name',d['name']);a=actualby[n]
 assert a['module']==d['module'] and a['private']==d['private'] and a['internal']==d['internal'] and set(a['axioms'])==set(d['axioms'])
 mapped.append(n)
assert set(mapped)==set(actualby) and len(mapped)==len(set(mapped)), 'Unexplained collision or generated declaration'
if mode=='native':
 fresh=load(EV/'generated-fresh/verification.json')
 assert mapping==fresh['context_renamings']
 assert {r['name']:r for r in canonical['rows']}=={r['name']:r for r in fresh['canonical']['rows']}
sources={}
for n in sorted({d['original_module'] for d in unmatched}):
 lines=[dict(line=i,text=l) for i,l in enumerate(SOURCES[n].read_text().splitlines(),1) if l.startswith('local instance :')]
 assert len(lines)==sum(d['original_module']==n for d in unmatched)
 sources[n]=dict(source=str(SOURCES[n].relative_to(ROOT)),sha256=sha(SOURCES[n]),anonymous_declarations=lines)
v=dict(mode=mode,recorded_utc=utc(),peer=peer,canonical=canonical,context_renamings=mapping,
 standalone_prediction=len(expected),actual_new_owner_count=len(actual),anonymous_renamed_count=len(mapping),
 other_exact_name_owner_axioms_matches=len(expected)-len(mapping),
 no_coalescing_or_explicit_user_declaration_omission=True,proof_bodies_edited=False,
 sources=sources)
v['pass']=True;save(str((out/'verification.json').relative_to(EV)),v)
print('GENERATED METADATA PASS',mode,len(expected),len(actual),len(mapping),'renamings; no collision',flush=True)
