"""Full raw expression check for the sole anonymous instance; no count forcing."""
from common import *
import os,subprocess
mode=sys.argv[1];assert mode in ['fresh','native'];assert load(EV/(mode+'-verification.json'))['pass']
out=EV/('generated-'+mode);out.mkdir(exist_ok=False)
actual=load(EV/(mode+'-declarations.json'));actualby={d['name']:d for d in actual};expected=load(EV/'ownership-precheck.json')['records']
rawinstance=load(EV/'ownership-precheck.json')['anonymous_instance_inventory'][1]['standalone_instance_names'];assert len(rawinstance)==1
candidates={d['name'] for d in actual if d['name'].startswith('EdwardsKirbyFiniteGluing.inst')};assert len(candidates)==1
loader='''private def eraseBoundBinderNames (e : Lean.Expr) : Lean.Expr :=
  match e with
  | .app f a => .app (eraseBoundBinderNames f) (eraseBoundBinderNames a)
  | .lam _ ty body bi => .lam .anonymous (eraseBoundBinderNames ty) (eraseBoundBinderNames body) bi
  | .forallE _ ty body bi => .forallE .anonymous (eraseBoundBinderNames ty) (eraseBoundBinderNames body) bi
  | .letE _ ty val body nd => .letE .anonymous (eraseBoundBinderNames ty) (eraseBoundBinderNames val) (eraseBoundBinderNames body) nd
  | .mdata md body => .mdata md (eraseBoundBinderNames body)
  | .proj str idx body => .proj str idx (eraseBoundBinderNames body)
  | _ => e
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[TARGETS]
  for (n, ci) in env.constants.toList do
    if targets.contains n then
      let i := env.getModuleIdxFor? n |>.get!
      let ax ← collectAxioms n
      liftIO <| IO.println ("META\\t" ++ (Json.mkObj [
        ("name",toJson n.toString),("owner",toJson env.header.moduleNames[i.toNat]!.toString),
        ("type_expr",toJson (reprStr ci.type)),("value_expr",toJson (reprStr (ci.value? true))),
        ("alpha_type_expr",toJson (reprStr (eraseBoundBinderNames ci.type))),
        ("alpha_value_expr",toJson (reprStr ((ci.value? true).map eraseBoundBinderNames))),
        ("level_params",toJson (ci.levelParams.map Name.toString)),
        ("internal",toJson n.isInternalDetail),("private",toJson (isPrivateName n)),
        ("axioms",toJson (ax.toList.map Name.toString))]).compress)
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
'''
def probe(raw):
 tag='peer' if raw else 'canonical';query=out/(tag+'.lean');targets=rawinstance if raw else sorted(candidates)
 query.write_text((''.join('import '+n+'\n' for n in NAMES) if raw else 'import Poincare4D\n')+loader.replace('TARGETS',', '.join('`'+n for n in targets)))
 env=os.environ.copy()
 for k in ['LEAN_PATH','LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(k,None)
 if raw:env['LEAN_PATH']=load(PEER/'evidence/environment.json')['LEAN_PATH']
 elif mode=='fresh':env['LEAN_PATH']=load(EV/'fresh-environment.json')['LEAN_PATH']
 env['PATH']=str(TOOL.parent)+':'+env.get('PATH','')
 cmd=([str(TOOL)] if raw or mode=='fresh' else [str(TOOL.with_name('lake')),'env','lean'])+[str(query)]
 p=subprocess.run(cmd,cwd=FORMAL,env=env,capture_output=True,text=True);text=p.stdout+p.stderr;(out/(tag+'.log')).write_text(text)
 assert p.returncode==0 and all(l.startswith(('META\t','LOAD\t')) for l in text.splitlines()),text[-3000:]
 rows=[json.loads(l.split('\t',1)[1]) for l in text.splitlines() if l.startswith('META\t')];assert len(rows)==1
 loaded={l.split('\t')[1]:l.split('\t')[2] for l in text.splitlines() if l.startswith('LOAD\t')}
 if raw:
  prior=load(PEER/'evidence/actual-loader.json')
  for m,q in loaded.items():assert Path(q).resolve()==Path(prior[m]['physical_path']) and sha(q)==prior[m]['sha256']
 else:
  prior=load(EV/(mode+'-loader.json'));assert set(prior)==set(loaded)
  assert all(Path(q).resolve()==Path(prior[m]).resolve() for m,q in loaded.items())
  if mode=='native':assert not any('/research/' in str(Path(q).resolve()) for q in loaded.values())
 return dict(rows=rows,actual_loader=loaded,actual_object_hashes={q:sha(q) for q in loaded.values()},query_sha256=sha(query),log_sha256=sha(out/(tag+'.log')),command=cmd,exit_code=0)
canonical=probe(False);peer=probe(True) if mode=='fresh' else load(EV/'generated-fresh/verification.json')['peer']
a=canonical['rows'][0];b=peer['rows'][0];keys=['alpha_type_expr','alpha_value_expr','level_params','internal','private','axioms']
assert all(a[k]==b[k] for k in keys) and a['owner']==MAP[NAMES[1]]
mapping={rawinstance[0]:a['name']};mapped=[]
for d in expected:
 n=mapping.get(d['standalone_name'],d['name']);actualrow=actualby[n]
 assert actualrow['module']==d['module'] and actualrow['internal']==d['internal'] and actualrow['private']==d['private'] and set(actualrow['axioms'])==set(d['axioms'])
 mapped.append(n)
assert len(mapped)==len(set(mapped)) and set(mapped)==set(actualby)
if mode=='native':assert canonical['rows']==load(EV/'generated-fresh/verification.json')['canonical']['rows']
v=dict(pass_=True,mode=mode,canonical=canonical,peer=peer,anonymous_context_mapping=mapping,anonymous_renamed_count=int(a['name']!=b['name']),full_type_value_levels_flags_axioms_alpha_exact=True,raw_type_value_preserved_in_full=True,normalization_only_bound_binder_names=True,no_free_constant_private_level_metadata_normalization=True,canonical_raw_literal_match_to_fresh_required=True,standalone_prediction_only=len(expected),actual_new_owner_count=len(actual),all_other_exact_name_owner_flag_axiom_matches=len(expected)-1,no_coalescing_or_explicit_declaration_omitted=True,proof_bodies_edited=False)
v['pass']=v.pop('pass_');save(str((out/'verification.json').relative_to(EV)),v)
print('GENERATED METADATA PASS',mode,len(actual),'renamed',v['anonymous_renamed_count'],flush=True)
