"""Isolated native ConstantInfo comparison for canonical anonymous instances.

Does not elaborate or modify any proof. Each import is a separate Lean process.
"""
from common import *
import os, subprocess

mode = __import__('sys').argv[1]
assert mode in ['fresh', 'native', 'peer']
out = EV / ('generated-instance-' + mode)
out.mkdir(exist_ok=True)
modules = ['SideDoubling', 'HandleAlphaThree', 'RelativeCylinderTorus',
           'HandleConjugatedFamily', 'HandleTorusFamily', 'HandleBoundedLift', 'Poincare4D']
if mode == 'peer': modules.remove('Poincare4D')
prefix = 'Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.'
records, runs = {}, []
for short in modules:
    module = short if mode == 'peer' else ('Poincare4D' if short == 'Poincare4D' else prefix + short)
    query = out / (short + '.lean')
    query.write_text('import ' + module + '''
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for (n, ci) in env.constants.toList do
    if n.toString.startsWith "EdwardsKirbyRelativeHandle.inst" &&
        (n.toString.startsWith "EdwardsKirbyRelativeHandle.instFactLtRealOfNat" ||
         n.toString.startsWith "EdwardsKirbyRelativeHandle.instCompactSpaceElemSpatialClosedBallOfNatReal" ||
         n.toString.startsWith "EdwardsKirbyRelativeHandle.instConnectedSpaceElemRealSide") then
      let owner := match env.getModuleIdxFor? n with
        | some i => env.header.moduleNames[i.toNat]!.toString
        | none => "<none>"
      let ax ← collectAxioms n
      let j := Json.mkObj [("name", toJson n.toString), ("owner", toJson owner),
        ("type_expr", toJson (reprStr ci.type)),
        ("value_expr", toJson (reprStr (ci.value? true))),
        ("level_params", toJson (ci.levelParams.map Name.toString)),
        ("axioms", toJson (ax.toList.map Name.toString))]
      liftIO <| IO.println ("INSTANCE\\t" ++ j.compress)
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
''')
    env = os.environ.copy()
    if mode in ['fresh', 'peer']:
        config = EV/'fresh-environment.json' if mode == 'fresh' else GATES[short].parent/'environment.json'
        env['LEAN_PATH'] = load(config)['LEAN_PATH']
        command = [str(TOOL), str(query)]
    else:
        for k in ['LEAN_PATH', 'LEAN_SYSROOT', 'LEAN_SRC_PATH']: env.pop(k, None)
        command = [str(TOOL.with_name('lake')), 'env', 'lean', str(query)]
    p = subprocess.run(command, cwd=FORMAL, env=env, capture_output=True, text=True)
    text = p.stdout + p.stderr
    log = out / (short + '.log'); log.write_text(text)
    assert p.returncode == 0, (short, text)
    assert all(line.startswith(('INSTANCE\t', 'LOAD\t')) for line in text.splitlines()), text
    rows = [json.loads(line.split('\t',1)[1]) for line in text.splitlines() if line.startswith('INSTANCE\t')]
    assert rows
    records[short] = rows
    loaders = [line.split('\t')[1:] for line in text.splitlines() if line.startswith('LOAD\t')]
    for m, obj in loaders:
        if mode == 'peer' and m == short:
            assert Path(obj).resolve() == (GATES[short].parent/'objects'/f'{short}.olean').resolve(), (m,obj)
        elif m in [prefix+n for n in NAMES]:
            expected_base = EV/'fresh-objects' if mode == 'fresh' else NATIVE
            assert Path(obj).resolve() == (expected_base/Path(*m.split('.')).with_suffix('.olean')).resolve(), (m,obj)
    runs.append(dict(module=module,command=command,exit_code=p.returncode,log_sha256=sha(log),query_sha256=sha(query),actual_loader=loaders))

if mode == 'peer':
    fresh = load(EV/'generated-instance-fresh/verification.json')
    comparisons=[]
    for short in modules:
        for old in records[short]:
            if old['owner'] != short: continue
            matches=[r for r in fresh['records'][short] if r['owner']==prefix+short and
                     all(r[k]==old[k] for k in ['type_expr','value_expr','level_params','axioms'])]
            assert len(matches)==1, (short,old['name'],len(matches))
            comparisons.append(dict(standalone_name=old['name'],canonical_name=matches[0]['name'],
                                    standalone_owner=short,isolated_canonical_owner=prefix+short,
                                    exact_type_value_levels_axioms_equal=True))
    assert len(comparisons)==8, comparisons
    receipt=dict(pass_=True,mode=mode,recorded_utc=utc(),runs=runs,records=records,comparisons=comparisons,
                 all_eight_anonymous_instances_exact_expression_match=True,proof_bodies_edited=False)
    receipt['pass']=receipt.pop('pass_')
    (out/'verification.json').write_text(json.dumps(receipt,indent=2,ensure_ascii=False)+'\n')
    print('ALL EIGHT STANDALONE/CANONICAL INSTANCES EXACT COMPARISON PASS',flush=True)
    raise SystemExit(0)

factname = 'EdwardsKirbyRelativeHandle.instFactLtRealOfNat_poincare4D'
one = lambda short: next(r for r in records[short] if r['name'] == factname)
side, alpha, umbrella = one('SideDoubling'), one('HandleAlphaThree'), one('Poincare4D')
for key in ['type_expr','value_expr','level_params','axioms']:
    assert side[key] == alpha[key] == umbrella[key], (key, side[key], alpha[key], umbrella[key])
assert side['owner'] == prefix+'SideDoubling'
assert alpha['owner'] == umbrella['owner'] == prefix+'HandleAlphaThree'
assert set(side['axioms']) <= {'propext','Classical.choice','Quot.sound'}
sources = {}
for short in ['SideDoubling','HandleAlphaThree']:
    dest = FORMAL/Path(*((prefix+short).split('.'))).with_suffix('.lean')
    matches = [(i,line) for i,line in enumerate(dest.read_text().splitlines(),1)
               if 'local instance : Fact (0 < (8 : ℝ))' in line]
    assert len(matches) == 1 and matches[0][1].strip() == 'local instance : Fact (0 < (8 : ℝ)) := ⟨by norm_num⟩'
    sources[short] = dict(path=str(dest.relative_to(ROOT)),sha256=sha(dest),line=matches[0][0],declaration=matches[0][1])
receipt = dict(pass_=True,mode=mode,recorded_utc=utc(),runs=runs,records=records,
               shared_fact_name=factname,isolated_side_owner=side['owner'],isolated_alpha_owner=alpha['owner'],
               umbrella_owner=umbrella['owner'],exact_type_expr_equal=True,exact_value_expr_equal=True,
               level_params_equal=True,axiom_dependencies_equal=True,
               type_expr_sha256=hashlib.sha256(side['type_expr'].encode()).hexdigest(),
               value_expr_sha256=hashlib.sha256(side['value_expr'].encode()).hexdigest(),
               sources=sources,proof_bodies_edited=False)
receipt['pass']=receipt.pop('pass_')
(out/'verification.json').write_text(json.dumps(receipt,indent=2,ensure_ascii=False)+'\n')
print('EXACT SHARED INSTANCE COMPARISON PASS', mode, flush=True)
