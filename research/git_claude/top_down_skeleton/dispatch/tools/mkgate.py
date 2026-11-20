#!/usr/bin/env python3
"""Lead tool: the lead's own acceptance gate for a worker scope.

usage: mkgate.py <worker scope> <GateName> <base environment.json> proof:target:targetModule ... [--consume proof:const] [--frozen-commit <rev> --worktree <path>]

Creates (or reuses) the lead scope research/git_claude/lead_accept/<GateName>/ in the claude worktree with the base
environment plus the worker's objects appended LAST, writes a gate module that THROWS unless every listed proof has
exactly the frozen type (a constant from the named module), every constant of the worker's modules is safe and on
the three standard axioms, and the optional consumptions hold; then runs the official build of the gate.
"""
import json, pathlib, subprocess, sys, re
args = sys.argv[1:]
worker = pathlib.Path(args[0]); gate = args[1]; base = pathlib.Path(args[2]); rest = args[3:]
ARITY = {'--expect': 2, '--open': 1, '--root': 1, '--consume': 1, '--frozen-commit': 1, '--worktree': 1, '--exclude': 1}
triples = []
_i = 0
while _i < len(rest):  # option arguments (e.g. an --expect type with colons) are never triples
    if rest[_i] in ARITY: _i += 1 + ARITY[rest[_i]]; continue
    if rest[_i].count(':') == 2: triples.append(rest[_i])
    _i += 1
consume = []
i = 0
while i < len(rest):
    if rest[i] == '--consume': consume.append(rest[i + 1]); i += 2
    else: i += 1
here = pathlib.Path(__file__).resolve().parent
scope = pathlib.Path('/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept') / gate
subprocess.run(['python3', str(here / 'mkscope.py'), str(scope), 'Lead acceptance gate for ' + str(worker)], check=True, capture_output=True)
b = json.loads(base.read_text()); e = json.loads((scope / 'environment/environment.json').read_text())
e['lean'] = b['lean']
e['LEAN_PATH'] = ':'.join([str(scope / 'objects'), str(worker / 'objects')] + [p for p in b['LEAN_PATH'].split(':') if p != str(worker / 'objects')])  # worker objects FIRST: a same-named module elsewhere must not shadow the worker's
e['worker_scope'] = str(worker)
e['max_seconds'] = 900  # lead gates only: the machine runs a dozen workers; worker builds keep their 240 s cap
(scope / 'environment/environment.json').write_text(json.dumps(e, indent=1) + '\n')
excl = {rest[i + 1] for i in range(len(rest) - 1) if rest[i] == '--exclude'}
mods = sorted(p.stem for p in (worker / 'source').glob('*.lean') if p.stem not in excl)
tmods = sorted({t.split(':')[2] for t in triples})
proof_mods = [m for m in mods if not m.lower().startswith(('audit', 'gate'))]
imports = '\n'.join('import ' + m for m in proof_mods)
def nm(s): return '`' + s
checks = '\n'.join(
    f"  check {nm(p)} {nm(t)} {nm(m)}" for p, t, m in (x.split(':') for x in triples))
cons = '\n'.join(f"  consumes {nm(c.split(':')[0])} {nm(c.split(':')[1])}" for c in consume)
src = f'''{imports}
import Lean

/-! The lead's acceptance gate `{gate}` for the worker scope `{worker}`. Compiled in the lead's environment (the
worker's objects last). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[{', '.join(nm(m) for m in mods)}]
  let mut names : Array Name := #[]
  let mut found := 0
  for i in [0:env.header.moduleNames.size] do
    if workerMods.contains env.header.moduleNames[i]! then
      found := found + 1
      names := names ++ env.header.moduleData[i]!.constNames
  let mut count := 0
  for n in names do
    let some ci := env.find? n | throwError "Missing worker constant {{n}}"
    if ci.isAxiom then throwError "Worker axiom: {{n}}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy: {{n}}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms for {{n}}: {{axs}}"
    count := count + 1
  let names' := names
  let check (p t m : Name) : CommandElabM Unit := do
    let some ci := env.find? p | throwError "Missing proof {{p}}"
    unless ci.type == mkConst t (ci.levelParams.map Level.param) do throwError "{{p}} does not have the frozen type {{t}}"
    unless names'.contains p do throwError "{{p}} is not in the worker modules"
    let some idx := env.getModuleIdxFor? t | throwError "Missing target {{t}}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Target {{t}} is not from module {{m}} (found {{env.header.moduleNames[idx.toNat]!}})"
    let axs ← collectAxioms p
    -- explicit constant-closure walk: collectAxioms skips unknown constants (Lean 4.35)
    let mut seen : Std.HashSet Name := {{}}
    let mut todo : Array Name := #[p]
    let mut visited := 0
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      if seen.contains c then continue
      seen := seen.insert c
      visited := visited + 1
      let some info := env.find? c | throwError "UNKNOWN CONSTANT {{c}} in the closure of {{p}}"
      let mut next := info.type.getUsedConstants
      match info with
      | .thmInfo v => next := next ++ v.value.getUsedConstants
      | .defnInfo v => next := next ++ v.value.getUsedConstants
      | .opaqueInfo v => next := next ++ v.value.getUsedConstants
      | _ => pure ()
      for d in next do
        unless seen.contains d do todo := todo.push d
    liftIO <| IO.println s!"ACCEPT\\t{{p}} : {{t}}\\t{{axs}}\\tCLOSURE_OK {{visited}}"
  let body (n : Name) : Option (Array Name) :=
    match env.find? n with
    | some (.thmInfo v) => some v.value.getUsedConstants
    | some (.defnInfo v) => some v.value.getUsedConstants
    | _ => none
  let consumes (a b : Name) : CommandElabM Unit := do
    let some b0 := body a | throwError "Missing body {{a}}"
    let mut acc := b0
    let mut todo := b0.filter (fun c => names'.contains c && c != a)
    let mut done : Array Name := #[a]
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      if done.contains c then continue
      done := done.push c
      if let some bc := body c then
        acc := acc ++ bc
        todo := todo ++ bc.filter (fun d => names'.contains d && !done.contains d)
    unless acc.contains b do throwError "{{a}} does not consume {{b}}"
{checks}
{cons}
  liftIO <| IO.println s!"WORKER_MODULES\\t{{found}}\\tCONSTANTS\\t{{count}}"
  liftIO <| IO.println "LEAD_ACCEPT_{gate.upper()}_PASS"
'''
expects = []; opens = []; roots = []
i = 0
while i < len(rest):
    if rest[i] == '--expect': expects.append((rest[i + 1], rest[i + 2])); i += 3
    elif rest[i] == '--open': opens.append(rest[i + 1]); i += 2
    elif rest[i] == '--root': roots.append(rest[i + 1]); i += 2
    else: i += 1
# explicit constant-closure walk (collectAxioms skips unknown constants in Lean 4.35), shared by --expect and --root
WALK = '''
  let mut seen : Std.HashSet Name := {{}}
  let mut todo : Array Name := #[p]
  let mut visited := 0
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    visited := visited + 1
    let some info := env.find? c | throwError "UNKNOWN CONSTANT {{c}} in the closure of {{p}}"
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial {{c}} in the closure of {{p}}"
    let mut next := info.type.getUsedConstants
    match info with
    | .thmInfo v => next := next ++ v.value.getUsedConstants
    | .defnInfo v => next := next ++ v.value.getUsedConstants
    | .opaqueInfo v => next := next ++ v.value.getUsedConstants
    | _ => pure ()
    for d in next do
      unless seen.contains d do todo := todo.push d
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {{p}}: {{axs}}"
'''
for n in roots:
    src += f'''
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := {nm(n)}{WALK.format()}
  liftIO <| IO.println s!"ROOT_OK\\t{n}\\t{{axs}}\\tCLOSURE_OK {{visited}}"
'''
for k, (n, ty) in enumerate(expects):
    # exact-type check of a proof/term against a type the LEAD wrote (syntactic equality after elaboration, not defeq)
    tyq = ty.replace('\\', '\\\\').replace('"', '\\"')
    src += f'''
{('open ' + ' '.join(opens) + ' in') if opens else ''}
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let stx ← match Parser.runParserCategory env `term "{tyq}" with
    | .ok s => pure s
    | .error e => throwError "EXPECT PARSE {n}: {{e}}"
  let some ci := env.find? {nm(n)} | throwError "missing {n}"
  liftTermElabM do
    let expected ← instantiateMVars (← Term.elabType stx)
    unless ci.type == expected do throwError "EXPECT FAILED {n}: {{ci.type}} vs {{expected}}"
  let env := env.setExporting false
  let p : Name := {nm(n)}{WALK.format()}
  liftIO <| IO.println s!"EXPECT_OK\\t{n}\\t{{axs}}\\tCLOSURE_OK {{visited}}"
'''
(scope / 'source' / (gate + '.lean')).write_text(src)
r = subprocess.run(['python3', str(scope / 'environment/build.py'), gate], capture_output=True, text=True)
print((r.stdout + r.stderr)[-2500:])
sys.exit(r.returncode)
