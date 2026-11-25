#!/usr/bin/env python3
"""Lead tool: the lead's own acceptance gate for a worker scope.

usage: mkgate.py <worker scope> <GateName> <base environment.json> proof:target:targetModule ... [--consume proof:const]
                 [--expect <name> "<type>"] [--open <ns>] [--root <name>] [--append <lean file>]
                 [--not-imported-by <Module>:<RootModule>] [--exclude <Module>]
                 [--drop-hyp <proof>:<accepted theorem>:<hypothesis constant>]
                 [--replace-tail <proof>:<accepted theorem>:<head constant of the new last conjunct>]
                 [--drop-binders <proof>:<accepted constant>:<name1,name2,...>] [--prelude-file <lean file>]
                 [--recheck-importers <Module>] [--import <accepted Module>]

Creates (or reuses) the lead scope research/git_claude/lead_accept/<GateName>/ in the claude worktree with the base
environment plus the worker's objects appended LAST, writes a gate module that THROWS unless every listed proof has
exactly the frozen type (a constant from the named module), every constant of the worker's modules is safe and on
the three standard axioms, and the optional consumptions hold; then runs the official build of the gate.

Since round 18 (2026-11-25): ONE shared constant-closure walk at the end of the gate, rooted at every constant of the
worker's modules and every listed proof (triples, --expect, --root), replaces the walk per root. It reads the LOADED
environment: every reachable constant must exist and be neither unsafe nor partial, and every axiom met on the way
(through types, values, and constructors of inductive types) must be one of the three standard ones. This is stricter
than `collectAxioms`, which in Lean 4.35 trusts the axiom lists stored in the imported objects and so can be stale in an
environment assembled from several accepted ones. --append adds lead-written checks verbatim (for example a type DERIVED
from an accepted theorem); --not-imported-by proves that a module is outside the import closure of a root module.
--drop-hyp: the proof (a worker constant) must have exactly the type of the accepted theorem with its one hypothesis
of the given constant type removed. --replace-tail: the proof must have exactly the type of the accepted theorem with
its last two conjuncts `C ∧ (X → Y → Z)` replaced by `Z`, where `Z` is an application of a constant whose name ends
with the given one (the full name is printed). --drop-binders: the proof must have exactly the type of the accepted
constant with the binders of the given NAMES removed (each must occur exactly once; no kept binder and not the result
may depend on a removed one). --prelude-file: commands (open, open scoped, attribute [local instance] ...) placed in a
section before the --expect checks, so that an expected type is elaborated in the context its statement was written in.
The PASS line is printed by this script, and only on exit code 0.
--recheck-importers M: KERNEL RE-CHECK, in the loaded environment, of every constant of the shared closure that lives in
a loaded module importing M transitively (M included): its type is re-added as a fresh axiom and its value as a fresh
theorem / definition / opaque with `Kernel.Environment.addDecl`. Use it when two builds of M exist and importers
compiled against the other build are loaded: names and axioms can all be in order while a proof term no longer
type-checks (unified environment R3, 2026-11: "R2 was ill-typed, not just incomplete"). Limit: for an inductive type,
its constructors and recursors only the TYPES are re-checked, the inductive declaration itself is not replayed.
--import M: also import the accepted module M (needed when a reference constant of --drop-binders, --drop-hyp or
--replace-tail lives in a module that the worker's modules do not import). M is not a worker module.
The time cap of the gate build is LEAD_GATE_MAX_SECONDS (default 900).
"""
import json, os, pathlib, subprocess, sys, re
args = sys.argv[1:]
worker = pathlib.Path(args[0]); gate = args[1]; base = pathlib.Path(args[2]); rest = args[3:]
ARITY = {'--expect': 2, '--open': 1, '--root': 1, '--consume': 1, '--frozen-commit': 1, '--worktree': 1, '--exclude': 1,
         '--append': 1, '--not-imported-by': 1, '--drop-hyp': 1, '--replace-tail': 1, '--drop-binders': 1, '--prelude-file': 1, '--recheck-importers': 1, '--import': 1}
triples = []
_i = 0
while _i < len(rest):  # option arguments (e.g. an --expect type with colons) are never triples
    if rest[_i] in ARITY: _i += 1 + ARITY[rest[_i]]; continue
    if rest[_i].count(':') == 2: triples.append(rest[_i])
    _i += 1
consume = []; expects = []; opens = []; roots = []; appends = []; notimp = []; drops = []; tails = []; dropb = []; preludes = []; rechecks = []; extra_imports = []
i = 0
while i < len(rest):
    if rest[i] == '--consume': consume.append(rest[i + 1]); i += 2
    elif rest[i] == '--expect': expects.append((rest[i + 1], rest[i + 2])); i += 3
    elif rest[i] == '--open': opens.append(rest[i + 1]); i += 2
    elif rest[i] == '--root': roots.append(rest[i + 1]); i += 2
    elif rest[i] == '--append': appends.append(rest[i + 1]); i += 2
    elif rest[i] == '--not-imported-by': notimp.append(tuple(rest[i + 1].split(':'))); i += 2
    elif rest[i] == '--drop-hyp': drops.append(tuple(rest[i + 1].split(':'))); i += 2
    elif rest[i] == '--replace-tail': tails.append(tuple(rest[i + 1].split(':'))); i += 2
    elif rest[i] == '--drop-binders': dropb.append(tuple(rest[i + 1].split(':'))); i += 2
    elif rest[i] == '--prelude-file': preludes.append(pathlib.Path(rest[i + 1]).read_text()); i += 2
    elif rest[i] == '--recheck-importers': rechecks.append(rest[i + 1]); i += 2
    elif rest[i] == '--import': extra_imports.append(rest[i + 1]); i += 2
    elif rest[i] in ARITY: i += 1 + ARITY[rest[i]]
    else: i += 1
here = pathlib.Path(__file__).resolve().parent
scope = pathlib.Path('/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept') / gate
subprocess.run(['python3', str(here / 'mkscope.py'), str(scope), 'Lead acceptance gate for ' + str(worker)], check=True, capture_output=True)
b = json.loads(base.read_text()); e = json.loads((scope / 'environment/environment.json').read_text())
e['lean'] = b['lean']
e['LEAN_PATH'] = ':'.join([str(scope / 'objects'), str(worker / 'objects')] + [p for p in b['LEAN_PATH'].split(':') if p != str(worker / 'objects')])  # worker objects FIRST: a same-named module elsewhere must not shadow the worker's
e['worker_scope'] = str(worker)
e['max_seconds'] = int(os.environ.get('LEAD_GATE_MAX_SECONDS', '900'))  # lead gates only; raise it when the machine is loaded
(scope / 'environment/environment.json').write_text(json.dumps(e, indent=1) + '\n')
excl = {rest[i + 1] for i in range(len(rest) - 1) if rest[i] == '--exclude'}
mods = sorted(p.stem for p in (worker / 'source').glob('*.lean') if p.stem not in excl)
proof_mods = [m for m in mods if not m.lower().startswith(('audit', 'gate'))]
imports = '\n'.join('import ' + m for m in proof_mods + [m for m in extra_imports if m not in proof_mods])
def nm(s): return '`' + s
checks = '\n'.join(
    f"  check {nm(p)} {nm(t)} {nm(m)}" for p, t, m in (x.split(':') for x in triples))
cons = '\n'.join(f"  consumes {nm(c.split(':')[0])} {nm(c.split(':')[1])}" for c in consume)
owned = '\n'.join(f'  unless names\'.contains {nm(x[0])} do throwError "{x[0]} is not in the worker modules"' for x in drops + tails + dropb)
workerMods = ', '.join(nm(m) for m in mods)
src = f'''{imports}
import Lean

/-! The lead's acceptance gate `{gate}` for the worker scope `{worker}`. Compiled in the lead's environment (the
worker's objects first). It THROWS unless the listed proofs have exactly their frozen types, the targets come from
the named modules, and every constant of the worker's modules is safe and on the three standard axioms. The last
command walks the constant closure of the loaded environment once (see `mkgate.py`). -/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[{workerMods}]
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
    liftIO <| IO.println s!"ACCEPT\\t{{p}} : {{t}}\\t{{axs}}"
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
    liftIO <| IO.println s!"CONSUMES_OK\\t{{a}} uses {{b}}"
{checks}
{cons}
{owned}
  liftIO <| IO.println s!"WORKER_MODULES\\t{{found}}\\tCONSTANTS\\t{{count}}"
'''
AXS = '''
  let axs ← collectAxioms p
  unless axs.all (#[`propext, `Classical.choice, `Quot.sound].contains) do throwError "Nonstandard axioms for {p}: {axs}"
'''
for n in roots:
    src += f'''
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let p : Name := {nm(n)}
  let some _ := env.find? p | throwError "missing root {n}"{AXS}
  liftIO <| IO.println s!"ROOT_OK\\t{n}\\t{{axs}}"
'''
if expects and preludes: src += '\nsection\n' + '\n'.join(preludes) + '\n'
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
  let p : Name := {nm(n)}{AXS}
  liftIO <| IO.println s!"EXPECT_OK\\t{n}\\t{{axs}}"
'''
if expects and preludes:  # close the namespaces the prelude opened, innermost first, then the section
    opened = [l.split()[1] for pre in preludes for l in pre.splitlines() if l.startswith('namespace ')]
    src += '\n' + ''.join(f'end {n}\n' for n in reversed(opened)) + 'end\n'
for pr, st, names in dropb:
    arr = ', '.join(nm(x) for x in names.split(','))
    src += f'''
open Lean Elab Command Meta in
run_cmd do
  -- `{pr}` must have exactly the type of the accepted `{st}` with the binders named {names} removed
  let env := (← getEnv).setExporting false
  let some cp := env.find? {nm(pr)} | throwError "missing {pr}"
  let some cs := env.find? {nm(st)} | throwError "missing {st}"
  unless cp.levelParams.length == cs.levelParams.length do throwError "DROP-BINDERS {pr}: universe parameter count differs from {st}"
  let sty := cs.type.instantiateLevelParams cs.levelParams (cp.levelParams.map Level.param)
  let drop : Array Name := #[{arr}]
  let derived ← liftTermElabM do
    forallTelescope sty fun xs body => do
      let mut keep : Array Expr := #[]
      let mut seen : Array Name := #[]
      for x in xs do
        let n := (← x.fvarId!.getDecl).userName
        if drop.contains n then seen := seen.push n else keep := keep.push x
      unless seen.size == drop.size && drop.all seen.contains do
        throwError "DROP-BINDERS {pr}: binders found {{seen}}, expected each of {{drop}} exactly once"
      let ty ← mkForallFVars keep body
      if ty.hasFVar then throwError "DROP-BINDERS {pr}: a kept binder or the result of {st} depends on a removed binder"
      return ty
  unless cp.type == derived do throwError "DROP-BINDERS FAILED: {pr} does not have the type of {st} with the binders {names} removed"
  liftIO <| IO.println s!"DERIVED_TYPE_OK\\t{pr} : the type of {st} with its binders {names} removed"
'''
for pr, st, hy in drops:
    src += f'''
open Lean Elab Command in
run_cmd do
  -- `{pr}` must have exactly the type of the accepted `{st}` with its one hypothesis of type `{hy}` removed
  let env := (← getEnv).setExporting false
  let some cp := env.find? {nm(pr)} | throwError "missing {pr}"
  let some cs := env.find? {nm(st)} | throwError "missing {st}"
  unless cp.levelParams.length == cs.levelParams.length do throwError "DROP-HYP {pr}: universe parameter count differs from {st}"
  let sty := cs.type.instantiateLevelParams cs.levelParams (cp.levelParams.map Level.param)
  let mut binders : Array (Name × Expr × BinderInfo) := #[]
  let mut body := sty
  let mut go := true
  while go do
    match body with
    | .forallE bn d b bi => binders := binders.push (bn, d, bi); body := b
    | _ => go := false
  let n := binders.size
  let idxs := (List.range n).filter fun i => (binders[i]!).2.1.isConstOf {nm(hy)}
  unless idxs.length == 1 do throwError "DROP-HYP {pr}: {st} has {{idxs.length}} hypotheses of type {hy}, expected exactly one"
  let i := idxs[0]!
  if body.hasLooseBVar (n - i - 1) then throwError "DROP-HYP {pr}: the conclusion of {st} depends on the hypothesis"
  let mut acc := body.lowerLooseBVars (n - i) 1
  for k in [0:n] do
    let j := n - 1 - k
    if j == i then continue
    let (bn, d, bi) := binders[j]!
    if j > i then
      if d.hasLooseBVar (j - i - 1) then throwError "DROP-HYP {pr}: a later hypothesis of {st} depends on the removed one"
      acc := Expr.forallE bn (d.lowerLooseBVars (j - i) 1) acc bi
    else
      acc := Expr.forallE bn d acc bi
  unless cp.type == acc do throwError "DROP-HYP FAILED: {pr} does not have the type of {st} with the hypothesis {hy} removed"
  liftIO <| IO.println s!"DERIVED_TYPE_OK\\t{pr} : the type of {st} with its hypothesis {hy} (binder {{i + 1}} of {{n}}) removed"
'''
for pr, st, hd in tails:
    src += f'''
open Lean Elab Command in
run_cmd do
  -- `{pr}` must have exactly the type of the accepted `{st}` with its last two conjuncts `C ∧ (X → Y → Z)` replaced by `Z`
  let env := (← getEnv).setExporting false
  let some cp := env.find? {nm(pr)} | throwError "missing {pr}"
  let some cs := env.find? {nm(st)} | throwError "missing {st}"
  unless cp.levelParams.length == cs.levelParams.length do throwError "REPLACE-TAIL {pr}: universe parameter count differs from {st}"
  let sty := cs.type.instantiateLevelParams cs.levelParams (cp.levelParams.map Level.param)
  let tail? (e : Expr) : Option Expr :=
    match e with
    | .app (.app (.const ``And _) _) (.forallE _ _ (.forallE _ _ z _) _) =>
      if z.hasLooseBVar 0 || z.hasLooseBVar 1 then none else some (z.lowerLooseBVars 2 2)
    | _ => none
  let some node := sty.find? (fun e => (tail? e).isSome) | throwError "REPLACE-TAIL {pr}: {st} has no conjunct of the shape C ∧ (X → Y → Z)"
  let some z := tail? node | throwError "REPLACE-TAIL {pr}: unreachable"
  let some zn := z.getAppFn.constName? | throwError "REPLACE-TAIL {pr}: the last conjunct of {st} is not an application of a constant"
  unless ({nm(hd)} : Name).isSuffixOf zn do throwError "REPLACE-TAIL {pr}: the last conjunct of {st} concludes {{zn}}, expected a constant named {hd}"
  let newTy := sty.replace (fun e => if e == node then tail? e else none)
  if (newTy.find? (fun e => (tail? e).isSome)).isSome then throwError "REPLACE-TAIL {pr}: {st} has more than one conjunct of that shape"
  unless cp.type == newTy do throwError "REPLACE-TAIL FAILED: {pr} does not have the type of {st} with its last two conjuncts replaced"
  liftIO <| IO.println s!"DERIVED_TYPE_OK\\t{pr} : the type of {st} with its last two conjuncts C ∧ (X → Y → Z) replaced by Z, an application of {{zn}}"
'''
for f in appends:  # lead-written checks, verbatim
    src += '\n' + pathlib.Path(f).read_text() + '\n'
if notimp:
    pairs = ', '.join(f"({nm(m)}, {nm(r)})" for m, r in notimp)
    src += f'''
open Lean Elab Command in
run_cmd do
  -- import closures are read from the import lists stored in the LOADED objects
  let env ← getEnv
  for (m, r) in (#[{pairs}] : Array (Name × Name)) do
    let mut seen : Std.HashSet Name := {{}}
    let mut todo : Array Name := #[r]
    while !todo.isEmpty do
      let x := todo.back!
      todo := todo.pop
      if seen.contains x then continue
      seen := seen.insert x
      let some i := env.getModuleIdx? x | throwError "NOT-IMPORTED-BY: module {{x}} (reached from {{r}}) is not loaded"
      for imp in env.header.moduleData[i.toNat]!.imports do
        unless seen.contains imp.module do todo := todo.push imp.module
    if seen.contains m then throwError "NOT-IMPORTED-BY FAILED: {{m}} is in the import closure of {{r}}"
    liftIO <| IO.println s!"NOT_IMPORTED_OK\\t{{m}} is outside the import closure of {{r}} ({{seen.size}} modules)"
'''
listed = ', '.join(nm(n) for n in [x.split(':')[0] for x in triples] + [n for n, _ in expects] + roots + [x[0] for x in drops + tails + dropb])
src += f'''
open Lean Elab Command in
run_cmd do
  -- ONE shared constant-closure walk over the LOADED environment, rooted at every constant of the worker's modules
  -- and every listed proof. `collectAxioms` (Lean 4.35) reads axiom lists stored in the imported objects and skips
  -- unknown constants; this walk reads the constants themselves.
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let workerMods : Array Name := #[{workerMods}]
  let mut todo : Array Name := #[{listed}]
  let listedCount := todo.size
  for i in [0:env.header.moduleNames.size] do
    if workerMods.contains env.header.moduleNames[i]! then
      todo := todo ++ env.header.moduleData[i]!.constNames
  let rootCount := todo.size
  let mut seen : Std.HashSet Name := {{}}
  let mut visited := 0
  let mut axioms : Array Name := #[]
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    visited := visited + 1
    let some info := env.find? c | throwError "UNKNOWN CONSTANT {{c}} in the closure of the worker modules and listed proofs"
    if info.isUnsafe || info.isPartial then throwError "Unsafe/partial {{c}} in the closure of the worker modules and listed proofs"
    let mut next := info.type.getUsedConstants
    match info with
    | .axiomInfo _ => axioms := axioms.push c
    | .thmInfo v => next := next ++ v.value.getUsedConstants
    | .defnInfo v => next := next ++ v.value.getUsedConstants
    | .opaqueInfo v => next := next ++ v.value.getUsedConstants
    | .inductInfo v => next := next ++ v.ctors.toArray
    | _ => pure ()
    for d in next do
      unless seen.contains d do todo := todo.push d
  unless axioms.all allowed.contains do throwError "Nonstandard axioms in the loaded closure: {{axioms}}"
  liftIO <| IO.println s!"SHARED_CLOSURE_OK\\t{{visited}} constants reached from {{rootCount}} roots ({{listedCount}} listed); axioms met: {{axioms}}"
  -- kernel re-check of the reachable constants of every loaded module that imports one of the named modules
  for m in (#[{', '.join(nm(x) for x in rechecks)}] : Array Name) do
    if (env.getModuleIdx? m).isNone then
      liftIO <| IO.println s!"KERNEL_RECHECK_OK\\tmodule {{m}} is not loaded: nothing depends on it"
      continue
    let mut dep : Std.HashSet Name := ({{}} : Std.HashSet Name).insert m
    let mut changed := true
    while changed do
      changed := false
      for i in [0:env.header.moduleNames.size] do
        let mn := env.header.moduleNames[i]!
        if !dep.contains mn && (env.header.moduleData[i]!).imports.any (fun im => dep.contains im.module) then
          dep := dep.insert mn
          changed := true
    let kenv := env.toKernelEnv
    let opts ← getOptions
    let mut checked : Nat := 0
    let mut reachable : Nat := 0
    let mut failed : Nat := 0
    let mut mods : Std.HashSet Name := {{}}
    for c in seen do
      let some mi := env.getModuleIdxFor? c | continue
      let mn := env.header.moduleNames[mi.toNat]!
      unless dep.contains mn do continue
      let some ci := env.find? c | continue
      reachable := reachable + 1
      mods := mods.insert mn
      let mut decls : Array Declaration := #[.axiomDecl {{name := `_recheckT ++ ci.name, levelParams := ci.levelParams, type := ci.type, isUnsafe := false}}]
      match ci with
      | .thmInfo t => decls := decls.push (.thmDecl {{name := `_recheckV ++ ci.name, levelParams := t.levelParams, type := t.type, value := t.value}})
      | .defnInfo d => decls := decls.push (.defnDecl {{name := `_recheckV ++ ci.name, levelParams := d.levelParams, type := d.type, value := d.value, hints := .opaque, safety := .safe}})
      | .opaqueInfo o => decls := decls.push (.opaqueDecl {{name := `_recheckV ++ ci.name, levelParams := o.levelParams, type := o.type, value := o.value, isUnsafe := false}})
      | _ => pure ()
      for d in decls do
        checked := checked + 1
        match kenv.addDecl opts d with
        | .ok _ => pure ()
        | .error e =>
          failed := failed + 1
          let msg ← (e.toMessageData opts).toString
          if failed ≤ 20 then liftIO <| IO.println s!"KERNEL_RECHECK_FAIL\\t{{mn}}\\t{{ci.name}}\\t{{(String.ofList ((msg.toList.take 300).map fun ch => if ch == '\\n' then ' ' else ch))}}"
    if failed > 0 then throwError "KERNEL RE-CHECK FAILED: {{failed}} of {{checked}} checks on the importers of {{m}}"
    liftIO <| IO.println s!"KERNEL_RECHECK_OK\\t{{checked}} kernel checks, 0 failures: {{reachable}} reachable constants in {{mods.size}} of the {{dep.size}} loaded modules that import {{m}} (itself included)"
  liftIO <| IO.println "LEAD_GATE_LAST_COMMAND_OK"
'''
(scope / 'source' / (gate + '.lean')).write_text(src)
r = subprocess.run(['python3', str(scope / 'environment/build.py'), gate], capture_output=True, text=True)
print((r.stdout + r.stderr)[-3500:])
print(f'LEAD_ACCEPT_{gate.upper()}_PASS' if r.returncode == 0 else f'LEAD GATE {gate} FAILED (exit code {r.returncode})')
sys.exit(r.returncode)
