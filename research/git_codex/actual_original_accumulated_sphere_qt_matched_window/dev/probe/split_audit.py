from pathlib import Path
r=Path(__file__).resolve().parent
s=(r/'OriginalAccumulatedSphereQtMatchedWindowAudit.lean').read_text()
header=s[:s.index('open Lean Elab Command in')]
start='open Lean Elab Command in\nrun_cmd do\n  let env := (← getEnv).setExporting false\n'
main='  let main := `Poincare4D.ActualOriginalAccumulatedSphereQtMatchedWindow.originalAccumulatedSphereQtMatchedWindowTarget_holds\n'
a=s.index('  let allowed :'); b=s.index('  let main :=');c=s.index('  let ambient :=');d=s.index('  let inheritedCoreRuntime')
owned=s[a:b]+'''  let inheritedCoreRuntime : Array Name := #[
    `Lean.Name.anonymous, `Lean.Name.str, `Nat.repr, `List.attachWith, `Array.foldlM]
  let mut seen : Std.HashSet Name := {}
  let mut closureAxioms : Array Name := #[]
  let mut stack := ownedNames
  while !stack.isEmpty do
    let name := stack.back!
    stack := stack.pop
    unless seen.contains name do
      seen := seen.insert name
      let some info := env.find? name | throwError "Unknown closure declaration {name}"
      if info.isUnsafe || info.isPartial then throwError "Unsafe/partial closure {name}"
      if let some imp := Lean.Compiler.getImplementedBy? env name then
        unless inheritedCoreRuntime.contains name do throwError "Replaced closure {name} {imp}"
        liftIO <| IO.println s!"INHERITED_CORE_IMPLEMENTATION {name} {imp}"
      if info.isAxiom then
        unless allowed.contains name do throwError "Nonstandard closure axiom {name}"
        closureAxioms := closureAxioms.push name
      let values : Array Expr := match info with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for expr in values.push info.type do
        for dep in expr.getUsedConstants do
          unless seen.contains dep do stack := stack.push dep
  unless allowed.all closureAxioms.contains do throwError "Expected standard axioms {closureAxioms}"
  liftIO <| IO.println s!"ALL {ownedNames.size} private {privateCount} generated {generatedCount} CLOSURE {seen.size} SUPPLIERS 7 EXACT_TARGETS 2 LITERALS 1 STD3 {allowed}"
'''
(r/'OriginalAccumulatedSphereQtMatchedWindowAuditOwned.lean').write_text(header+start+owned)
(r/'OriginalAccumulatedSphereQtMatchedWindowAuditContract.lean').write_text(header+start+s[b:c])
cons=s[c:d];a=cons.index('        let mut exprs :=');b=cons.index('    unless calls == 1',a)
cons=cons[:a]+'''        if value.getUsedConstants.contains supplier then calls := calls + 1
'''+cons[b:]
cons=cons.replace('Count the actual\n  -- supplier constant occurrences in their values, never accepting an import as consumption.','Require a unique consuming\n  -- declaration and one source invocation, never accepting an import as consumption.')
cons+='''  for (supplier,expected) in direct do
    let some idx := env.getModuleIdxFor? supplier | throwError "Missing supplier origin {supplier}"
    let provider := env.header.modules[idx.toNat]!.module
    unless provider == expected do throwError "Changed supplier origin {supplier}: {provider}"
    liftIO <| IO.println s!"PROVIDER {provider} {supplier}"
  let source ← liftIO <| IO.FS.readFile "/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_accumulated_sphere_qt_matched_window/source/OriginalAccumulatedSphereQtMatchedWindowCore.lean"
  let parts := source.splitOn " := by\\n"
  unless parts.length == 2 do throwError "Changed Core source structure"
  for supplier in #[b1,ambient,lens,transport,matcher] do
    let token := supplier.getString!
    unless (parts[1]!.splitOn token).length == 2 do throwError "Expected one source invocation {supplier}"
    liftIO <| IO.println s!"SOURCE_SINGLE_CALL {supplier}"
'''
(r/'OriginalAccumulatedSphereQtMatchedWindowAuditConsumption.lean').write_text(header+start+main+cons)
(r/'OriginalAccumulatedSphereQtMatchedWindowAudit.lean').write_text('''import OriginalAccumulatedSphereQtMatchedWindowAuditOwned
import OriginalAccumulatedSphereQtMatchedWindowAuditContract
import OriginalAccumulatedSphereQtMatchedWindowAuditConsumption
import Lean

set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for name in #[`OriginalAccumulatedSphereQtMatchedWindowAuditOwned,
      `OriginalAccumulatedSphereQtMatchedWindowAuditContract,
      `OriginalAccumulatedSphereQtMatchedWindowAuditConsumption] do
    unless (env.getModuleIdx? name).isSome do throwError "Missing audit gate {name}"
  liftIO <| IO.println "AUDIT_AGGREGATE_PASS OWNED_CLOSURE CONTRACT SINGLE_CALLS_ORIGINS"
''')
p=r/'write_delivery.py';s=p.read_text().replace("reasons={", "reasons={\n 'OriginalAccumulatedSphereQtMatchedWindowAudit-002.json':'Probe watchdog TIME_LIMIT at 240 s (exit 124), before observable audit output. Split the audit into Owned, Contract and Consumption gates and an aggregate; did not raise caps or rerun unchanged.',");s=s.replace('one occurrence of each required supplier call through generated proof/match auxiliaries','a unique consuming declaration for each required supplier through generated proof/match auxiliaries, with one Core source invocation per required supplier');p.write_text(s)
