import ChunkBlockCharts
import ChunkBlockChartsExample
import Lean

/-! Throw on a type mismatch, owned axiom, nonstandard transitive axiom,
or an unsafe, partial, or implemented-by owned declaration. -/
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let proofInfo ← getConstInfo `Poincare4D.ChunkBlockCharts.chunkBlockChartsTarget_holds
    let targetInfo ← getConstInfo `Poincare4D.ChunkBlockCharts.chunkBlockChartsTarget
    unless proofInfo.levelParams.length == targetInfo.levelParams.length do
      throwError "Frozen target universe arity mismatch"
    let expected := mkConst `Poincare4D.ChunkBlockCharts.chunkBlockChartsTarget
      (proofInfo.levelParams.map Level.param)
    unless ← Meta.isDefEq proofInfo.type expected do
      throwError "Proof does not have exactly the frozen target type: {proofInfo.type}"
  liftIO <| IO.println "EXACT_FROZEN_TYPE\tPASS"
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`ChunkBlockChartsTarget, `ChunkBlockCharts,
    `ChunkBlockChartsExample]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut total := 0
  for (n, ci) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => moduleNames[idx.toNat]!
      | none => env.mainModule
    if owned.contains moduleName || moduleName == env.mainModule then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do
        throwError "Nonstandard transitive dependencies for {n}: {axs}"
      if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unsafe/partial/implementedBy: {n}"
      if ci.isAxiom then throwError "Owned axiom declaration: {n}"
      total := total + 1
      counts := counts.insert moduleName (counts.getD moduleName 0 + 1)
      liftIO <| IO.println s!"AUDIT\t{moduleName}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let count := counts.getD moduleName 0
    if count == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{count}"
  liftIO <| IO.println s!"COUNT\t{total}"
  liftIO <| IO.println s!"GATE_CURRENT\t{env.mainModule}\t{counts.getD env.mainModule 0}"
  liftIO <| IO.println s!"STD3\t{allowed}"

#print Poincare4D.ChunkBlockCharts.chunkBlockChartsTarget
#print axioms Poincare4D.ChunkBlockCharts.chunkBlockChartsTarget_holds
#print axioms Poincare4D.ChunkBlockCharts.line_two_consecutive
#print axioms Poincare4D.ChunkBlockCharts.chartsOfMarkedModel
#print axioms Poincare4D.ChunkBlockCharts.Example.data
#print axioms Poincare4D.ChunkBlockCharts.Example.middle_face
#print axioms Poincare4D.ChunkBlockCharts.Example.seam_endpoints
#print axioms Poincare4D.ChunkBlockCharts.Example.exampleCharts
