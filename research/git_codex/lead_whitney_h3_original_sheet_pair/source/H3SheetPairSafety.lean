import H3OriginalSheetPairLiteral
import Lean

open Lean Elab Command

private def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => Name.anonymous

private def ownedModules : Array Name :=
  #[`H3OriginalSheetPairRaw, `H3OriginalSphereArcs, `H3OriginalPhysicalCircle,
    `H3OriginalSheetPair, `H3OriginalSheetPairLiteral]

private def allowedAxioms : Array Name := #[`propext, `Classical.choice, `Quot.sound]

private def rawName : Name := `Poincare4D.H3.OriginalSheetPair.bSystemSheetPairTarget
private def producerName : Name := `Poincare4D.H3.OriginalSheetPair.bSystemSheetPair_holds
private def terminalName : Name := `Poincare4D.H3.OriginalSheetPair.originalSheetPair_literal

private def finalConclusion : Expr → Expr
  | .forallE _ _ b _ => finalConclusion b
  | e => e

private def dependencies (ci : ConstantInfo) : Array Name := Id.run do
  let exprs : Array Expr := match ci with
    | .thmInfo v => #[v.type, v.value]
    | .defnInfo v => #[v.type, v.value]
    | .opaqueInfo v => #[v.type, v.value]
    | _ => #[ci.type]
  let mut names := #[]
  for e in exprs do
    names := names ++ e.getUsedConstants
  if let .inductInfo info := ci then
    names := names ++ info.ctors.toArray
  return names

private def checkClosure (env : Environment) (roots : Array Name)
    (prior : Std.HashSet Name := {}) : CommandElabM (Std.HashSet Name) := do
  let runtime : Array Name := #[`Lean.Name.anonymous, `Lean.Name.str, `Lean.Name.num, `Nat.repr,
    `List.attachWith, `Array.foldlM]
  let mut seen := prior
  let mut stack := roots
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unresolved closure constant {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial closure constant {n}"
      if ci.isAxiom && !allowedAxioms.contains n then
        throwError "Nonstandard closure axiom {n}"
      if let some impl := Lean.Compiler.getImplementedBy? env n then
        unless runtime.contains n do
          throwError "Replaced mathematical implementation {n} → {impl}"
        liftIO <| IO.println s!"INHERITED_CORE_IMPLEMENTATION {n} {impl}"
      for k in dependencies ci do
        unless seen.contains k do stack := stack.push k
  return seen

run_cmd do
  let env := (← getEnv).setExporting false
  let some (.thmInfo pi) := env.find? producerName | throwError "Missing raw producer"
  unless (finalConclusion pi.type).getAppFn.isConstOf rawName do
    throwError "The producer does not inhabit the frozen raw target"
  for n in #[terminalName, producerName, `Poincare4D.H3.OriginalSheetPair.chartArc_holds,
      `Poincare4D.H3.OriginalSheetPair.physicalCircle_holds] do
    let axs ← collectAxioms n
    unless axs.all allowedAxioms.contains do throwError "Nonstandard axioms at {n}: {axs}"
    liftIO <| IO.println s!"AXIOMS {n} {axs}"

run_cmd do
  let env := (← getEnv).setExporting false
  let terminalClosure ← checkClosure env #[terminalName]
  let required : Array (Name × Name) := #[
    (`Poincare4D.H3.BSystem, `H3Target),
    (`Poincare4D.H3.SignedSheets, `H3Target),
    (`Poincare4D.H3.SignedSheets.finite, `H3Target),
    (`Poincare4D.H3.SheetHit, `H3Target),
    (`Poincare4D.H3.SheetPair, `H3Target),
    (`Poincare4D.H3.BSystem.d_eq, `H3Target),
    (`Poincare4D.H3.BSystem.a_eq, `H3Target),
    (`Poincare4D.Section10Skeleton.Sphere2, `Section10Geometry),
    (`Poincare4D.Section10Skeleton.Relative23.ascending_emb, `Section10Geometry),
    (`Poincare4D.Section10Skeleton.Relative23.descending_emb, `Section10Geometry),
    (`Poincare4D.Section10SkeletonR2.AmbientIsotopyR2.map, `Section10GeometryR2),
    (`Poincare4D.ActualNativeSpherePunctureChart.actual_native_sphere_puncture,
      `NativeSpherePunctureCore),
    (`ARC.Final.embeddedArcTarget_holds, `ARCFinal),
    (`DifferentialGeometry.Topology.pathToCircle_trans_injective,
      `DifferentialGeometry.Topology.LoopSpace.InjectiveLoop),
    (rawName, `H3OriginalSheetPairRaw),
    (producerName, `H3OriginalSheetPair)]
  for (n, m) in required do
    unless terminalClosure.contains n && moduleOf env n == m do
      throwError "Missing exact dependency {n} from {m}, found {moduleOf env n}"
    liftIO <| IO.println s!"USES {n} FROM {m}"
  let mut roots : Array Name := #[]
  let mut counts : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.toList do
    let m := moduleOf env n
    if ownedModules.contains m then
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {m}.{n}"
      roots := roots.push n
      counts := counts.insert m (counts.getD m 0 + 1)
      liftIO <| IO.println s!"OWNED {m} {n}"
  for m in ownedModules do
    let count := counts.getD m 0
    if count == 0 then throwError "No owned declarations in {m}"
    liftIO <| IO.println s!"MODULE {m} {count}"
  let closure ← checkClosure env roots terminalClosure
  liftIO <| IO.println s!"AUDIT PASS — {roots.size} owned declarations, {closure.size} closure constants"

run_cmd do
  let mut imports : Array String := #[]
  for m in (← getEnv).header.moduleNames do
    let path ← Lean.findOLean m
    imports := imports.push s!"IMPORT_MODULE {m} {path}"
  liftIO <| IO.println (String.intercalate "\n" imports.toList)
