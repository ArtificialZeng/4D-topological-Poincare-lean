import H3OriginalCornerJets
import Lean

open Lean Elab Command

private def provider (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => Name.anonymous

private def modules : Array Name :=
  #[`H3CornerSourceRaw, `H3CornerLocalInverse, `H3CornerSource, `H3CornerChartRaw,
    `H3CornerChart, `H3OriginalCornersRaw, `H3OriginalCorners, `H3CornerNeighborhood,
    `H3OriginalCornersLiteral, `H3CornerOrientedReads, `H3OriginalCornerJets]

private def ax : Array Name := #[`propext, `Classical.choice, `Quot.sound]

private def sourceRaw : Name := `Poincare4D.H3.OriginalCorner.sourceTarget
private def cornerRaw : Name := `Poincare4D.H3.OriginalCorner.actualCornerTarget
private def sourceProof : Name := `Poincare4D.H3.OriginalCorner.sourceTarget_holds
private def cornerProof : Name := `Poincare4D.H3.OriginalCorner.actualCornerTarget_holds
private def literal : Name := `Poincare4D.H3.OriginalCorner.original_corners_literal
private def r2Proof : Name := `Poincare4D.H3.OriginalCorner.nativeGerms_of_orientedSheets
private def jets : Name := `Poincare4D.H3.OriginalCorner.ActualCorner.original_normal_jets

private def conclusion : Expr → Expr
  | .forallE _ _ b _ => conclusion b
  | e => e

private def dependencies (ci : ConstantInfo) : Array Name := Id.run do
  let es : Array Expr := match ci with
    | .thmInfo v => #[v.type, v.value]
    | .defnInfo v => #[v.type, v.value]
    | .opaqueInfo v => #[v.type, v.value]
    | _ => #[ci.type]
  let mut ns := #[]
  for e in es do
    ns := ns ++ e.getUsedConstants
  if let .inductInfo v := ci then
    ns := ns ++ v.ctors.toArray
  return ns

private def checkClosure (env : Environment) (roots : Array Name)
    (prior : Std.HashSet Name := {}) : CommandElabM (Std.HashSet Name) := do
  let runtime : Array (Name × String) := #[
    (`Lean.Name.num, "Lean.Name.num._override"),
    (`Lean.Name.str, "Lean.Name.str._override"),
    (`Lean.Name.anonymous, "Lean.Name.anonymous._override"),
    (`Nat.repr, "Nat.reprFast"),
    (`List.attachWith, "_private.Init.Data.List.Attach.0.List.attachWithImpl"),
    (`Array.foldlM, "Array.foldlMUnsafe")]
  let mut seen := prior
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unresolved {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial dependency {n}"
      if ci.isAxiom && !ax.contains n then throwError "Nonstandard axiom {n}"
      if let some p := Lean.Compiler.getImplementedBy? env n then
        unless runtime.contains (n,p.toString) do throwError "Replaced implementation {n} → {p}"
        liftIO <| IO.println s!"INHERITED_CORE_IMPLEMENTATION {n} {p}"
      for k in dependencies ci do
        unless seen.contains k do todo := todo.push k
  return seen

run_cmd do
  let env := (← getEnv).setExporting false
  for (n,r) in #[(sourceProof,sourceRaw), (cornerProof,cornerRaw)] do
    let some (.thmInfo v) := env.find? n | throwError "Missing theorem {n}"
    unless (conclusion v.type).getAppFn.isConstOf r do
      throwError "Wrong raw conclusion for {n}"
  for n in #[sourceProof, cornerProof, literal, r2Proof, jets,
      `Poincare4D.H3.OriginalCorner.ActualCorner.selected_sheets,
      `Poincare4D.H3.OriginalCorner.ActualCorner.third_sheet_room] do
    let a ← collectAxioms n
    unless a.all ax.contains do throwError "Nonstandard axioms {n}: {a}"
    liftIO <| IO.println s!"AXIOMS {n} {a}"

run_cmd do
  let env := (← getEnv).setExporting false
  let seen ← checkClosure env #[literal, r2Proof, jets,
    `Poincare4D.H3.OriginalCorner.ActualCorner.selected_sheets]
  let required : Array (Name × Name) := #[
    (`Poincare4D.H3.BSystem, `H3Target),
    (`Poincare4D.H3.SheetPair.event, `H3Target),
    (`Poincare4D.H3.OriginalSheetPair.BPairCertificate, `H3OriginalSheetPairRaw),
    (`Poincare4D.H3.OriginalSheetPair.ChartArc.coordinates, `H3OriginalSheetPairRaw),
    (`Poincare4D.H3.OriginalSheetPair.ChartArc.native_smooth, `H3OriginalSheetPairRaw),
    (`Poincare4D.H3.OriginalSheetPair.CircleCertificate.embedded, `H3OriginalSheetPairRaw),
    (`Poincare4D.H3.OriginalSheetPair.original_descending_embedding, `H3OriginalSheetPair),
    (`Poincare4D.H3.OriginalSheetPair.original_ascending_embedding, `H3OriginalSheetPair),
    (`Poincare4D.H3.OrientedSheets.transverse, `H3TargetR2),
    (`Poincare4D.H3.OriginalCorner.smoothLocalInverse, `H3CornerLocalInverse),
    (`Poincare4D.H3.OriginalCorner.normalCoordinates, `H3CornerChartRaw)]
  for (n,m) in required do
    unless seen.contains n && provider env n == m do
      throwError "Wrong or missing {n}, expected {m}, found {provider env n}"
    liftIO <| IO.println s!"USES {n} FROM {m}"
  let mut owned : Array Name := #[]
  let mut counts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := provider env n
    if modules.contains m then
      if ci.isUnsafe || ci.isPartial || ci.isAxiom ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      owned := owned.push n
      counts := counts.insert m (counts.getD m 0 + 1)
  for m in modules do
    if counts.getD m 0 == 0 then throwError "Empty owned module {m}"
    liftIO <| IO.println s!"MODULE {m} {counts.getD m 0}"
  let all ← checkClosure env owned seen
  liftIO <| IO.println s!"AUDIT PASS — {owned.size} owned declarations, {all.size} closure constants"

run_cmd do
  let env ← getEnv
  for m in #[`H3Target, `H3TargetR2, `H3OriginalSheetPairRaw, `H3OriginalSheetPairLiteral,
      `H3OriginalSheetPair] do
    let p ← Lean.findOLean m
    liftIO <| IO.println s!"PROVIDER {m} {p}"
  let names := env.header.moduleNames.map (fun m => s!"IMPORT_MODULE {m}")
  liftIO <| IO.println (String.intercalate "\n" names.toList)
