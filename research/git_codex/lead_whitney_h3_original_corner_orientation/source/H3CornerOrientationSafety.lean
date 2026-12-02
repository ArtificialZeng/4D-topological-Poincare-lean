import H3OriginalCornerSignsLiteral
import Lean

open Lean Elab Command

private def provider (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => Name.anonymous

private def modules : Array Name :=
  #[`H3OrientationAdmission, `H3AdmittedCharts, `H3LiteralReadChanges,
    `H3CornerDeterminants, `H3ActualCornerOrientation, `H3OriginalCornerSignsLiteral]

private def ax : Array Name := #[`propext, `Classical.choice, `Quot.sound]

private def paired : Name := `Poincare4D.H3.OriginalCorner.original_corners_signs_literal
private def det : Name := `Poincare4D.H3.OriginalCorner.ActualCorner.oriented_determinant
private def comparison : Name := `Poincare4D.H3.OriginalCorner.HitAdmission.determinant
private def inverted : Name := `Poincare4D.H3.OriginalCorner.transition_inverse_derivative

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
  for n in #[paired, det, comparison, inverted,
      `Poincare4D.H3.OriginalCorner.ActualCorner.sign_with_original_jets,
      `Poincare4D.H3.OriginalCorner.original_pair_opposite_r2_of_same] do
    let some (.thmInfo _) := env.find? n | throwError "Missing theorem {n}"
    let a ← collectAxioms n
    unless a.all ax.contains do throwError "Nonstandard axioms {n}: {a}"
    liftIO <| IO.println s!"AXIOMS {n} {a}"

run_cmd do
  let env := (← getEnv).setExporting false
  let seen ← checkClosure env #[paired, det, comparison, inverted]
  let required : Array (Name × Name) := #[
    (`Poincare4D.H3.BSystem, `H3Target),
    (`Poincare4D.H3.SheetPair.opposite, `H3Target),
    (`Poincare4D.H3.OriginalSheetPair.BPairCertificate, `H3OriginalSheetPairRaw),
    (`Poincare4D.H3.OriginalCorner.ReadChange, `H3CornerOrientedReads),
    (`Poincare4D.H3.OriginalCorner.nativeGerms_of_orientedSheets, `H3CornerOrientedReads),
    (`Poincare4D.H3.OriginalCorner.ActualCorner, `H3OriginalCornersRaw),
    (`Poincare4D.H3.OriginalCorner.CornerChart.derivative_eq, `H3CornerChartRaw),
    (`Poincare4D.H3.OriginalCorner.ActualCorner.original_normal_jets, `H3OriginalCornerJets),
    (`Poincare4D.H3.OrientedSheets.sign, `H3TargetR2),
    (`Poincare4D.Thm51Rows34.R2.intersectionSign, `R34IntersectionDefs),
    (`Poincare4D.Thm51Rows34.R2.intersectionDerivative, `R34IntersectionDefs),
    (`Poincare4D.H3.OriginalCorner.admittedRead, `H3LiteralReadChanges),
    (`Poincare4D.H3.OriginalCorner.sourceTransition, `H3AdmittedCharts),
    (`Poincare4D.H3.OriginalCorner.ambientTransition, `H3AdmittedCharts)]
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
  for m in #[`H3Target, `H3TargetR2, `H3OriginalSheetPairRaw, `H3CornerOrientedReads,
      `H3OriginalCornersRaw, `H3OriginalCornerJets] do
    let p ← Lean.findOLean m
    liftIO <| IO.println s!"PROVIDER {m} {p}"
  let names := env.header.moduleNames.map (fun m => s!"IMPORT_MODULE {m}")
  liftIO <| IO.println (String.intercalate "\n" names.toList)
