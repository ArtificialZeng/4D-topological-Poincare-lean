import H3NativeLensLowerEdgeJet
import Lean

open Lean Elab Command

private def provider (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => Name.anonymous

private def modules : Array Name :=
  #[`H3NativeLensCornersRaw, `H3NativeLensChartRestriction, `H3NativeLensData,
    `H3NativeLensActualCorners, `H3NativeLensCornerPair, `H3NativeLensLowerEdgeJet]

private def ax : Array Name := #[`propext, `Classical.choice, `Quot.sound]

private def roots : Array Name := #[
  `Poincare4D.H3.OriginalNativeLens.signed_corner_edges,
  `Poincare4D.H3.OriginalNativeLens.actual_native_corner,
  `Poincare4D.H3.OriginalNativeLens.original_native_corner_pair,
  `Poincare4D.H3.OriginalNativeLens.original_native_corner_pair_exists,
  `Poincare4D.H3.OriginalNativeLens.native_lens_boundary_read,
  `Poincare4D.H3.OriginalNativeLens.lower_edge_jet_from_original_tube,
  `Poincare4D.H3.OriginalNativeLens.original_native_lens_lower_edge]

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

open Poincare4D.H3.OriginalNativeLens in
section
#check signed_corner_edges
#check actual_native_corner
#check original_native_corner_pair
#check original_native_corner_pair_exists
#check native_lens_boundary_read
#check lower_edge_jet_from_original_tube
#check original_native_lens_lower_edge
#print LowerEdgeJet
#print NativeCorner
end

run_cmd do
  let env := (← getEnv).setExporting false
  for n in roots do
    let some (.thmInfo _) := env.find? n | throwError "Missing theorem {n}"
    let a ← collectAxioms n
    unless a.all ax.contains do throwError "Nonstandard axioms {n}: {a}"
    liftIO <| IO.println s!"AXIOMS {n} {a}"

run_cmd do
  let env := (← getEnv).setExporting false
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
  let seen ← checkClosure env owned
  let required : Array (Name × Name) := #[
    (`Poincare4D.H3.BSystem, `H3Target),
    (`Poincare4D.H3.OriginalSheetPair.BPairCertificate, `H3OriginalSheetPairRaw),
    (`Poincare4D.H3.OriginalCorner.ActualCorner, `H3OriginalCornersRaw),
    (`Poincare4D.H3.OriginalCorner.ActualCorner.selected_sheets, `H3OriginalCornersLiteral),
    (`Poincare4D.H3.OriginalSheetPair.original_ascending_embedding, `H3OriginalSheetPair),
    (`Poincare4D.H3.OriginalMiddleEdge.sheetRoom_exists, `H3MiddleRooms),
    (`Poincare4D.H3.OriginalMiddleEdge.original_rooms_at_radii, `H3OriginalMiddleEdges),
    (`Poincare4D.H3.OriginalMiddleEdge.original_middle_tubes_literal, `H3OriginalMiddleTubes),
    (`Poincare4D.ActualSmoothMorseNormalProducts.cellBoundary3Sphere, `CanonicalCellSphere),
    (`Poincare4D.ActualNativeWhitneyOriginalPairCollar.OriginalPairCornerData,
      `NativeWhitneyOriginalPairCollarGeometry),
    (`Poincare4D.ActualNativeWhitneyOriginalPairCollarJets.OriginalPairEdgeJetRead,
      `NativeWhitneyOriginalPairCollarJetsTarget),
    (`Poincare4D.ActualNativeWhitneyOriginalPairCollarJets.nativeWhitneyOriginalPairEdgeJetTarget_holds,
      `NativeWhitneyOriginalPairCollarJetsEdge)]
  for (n,m) in required do
    unless seen.contains n && provider env n == m do
      throwError "Wrong or missing {n}, expected {m}, found {provider env n}"
    liftIO <| IO.println s!"USES {n} FROM {m}"
  liftIO <| IO.println s!"AUDIT PASS — {owned.size} owned declarations, {seen.size} closure constants"

run_cmd do
  let env ← getEnv
  for m in #[`H3Target, `H3OriginalSheetPairRaw, `H3OriginalSheetPair,
      `H3OriginalCornersRaw, `H3OriginalCornersLiteral, `H3MiddleRooms, `H3OriginalMiddleEdges,
      `H3OriginalMiddleTubes, `H3MiddleTubeReadouts, `CanonicalCellSphere,
      `NativeWhitneyOriginalPairCollarGeometry, `NativeWhitneyOriginalPairCollarJetsTarget,
      `NativeWhitneyOriginalPairCollarJetsEdge] do
    let p ← Lean.findOLean m
    liftIO <| IO.println s!"PROVIDER {m} {p}"
  let names := env.header.moduleNames.map (fun m => s!"IMPORT_MODULE {m}")
  liftIO <| IO.println (String.intercalate "\n" names.toList)
