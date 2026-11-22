import H3MiddleTubeReadouts
import Lean

open Lean Elab Command

private def provider (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => Name.anonymous

private def modules : Array Name :=
  #[`H3MiddleRoomsRaw, `H3MiddleRooms, `H3OriginalMiddleEdges, `H3MiddleIntervals,
    `H3MiddleDiskAdmission, `H3MiddleSheetTubes, `H3MiddleCornerAlignment,
    `H3OriginalMiddleTubes, `H3MiddleTubeReadouts]

private def ax : Array Name := #[`propext, `Classical.choice, `Quot.sound]

private def rooms : Name := `Poincare4D.H3.OriginalMiddleEdge.rooms_from_admitted_corners
private def native : Name := `Poincare4D.H3.OriginalMiddleEdge.original_middle_tubes_literal
private def boundary : Name := `Poincare4D.H3.OriginalMiddleEdge.middle_tubes_circle_reads
private def overlap : Name := `Poincare4D.H3.OriginalMiddleEdge.middle_tubes_corner_reads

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
  for n in #[rooms, native, boundary, overlap,
      `Poincare4D.H3.OriginalMiddleEdge.extend_disk,
      `Poincare4D.H3.OriginalMiddleEdge.maximal_trim_interval,
      `Poincare4D.H3.OriginalMiddleEdge.SheetTube.arcChartProperty] do
    let some (.thmInfo _) := env.find? n | throwError "Missing theorem {n}"
    let a ← collectAxioms n
    unless a.all ax.contains do throwError "Nonstandard axioms {n}: {a}"
    liftIO <| IO.println s!"AXIOMS {n} {a}"

run_cmd do
  let env := (← getEnv).setExporting false
  let seen ← checkClosure env #[rooms, native, boundary, overlap]
  let required : Array (Name × Name) := #[
    (`Poincare4D.H3.BSystem, `H3Target),
    (`Poincare4D.H3.OriginalSheetPair.BPairCertificate, `H3OriginalSheetPairRaw),
    (`Poincare4D.H3.OriginalSheetPair.original_descending_embedding, `H3OriginalSheetPair),
    (`Poincare4D.H3.OriginalSheetPair.original_ascending_embedding, `H3OriginalSheetPair),
    (`Poincare4D.H3.OriginalCorner.ActualCorner, `H3OriginalCornersRaw),
    (`Poincare4D.H3.OriginalCorner.originalCorner_of_admission, `H3ActualCornerOrientation),
    (`Poincare4D.ActualNativeWhitneyDiskMiddleTube.nativeWhitneyDiskMiddleTubeTarget_holds,
      `NativeWhitneyDiskMiddleTubeCore),
    (`Poincare4D.ActualNativeWhitneyMiddleTubeChart.nativeWhitneyMiddleTubeChartTarget_holds,
      `NativeWhitneyMiddleTubeChartCore),
    (`Poincare4D.ActualNativeWhitneyMiddleArcData.nativeMiddleArcChartProperty,
      `NativeWhitneyMiddleArcDataTarget),
    (`Poincare4D.H3.OriginalMiddleEdge.extend_disk, `H3MiddleDiskAdmission),
    (`Poincare4D.H3.OriginalMiddleEdge.maximal_trim_interval, `H3MiddleIntervals)]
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
  for m in #[`H3Target, `H3OriginalSheetPairRaw, `H3OriginalSheetPair, `H3OriginalCornersRaw,
      `H3ActualCornerOrientation, `NativeWhitneyDiskMiddleTubeCore, `NativeWhitneyMiddleTubeChartCore,
      `NativeWhitneyMiddleArcDataTarget] do
    let p ← Lean.findOLean m
    liftIO <| IO.println s!"PROVIDER {m} {p}"
  let names := env.header.moduleNames.map (fun m => s!"IMPORT_MODULE {m}")
  liftIO <| IO.println (String.intercalate "\n" names.toList)
