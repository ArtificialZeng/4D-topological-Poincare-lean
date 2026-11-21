import R10FFrameR43
import R10FProperFromBareR43
import R10FExplicitGapEscapeR43
import R10FMeetingCoreR43
import R10FHoleFrontiersR43
import R10FPairedCellsR43
import R10FSmoothBallR43
import R10FLocalizedNullityR43
import R10FBallRimR43
import R10FNonVacuityR43
import Lean

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace Poincare4D.R10F.Audit6
open Lean Elab Command
open R43

run_cmd do
  unless Lean.versionString == "4.35.0" do throwError "Wrong Lean version {Lean.versionString}"
  let cwd ← liftIO IO.currentDir
  let scope := if cwd.fileName == some "probe" then cwd / ".." / ".." else cwd
  for dir in #[scope / "..",scope] do
    let h ← liftIO <| IO.Process.output {
      cmd := "/usr/bin/shasum", args := #["-a","256","-c","STATEMENT_FREEZE.sha256"], cwd := some dir }
    unless h.exitCode == 0 do throwError "Statement freeze failed {dir}: {h.stdout}"
  let env := (← getEnv).setExporting false
  for m in #[`R3CAssembly,`R3CStatements,`A9XNegativeA93] do
    if (env.getModuleIdx? m).isSome then throwError "Unexpected Row 8 module {m}"
  let own := #[`R10FDesignFibersR43,`R10FBareGapsR43,`R10FProperFromBareR43,
    `R10FExplicitGapEscapeR43,`R10FClosedMeetingR43,`R10FMeetingCoreR43,
    `R10FHoleFrontiersR43,`R10FPairedCellsR43,`R10FHostSmoothInteriorR43,
    `R10FSmoothBallR43,`R10FProtectedCoversR43,`R10FLocalizedNullityR43,
    `R10FHalfspaceBoundaryR43,`R10FIntrinsicInteriorR43,`R10FNegativeRootR43,
    `R10FProtectedEngulfingR43,`R10FBallRimR43,
    `R10FFrameR43,`R10FNonVacuityR43]
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  let mut count : Nat := 0
  for m in own do
    let some idx := env.getModuleIdx? m | throwError "Missing owned module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {m}"
    if data.constNames.isEmpty then throwError "No owned declarations {m}"
    for n in data.constNames do
      let some ci := env.find? n | throwError "Unresolved owned declaration {n}"
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
        throwError "Bad origin for {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || n.toString.endsWith "_unsafe_rec" ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration {n}"
      let axs ← Lean.collectAxioms n
      unless axs.all allowed.contains do throwError "Unexpected axioms for {n}: {axs}"
      count := count + 1
  let some terminal := env.find? ``row10Target_of_protected_engulfing_leaves |
    throwError "Missing terminal theorem"
  let mut cursor := terminal.type
  let mut binders : Array Name := #[]
  let mut finished := false
  for _ in [0:4096] do
    match cursor with
    | .forallE n _ b bi =>
      if bi == .default then binders := binders.push n
      cursor := b
    | .letE _ _ _ b _ => cursor := b
    | .mdata _ b => cursor := b
    | _ =>
      finished := true
      break
  unless finished && binders == #[`F,`P,`U,`J,`Charts,`L,`O,`S,`B,`Fork,`M,`_Frontier,
      `Bind,`Gaps,`SphereSource,`B8] do
    throwError "Unexpected terminal telescope {binders}"
  let excluded := #[`Poincare4D.PlacementContract.SBRetainedGeometry,
    `Poincare4D.PlacementContractR2.RetainedGeometry, `Poincare4D.PlacementContractR3.RawStageComparison,
    `Poincare4D.R10F.frontierIdentitySpecification,`Poincare4D.R10F.compactExtensionSpecification,
    `Poincare4D.R10F.ClosedDesignModel,`Poincare4D.Row34R3.a9Target,`Poincare4D.Row34R3.theorem44Strong_of]
  let mut seen : Std.HashSet Name := {}
  let mut todo : Array Name := #[``row10Target_of_protected_engulfing_leaves]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    unless seen.contains n do
      seen := seen.insert n
      if excluded.contains n then throwError "Unexpected legacy dependency {n}"
      let some ci := env.find? n | throwError "Unresolved transitive constant {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Forbidden dependency {n}"
      if ci.isAxiom && !allowed.contains n then throwError "Unexpected transitive axiom {n}"
      let val := match ci with
        | .defnInfo v => #[v.value]
        | .thmInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      for e in val.push ci.type do
        for dep in e.getUsedConstants do
          unless seen.contains dep do todo := todo.push dep
  for n in #[``negativeRootExposure, ``initialBallBoundary_of_interior_balls,
      ``R42.row10Target_of_named_leaves, ``ActualAlphaDesign.actualAlphaRecognition_holds] do
    unless seen.contains n do throwError "Missing required dependency {n}"
  logInfo m!"R10F_AUDIT6_PASS owned={count} closure={seen.size} telescope={binders}"

end Poincare4D.R10F.Audit6
