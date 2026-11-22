import R10FJointR45
import R10FSpineEngulfingR45
import R10FTreeStageR45
import Lean

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace Poincare4D.R10F.Audit8R45
open Lean Elab Command
open R41 R43 R44 R45

run_cmd do
  unless Lean.versionString == "4.35.0" do throwError "Wrong Lean version {Lean.versionString}"
  let cwd ← liftIO IO.currentDir
  let scope := if cwd.fileName == some "probe" then cwd / ".." / ".." else cwd
  for dir in #[scope / "..", scope / ".." / "continuation6"] do
    let h ← liftIO <| IO.Process.output {
      cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", "STATEMENT_FREEZE.sha256"],
      cwd := some dir }
    unless h.exitCode == 0 do throwError "Statement freeze failed {dir}: {h.stdout}"
  let env := (← getEnv).setExporting false
  for m in #[`R3CAssembly, `R3CStatements, `A9XNegativeA93] do
    if (env.getModuleIdx? m).isSome then throwError "Unexpected Row 8 module {m}"
  let own := #[
    `R10FStatementsR45, `R10FSmoothSourceR45, `R10FCollarLiftR45, `R10FFrameR45,
    `R10FNonVacuityR45, `R10FJointR45,
    `R10FSmoothPushR45, `R10FSpineEngulfingR45,
    `R10FArcPushR45, `R10FArcEngulfingR45, `R10FArcStageR45, `R10FTreeStageR45]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for m in own do
    let some idx := env.getModuleIdx? m | throwError "Missing owned module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {m}"
    if data.constNames.isEmpty then throwError "No owned declarations {m}"
    for n in data.constNames do
      let some ci := env.find? n | throwError "Unresolved owned declaration {n}"
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
        throwError "Bad origin for {n}"
      let ns := n.toString
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || ns.endsWith "_unsafe_rec" ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration {n}"
      let axs ← Lean.collectAxioms n
      unless axs.all allowed.contains do throwError "Unexpected axioms for {n}: {axs}"
      count := count + 1
  let some terminal := env.find? ``row10Target_of_named_leaves_R45 |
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
  unless finished && binders == #[`F, `CF, `P, `U, `J, `O, `M, `Bind, `SphereSource, `B8] do
    throwError "Unexpected terminal telescope {binders}"
  unless cursor.getAppFn.constName? == some ``R41.row10Target do
    throwError "Unexpected terminal conclusion head {cursor.getAppFn}"
  let excluded := #[
    `Poincare4D.PlacementContract.SBRetainedGeometry,
    `Poincare4D.PlacementContractR2.RetainedGeometry,
    `Poincare4D.PlacementContractR3.RawStageComparison,
    `Poincare4D.R10F.frontierIdentitySpecification,
    `Poincare4D.R10F.compactExtensionSpecification,
    `Poincare4D.R10F.ClosedDesignModel,
    `Poincare4D.Row34R3.a9Target,
    `Poincare4D.Row34R3.theorem44Strong_of]
  let roots := #[
    ``row10Target_of_named_leaves_R45,
    ``smooth_regular_of_smooth_iteration,
    ``smooth_retained_of_smooth_iteration,
    ``liftConditions_of_closed_range_R45,
    ``protectedEngulfingR45_interior,
    ``protectedEngulfingR45_protected,
    ``protectedEngulfingR45_strict,
    ``unary_r45_inputs_nonvacuous,
    ``unaryPos_r45_inputs_nonvacuous,
    ``binaryMixed_r45_inputs_nonvacuous,
    ``canonical_joint_chain_R45,
    ``unaryPos_joint_chain_R45,
    ``binaryMixed_joint_chain_R45,
    ``smooth_ball_engulf_tube_step,
    ``tube_engulfing_E4_nonvacuous,
    ``protectedUpperCharts_of_spine_and_slit_disks_R45,
    ``multi_step_tube_engulfing_E4_nonvacuous,
    ``exists_supported_arc_push_prod,
    ``exists_supported_arc_push_prod_rev,
    ``smooth_engulf_embedded_arc_R45,
    ``smooth_engulf_finite_tree_R45,
    ``smooth_engulf_arc_in_protected_stage_R45,
    ``curved_arc_engulfing_E4_nonvacuous,
    ``smooth_engulf_finite_tree_in_protected_stage_R45,
    ``exists_supported_rect_push_prod,
    ``smooth_engulf_chart_disk_R45,
    ``smooth_disk_push_E4_nonvacuous]
  let mut seen : Std.HashSet Name := {}
  let mut todo : Array Name := roots
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    unless seen.contains n do
      seen := seen.insert n
      if excluded.contains n then throwError "Unexpected legacy dependency {n}"
      let some ci := env.find? n | throwError "Unresolved transitive constant {n}"
      if ci.isUnsafe || ci.isPartial || n.toString.endsWith "_unsafe_rec" then
        throwError "Forbidden dependency {n}"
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
  for n in #[``bareGapCompact_of_meeting, ``proper_of_meeting,
      ``RepairedBallControl.toIterationControl,
      ``ActualAlphaDesign.actualAlphaRecognition_holds] do
    unless seen.contains n do throwError "Missing required dependency {n}"
  logInfo m!"R10F_AUDIT8_R45_PASS own_mods={own.size} owned={count} closure={seen.size} telescope={binders}"

end Poincare4D.R10F.Audit8R45
