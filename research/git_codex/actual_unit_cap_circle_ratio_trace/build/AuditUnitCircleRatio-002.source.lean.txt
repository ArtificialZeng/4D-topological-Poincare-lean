import UnitCircleRatioMain
import UnitTotalTrivializationBridge
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapCircleRatioTraceGate
theorem actual_ratio : ActualUnitCapCircleRatioTrace.unitCircleRatioChosenTarget :=
  ActualUnitCapCircleRatioTrace.actual_unit_circle_ratio
end Poincare4D.ActualUnitCapCircleRatioTraceGate
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`UnitCircleRatioTarget, `UnitCircleSourceGeometry,
    `UnitCircleOutside, `UnitCircleRatioEll, `UnitCircleRatioCore, `UnitCircleRatioMain,
    `UnitTotalTrivializationBridge, `AuditUnitCircleRatio]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditUnitCircleRatio
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"

  let producers : Array Name := #[
    `Poincare4D.ActualUnitCapCircleRatioTrace.actual_unit_circle_ratio,
    `Poincare4D.ActualUnitCapCircleRatioTrace.actual_unit_circle_ratio_literal]
  let targets : Array Name := #[
    `Poincare4D.ActualUnitCapCircleRatioTrace.unitCircleRatioChosenTarget]
  let some pRaw := env.find? producers[0]! | throwError "Missing actual producer"
  unless pRaw.type == mkConst (targets[0]!) do throwError "Changed frozen raw"
  let some pLiteral := env.find? producers[1]! | throwError "Missing actual literal"
  let some tRaw := env.find? targets[0]! | throwError "Missing frozen raw"
  let some tBody := tRaw.value? | throwError "Frozen raw has no body"
  unless (← liftTermElabM <| Meta.isDefEq pLiteral.type tBody) do
    throwError "Changed expanded literal"
  liftIO <| IO.println s!"LITERAL {producers[1]!}"
  for i in [:targets.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst (targets[i]!) do throwError "Changed frozen raw"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe closure {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualUnitCapCircleRatioTrace.unitCircleRatioChosenTarget_holds,
    `Poincare4D.ActualUnitCapCircleRatioTrace.unitCircleRatioData_of_clock,
    `Poincare4D.ActualUnitCapCircleRatioTrace.actual_ratio_cover_path,
    `Poincare4D.ActualUnitCapCircleRatioTrace.ratioEll,
    `Poincare4D.ActualUnitCapCircleRatioTrace.ratioEll_zero,
    `Poincare4D.ActualUnitCapCircleRatioTrace.ratioEll_one,
    `Poincare4D.ActualUnitCapCircleRatioTrace.circle_source_iff,
    `Poincare4D.ActualUnitCapCircleRatioTrace.circle_source_unique,
    `Poincare4D.ActualUnitCapCircleRatioTrace.circle_outside_loops,
    `Poincare4D.ActualUnitCapCircleRatioTrace.circle_outside_ratio,
    `Poincare4D.ActualUnitCircleAngularClock.actual_unit_circle_angular_clock,
    `Poincare4D.ActualUnitCircleAngularClock.clock_early,
    `Poincare4D.ActualUnitCircleAngularClock.clock_late,
    `Poincare4D.ActualUnitCapRelativeNormalMatching.UnitCapRelativeNormalMatchingData.unchanged_matching,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.MarkedBoundaryFrame.sigma_value,
    `Poincare4D.ActualUnitCapPrescribedSection.UnitCapPrescribedSectionData.sigma_value,
    `Poincare4D.ActualIntegerFramingObstruction.ActualIntegerFramingData.loop_value,
    `Poincare4D.ActualIntegerFramingObstruction.ActualIntegerFramingData.coordinate_restrict,
    `Poincare4D.ActualUnitCapIntegerInsertion.UnitCapIntegerInsertionData.source_boundary_iff,
    `Poincare4D.ActualUnitCapNativeBottomCoordinates.bottomSource_continuous]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println "ACTUAL_SAME_UNIT_CIRCLE_OLD_NEW_NATIVE_LOOPS_MATCH_OUTSIDE_UNIQUE_SOURCE_ARC_POSITIVE_FULL_COVER_CLAMP_NO_INTEGER_CHANGE_OR_ZERO_INPUT"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
