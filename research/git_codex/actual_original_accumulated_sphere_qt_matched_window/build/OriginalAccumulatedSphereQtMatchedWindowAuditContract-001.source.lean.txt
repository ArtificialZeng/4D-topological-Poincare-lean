import OriginalAccumulatedSphereQtMatchedWindowMain
import Lean

set_option autoImplicit false
set_option maxRecDepth 4096
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let main := `Poincare4D.ActualOriginalAccumulatedSphereQtMatchedWindow.originalAccumulatedSphereQtMatchedWindowTarget_holds
  let raw := `Poincare4D.ActualOriginalAccumulatedSphereQtMatchedWindow.originalAccumulatedSphereQtMatchedWindowTarget
  let lit := `Poincare4D.ActualOriginalAccumulatedSphereQtMatchedWindow.originalAccumulatedSphereQtMatchedWindowFullLiteralTarget
  let contract := `Poincare4D.ActualOriginalAccumulatedSphereQtMatchedWindow.originalAccumulatedSphereQtMatchedWindow_full_literal_iff
  let litProof := `Poincare4D.ActualOriginalAccumulatedSphereQtMatchedWindow.exact_raw_original_accumulated_sphere_qt_matched_window
  let some (.thmInfo pi) := env.find? main | throwError "Missing exact raw supplier"
  let some (.defnInfo ri) := env.find? raw | throwError "Missing frozen raw target"
  let some (.defnInfo li) := env.find? lit | throwError "Missing complete literal target"
  let some (.thmInfo ci) := env.find? contract | throwError "Missing literal equivalence"
  let some (.thmInfo lpi) := env.find? litProof | throwError "Missing literal supplier"
  let levels := pi.levelParams.map Level.param
  unless pi.levelParams.length == ri.levelParams.length &&
      pi.levelParams.length == li.levelParams.length &&
      pi.levelParams.length == ci.levelParams.length &&
      pi.levelParams.length == lpi.levelParams.length &&
      pi.type == mkConst raw levels do
    throwError "Changed raw supplier type"
  let ct := ci.type.instantiateLevelParams ci.levelParams levels
  let lpt := lpi.type.instantiateLevelParams lpi.levelParams levels
  unless ct.isAppOfArity `Iff 2 && ct.getArg! 0 == mkConst raw levels &&
      ct.getArg! 1 == mkConst lit levels do
    throwError "Changed literal equivalence or supplier"
  let rb := ri.value.instantiateLevelParams ri.levelParams levels
  let lb := li.value.instantiateLevelParams li.levelParams levels
  unless rb.isForall && lb.isForall && lpt.isForall &&
      (← liftTermElabM <| Meta.isDefEq rb lb) &&
      (← liftTermElabM <| Meta.isDefEq lpt lb) do
    throwError "Literal and expanded consumer do not match the frozen raw target"
  let consumerDependencies := lpi.value.getUsedConstants
  unless consumerDependencies.contains main && consumerDependencies.contains contract do
    throwError "Expanded consumer does not use the raw supplier and its literal equivalence"
  liftIO <| IO.println s!"SUPPLIED {main} {raw}"
  liftIO <| IO.println s!"SUPPLIED {litProof} {lit} LITERAL {contract}"

