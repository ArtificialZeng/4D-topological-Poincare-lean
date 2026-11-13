import ActualAlphaSanity
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let N := `Poincare4D.ActualAlphaDesign
  let owned : Array Name := #[`ActualAlphaTreeTarget, `ActualAlphaRecognitionTarget,
    `ActualAlphaDesignQuotientTarget, `ActualAlphaSanity]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut names : Array Name := #[]
  let mut found : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    if owned.contains env.header.moduleNames[i]! then
      found := found.push env.header.moduleNames[i]!
      names := names ++ env.header.moduleData[i]!.constNames
  unless owned.all found.contains do throwError "Missing owned module: {found}"
  for n in names do
    let some ci := env.find? n | throwError "Missing owned declaration {n}"
    if ci.isAxiom then throwError "Owned axiom: {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy: {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
  for (target, moduleName) in #[
      (`treePathDesignOfTarget, `ActualAlphaTreeTarget),
      (`actualAlphaRecognitionTarget, `ActualAlphaRecognitionTarget),
      (`actualAlphaDesignQuotientTarget, `ActualAlphaDesignQuotientTarget)] do
    let n := N ++ target
    let some (.defnInfo ci) := env.find? n | throwError "Frozen target not a definition: {n}"
    unless ci.type == mkSort Level.zero do throwError "Frozen target not Prop: {n}"
    let some idx := env.getModuleIdxFor? n | throwError "Missing target origin"
    unless env.header.moduleNames[idx.toNat]! == moduleName do throwError "Wrong target provenance"
  for proof in #[`treePathDesignOf_holds, `actualAlphaRecognition_holds, `actualAlphaDesignQuotient_holds] do
    if (env.find? (N ++ proof)).isSome then throwError "Proof beyond phase1 boundary: {proof}"
  for t in #[`repeatedCode_valid, `forkCode_valid, `forkCode_branch_variation,
      `pathDesignOf_length, `unary_repeated_nonempty, `designCarrier_closed, `designChart_inner_seam] do
    let some (.thmInfo _) := env.find? (N ++ t) | throwError "Missing sanity theorem: {t}"
  for (n, moduleName) in #[
      (`Poincare4D.IdealHandleModel.idealTheorem81_holds, `IdealTheorem81),
      (`Poincare4D.IdealAdapter.actualIdealRootComparison_holds, `ActualIdealRootComparison)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing imported supplier {n}"
    unless env.header.moduleNames[idx.toNat]! == moduleName do throwError "Wrong supplier origin"
  let some ci := env.find? `Poincare4D.IdealHandleModel.idealTheorem81_holds | throwError "Missing ideal endpoint"
  unless ci.type == mkConst `Poincare4D.IdealHandleModel.idealTheorem81Target do
    throwError "Wrong imported ideal theorem type"
  liftIO <| IO.println s!"OWNED_CONSTANTS {names.size}"
  liftIO <| IO.println "ACTUAL_ALPHA_PHASE1_STATEMENTS_SANITY_STD3_PASS"

#print axioms Poincare4D.ActualAlphaDesign.forkCode_valid
#print axioms Poincare4D.ActualAlphaDesign.forkCode_branch_variation
#print axioms Poincare4D.ActualAlphaDesign.designCarrier_closed
