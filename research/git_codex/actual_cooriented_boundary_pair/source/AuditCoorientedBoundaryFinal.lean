import CoorientedBoundaryFinal
import CoorientedBoundaryTypeProbe
import Lean

open Lean Elab Command Meta in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CoorientedBoundaryTarget, `CoorientedBoundaryCore,
    `CoorientedBoundaryConsumer, `CoorientedBoundaryTargetV2, `CoorientedBoundaryFinal]
  let diagnostics : Array Name := #[`CoorientedBoundaryTypeProbe]
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => env.mainModule
    if owned.contains m || diagnostics.contains m || m == env.mainModule then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Owned axiom/unsafe/partial/implementedBy: {n}"
      count := count + 1
      counts := counts.insert m (counts.getD m 0 + 1)
      liftIO <| IO.println s!"AUDIT\t{m}\t{n}\tprivate={isPrivateName n}\tinternal={n.isInternalDetail}\t{axs}"
  for m in owned do
    if counts.getD m 0 == 0 then throwError "No owned declarations: {m}"
    liftIO <| IO.println s!"MODULE\t{m}\t{counts.getD m 0}"
  for m in diagnostics.push env.mainModule do
    if counts.getD m 0 != 0 then throwError "Diagnostic/gate unexpectedly adds declarations: {m}"
    liftIO <| IO.println s!"DECLARATION_FREE\t{m}"
  liftTermElabM do
    let target ← getConstInfo `Poincare4D.ActualCoorientedBoundaryPair.actualBoundaryCoorientedPairTargetV2
    let expected ← forallTelescope target.type fun xs _ =>
      mkForallFVars xs (mkAppN (mkConst target.name (target.levelParams.map Level.param)) xs)
    for n in #[`Poincare4D.ActualCoorientedBoundaryPair.actualBoundaryCoorientedPairTargetV2_holds,
        `Poincare4D.ActualCoorientedBoundaryPair.exact_raw_cooriented_boundary_consumer_v2] do
      let proof ← getConstInfo n
      unless ← isDefEq proof.type expected do
        throwError "Final theorem does not have the exact explicitly frozen V2 target: {n}"
      logInfo m!"EXACT_V2_TYPE {n}"
    let old ← getConstInfo `Poincare4D.ActualCoorientedBoundaryPair.actualBoundaryCoorientedPairTarget
    let oldExpected ← forallTelescope old.type fun xs _ =>
      mkForallFVars xs (mkAppN (mkConst old.name (old.levelParams.map Level.param)) xs)
    let oldProof ← getConstInfo `Poincare4D.ActualCoorientedBoundaryPair.actualBoundaryCoorientedPairTarget_holds
    if ← isDefEq oldProof.type oldExpected then
      throwError "Historical V1 mismatch unexpectedly disappeared; reassess signature diagnosis"
    logInfo "V1_NO_T2_UNIVERSAL_CLOSURE_NOT_DISCHARGED"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println "COORIENTED_BOUNDARY_V2_EXACT_RAW_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS"

#check @Poincare4D.ActualCoorientedBoundaryPair.whole_frontier_integer_of_cooriented_pair
#check @Poincare4D.ActualCoorientedBoundaryPair.whole_frontier_integer_of_independent_arc_pair
#check @Poincare4D.ActualCoorientedBoundaryPair.original_AD_cooriented_whole_boundary_integer
