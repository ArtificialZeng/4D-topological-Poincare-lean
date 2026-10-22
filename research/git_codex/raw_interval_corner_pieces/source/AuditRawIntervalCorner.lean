import RawIntervalConsumer
import Lean

#print axioms Poincare4D.RawIntervalCorner.curve_local_injective_velocity
#print axioms Poincare4D.RawIntervalCorner.exists_prescribed_local_corner_patch_local
#print axioms Poincare4D.RawIntervalCorner.actualPrescribedCornerNormalFrame_local
#print axioms Poincare4D.RawIntervalCorner.rawIntervalCornerTarget_holds
#print axioms Poincare4D.RawIntervalCorner.original_raw_two_corner_pieces

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`RawIntervalCornerTarget, `RawIntervalLocalPatch,
    `RawIntervalNormalFrame, `RawIntervalCornerFinal, `RawIntervalConsumer]
  let origins : Array (Name × Name) := #[
    (`Poincare4D.WholeWhitneyCollar.TubeArcData, `WholeCollarTarget),
    (`Poincare4D.WholeWhitneyCollar.CornerPiece, `CornerPiecesTarget),
    (`Poincare4D.PrescribedLocalCornerPatch.PrescribedPatchData, `PrescribedLocalCornerPatch),
    (`Poincare4D.PrescribedCornerNormalFrame.ContinuousNormalFrameOn, `ActualPatchNormalFrame)]
  for (n, expected) in origins do
    let some idx := env.getModuleIdxFor? n | throwError "Missing original declaration {n}"
    unless env.header.moduleNames[idx.toNat]! == expected do throwError "Changed provenance {n}"
    liftIO <| IO.println s!"ORIGIN\t{n}\t{expected}"
  let mut counts : Std.HashMap Name Nat := {}
  let mut count := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let mn := env.header.moduleNames[idx.toNat]!
      if owned.contains mn then
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Owned axiom/unsafe/partial/implementedBy {n}"
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstd3 {n}: {axs}"
        counts := counts.insert mn (counts.getD mn 0+1)
        count := count+1
        liftIO <| IO.println s!"AUDIT\t{n}\t{mn}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for mn in owned do
    unless counts.getD mn 0>0 do throwError "No owned declarations in {mn}"
    liftIO <| IO.println s!"MODULE\t{mn}\t{counts.getD mn 0}"
  liftIO <| IO.println s!"ALL_OWNED_STD3_SAFETY_PASS COUNT={count}"
