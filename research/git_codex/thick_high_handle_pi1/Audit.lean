import ThickHandleResidents
import Lean

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let targets : Array Name := #[`ThickHandleRadialCover,`ThickHandleOverlap,
    `ThickHandleRadialPush,`ThickHandleOuterRetraction,`ThickHandleFundamentalGroup,
    `FiniteHighHandleSequence,`ThickHandleResidents]
  let moduleNames := env.header.moduleNames
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut count := 0
  let mut seen : Array Name := #[]
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ←collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy {n}"
        if ci.isAxiom then throwError "Owned mathematical axiom {n}"
        count := count+1
        unless seen.contains m do seen := seen.push m
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless targets.all seen.contains do throwError "Missing expected module"
  if count<70 then throwError "Unexpectedly small audit"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.ThickHighHandlePi1.lowerContinuousMap
#check @Poincare4D.ThickHighHandlePi1.innerHomeomorphBallProduct
#check @Poincare4D.ThickHighHandlePi1.overlapHomeomorphShellProduct
#check @Poincare4D.ThickHighHandlePi1.simplyConnected_overlap
#check @Poincare4D.ThickHighHandlePi1.outerHomotopyEquiv
#check @Poincare4D.ThickHighHandlePi1.highHandleLower_bijective
#check @Poincare4D.ThickHighHandlePi1.highHandleLowerEquiv_toMonoidHom
#check @Poincare4D.ThickHighHandlePi1.pathConnected_handleAdjunction
#check @Poincare4D.ThickHighHandlePi1.highHandle_simplyConnected_iff
#check @Poincare4D.ThickHighHandlePi1.threeTwoHandleLower_bijective
#check @Poincare4D.ThickHighHandlePi1.fourOneHandleLower_bijective
#check @Poincare4D.ThickHighHandlePi1.HighHandleSequence.map_bijective
#check @Poincare4D.ThickHighHandlePi1.HighHandleSequence.pi1Equiv_toMonoidHom
#check @Poincare4D.ThickHighHandlePi1.HighHandleSequence.simplyConnected_iff
#check @Poincare4D.ThickHighHandlePi1.fiberSensitive_different_same_core
#check @Poincare4D.ThickHighHandlePi1.fiberSensitive_lower_pi1_bijective
#check @Poincare4D.ThickHighHandlePi1.pointThreeFourSequence
#check @Poincare4D.ThickHighHandlePi1.threeHandle_center_not_in_lower
#print axioms Poincare4D.ThickHighHandlePi1.highHandleLower_bijective
#print axioms Poincare4D.ThickHighHandlePi1.highHandle_simplyConnected_iff
#print axioms Poincare4D.ThickHighHandlePi1.HighHandleSequence.map_bijective
#print axioms Poincare4D.ThickHighHandlePi1.HighHandleSequence.simplyConnected_iff
#print axioms Poincare4D.ThickHighHandlePi1.fiberSensitive_different_same_core
#print axioms Poincare4D.ThickHighHandlePi1.fiberSensitive_lower_pi1_bijective
#print axioms Poincare4D.ThickHighHandlePi1.pointThreeFour_simplyConnected
#print axioms Poincare4D.ThickHighHandlePi1.threeHandle_center_not_in_lower
