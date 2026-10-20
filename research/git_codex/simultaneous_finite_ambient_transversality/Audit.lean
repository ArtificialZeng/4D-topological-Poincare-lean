import SimultaneousProductDiffeomorphism
import Lean

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let targets : Array Name := #[`ControlledNormalProducts,`ControlledTubeAmbient,`SeparatedTubeSupports,`FiniteAmbientComposition,`FiniteParallelChoices,`SimultaneousAmbientFamily,`SimultaneousFiniteTransversality,`ActualLevelSimultaneousEnds,`SimultaneousProductDiffeomorphism]
  let externalTargets : Array Name := #[`FiniteNormalReadingRegularValues,`FiniteTransverseParallelSlices]
  let moduleNames := env.header.moduleNames
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut count : Nat := 0
  let mut extCount : Nat := 0
  let mut seen : Array Name := #[]
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := moduleNames[idx.toNat]!
      if targets.contains m || externalTargets.contains m then
        let axs ←collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Unproved mathematical axiom: {n}"
        if targets.contains m then count:=count+1 else extCount:=extCount+1
        unless seen.contains m do seen:=seen.push m
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless (targets++externalTargets).all seen.contains do throwError "Missing audited source"
  liftIO <| IO.println s!"COUNT_OWNED\t{count}"
  liftIO <| IO.println s!"COUNT_EXTERNAL_DS092\t{extCount}"

#check @Poincare4D.SimultaneousFiniteAmbientTransversality.controlledNormalFlow_mem_old_ball
#check @Poincare4D.SimultaneousFiniteAmbientTransversality.exists_separatedTubeSupports
#check @Poincare4D.SimultaneousFiniteAmbientTransversality.ambient_preserves_core
#check @Poincare4D.SimultaneousFiniteAmbientTransversality.finiteAmbientCompose_on_core
#check @Poincare4D.SimultaneousFiniteAmbientTransversality.simultaneousAmbient
#check @Poincare4D.SimultaneousFiniteAmbientTransversality.simultaneousAmbient_on_core
#check @Poincare4D.SimultaneousFiniteAmbientTransversality.simultaneousAmbient_endpoint
#check @Poincare4D.SimultaneousFiniteAmbientTransversality.exists_simultaneous_finite_ambient_transversality
#check @Poincare4D.SimultaneousFiniteAmbientTransversality.exists_actual_level_simultaneous_ambient_protecting_ends
#print axioms Poincare4D.SimultaneousFiniteAmbientTransversality.controlledNormalFlow_mem_old_ball
#print axioms Poincare4D.SimultaneousFiniteAmbientTransversality.exists_separatedTubeSupports
#print axioms Poincare4D.SimultaneousFiniteAmbientTransversality.ambient_preserves_core
#print axioms Poincare4D.SimultaneousFiniteAmbientTransversality.finiteAmbientCompose_on_core
#print axioms Poincare4D.SimultaneousFiniteAmbientTransversality.simultaneousAmbient
#print axioms Poincare4D.SimultaneousFiniteAmbientTransversality.simultaneousAmbient_on_core
#print axioms Poincare4D.SimultaneousFiniteAmbientTransversality.simultaneousAmbient_endpoint
#print axioms Poincare4D.SimultaneousFiniteAmbientTransversality.exists_simultaneous_finite_ambient_transversality
#print axioms Poincare4D.SimultaneousFiniteAmbientTransversality.exists_actual_level_simultaneous_ambient_protecting_ends

#check @Poincare4D.SimultaneousFiniteAmbientTransversality.simultaneousProductDiffeomorph
#print axioms Poincare4D.SimultaneousFiniteAmbientTransversality.simultaneousProductDiffeomorph
