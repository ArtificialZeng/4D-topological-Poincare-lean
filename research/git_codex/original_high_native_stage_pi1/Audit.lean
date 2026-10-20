import OriginalHighNativeStagePi1
import Lean

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let targets : Array Name := #[`IndexedFiniteHandleCharts,`IndexedOriginalJointFamily,
    `ActualSameOriginalHighStage,`OriginalHighNativeStagePi1]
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
  if count<5 then throwError "Too few owned declarations"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.OriginalHighNativeStagePi1.exists_indexed_finite_disjoint_handle_charts
#check @Poincare4D.OriginalHighNativeStagePi1.exists_indexed_original_joint_family
#check @Poincare4D.OriginalHighNativeStagePi1.exists_same_original_high_native_stage_pi1
#check @Poincare4D.OriginalHighNativeStagePi1.exists_original_high_native_stage_pi1
#print axioms Poincare4D.OriginalHighNativeStagePi1.exists_indexed_finite_disjoint_handle_charts
#print axioms Poincare4D.OriginalHighNativeStagePi1.exists_indexed_original_joint_family
#print axioms Poincare4D.OriginalHighNativeStagePi1.exists_same_original_high_native_stage_pi1
#print axioms Poincare4D.OriginalHighNativeStagePi1.exists_original_high_native_stage_pi1
