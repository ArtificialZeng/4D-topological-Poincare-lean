import ReverseIndexedJointFamily
import Lean

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let targets : Array Name := #[`EmptyPhysicalJointFamilies,`ReverseIndexedJointFamily]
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
  if count < 6 then throwError "Too few owned declarations"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.ActualReverseLocalJointFamily.negative_bottom_index_isEmpty
#check @Poincare4D.ActualReverseLocalJointFamily.negative_top_index_isEmpty
#check @Poincare4D.ActualReverseLocalJointFamily.negativeBottomFamily
#check @Poincare4D.ActualReverseLocalJointFamily.negativeTopFamily
#check @Poincare4D.ActualReverseLocalJointFamily.negative_endRegion_eq_empty
#check @Poincare4D.ActualReverseLocalJointFamily.exists_actual_reverse_indexed_joint_family
#print axioms Poincare4D.ActualReverseLocalJointFamily.negative_bottom_index_isEmpty
#print axioms Poincare4D.ActualReverseLocalJointFamily.negative_top_index_isEmpty
#print axioms Poincare4D.ActualReverseLocalJointFamily.negativeBottomFamily
#print axioms Poincare4D.ActualReverseLocalJointFamily.negativeTopFamily
#print axioms Poincare4D.ActualReverseLocalJointFamily.negative_endRegion_eq_empty
#print axioms Poincare4D.ActualReverseLocalJointFamily.exists_actual_reverse_indexed_joint_family
