import ActualJointHandleObstacles
import Lean

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let modules := env.header.moduleNames
  let targets : Array Name := #[`UniformNormalNeighborhood,`NormalProductRestriction,`ActualRestrictedNormalProducts,`ActualJointHandleObstacles]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if targets.contains modules[idx.toNat]! then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy declaration: {n}"
        if ci.isAxiom then throwError "Unexpected owned mathematical axiom: {n}"
        count := count+1
        liftIO <| IO.println s!"AUDIT\t{modules[idx.toNat]!}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  if count<2 then throwError "Unexpectedly small declaration set {count}"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.ActualNormalTubeObstacleAvoidance.exists_uniform_normal_radius
#check @Poincare4D.ActualNormalTubeObstacleAvoidance.beltRestrictedProduct
#check @Poincare4D.ActualNormalTubeObstacleAvoidance.attachingRestrictedProduct
#check @Poincare4D.ActualNormalTubeObstacleAvoidance.exists_joint_belt_protected_product
#check @Poincare4D.ActualNormalTubeObstacleAvoidance.exists_joint_attaching_protected_product
#print axioms Poincare4D.ActualNormalTubeObstacleAvoidance.exists_uniform_normal_radius
#print axioms Poincare4D.ActualNormalTubeObstacleAvoidance.restrictedNormalHomeomorph
#print axioms Poincare4D.ActualNormalTubeObstacleAvoidance.actualHandleObstacle_closed
#print axioms Poincare4D.ActualNormalTubeObstacleAvoidance.jointBeltSphere_disjoint_obstacle
#print axioms Poincare4D.ActualNormalTubeObstacleAvoidance.jointAttachingSphere_disjoint_obstacle
#print axioms Poincare4D.ActualNormalTubeObstacleAvoidance.exists_joint_belt_protected_product
#print axioms Poincare4D.ActualNormalTubeObstacleAvoidance.exists_joint_attaching_protected_product
#print axioms Poincare4D.ActualNormalTubeObstacleAvoidance.indexTwo_beltRestricted_resident
#print axioms Poincare4D.ActualNormalTubeObstacleAvoidance.indexThree_attachingRestricted_resident
