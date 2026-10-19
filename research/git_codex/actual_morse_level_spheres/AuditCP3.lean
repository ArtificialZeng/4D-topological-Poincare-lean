import ActualNativeLevelSpheres
import ActualBeltProductNeighborhood
import ActualNativeBeltNeighborhood
import ActualBeltAmbientSmooth
import ActualNativeAttachingNeighborhood
import Lean

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let modules := env.header.moduleNames
  let targets : Array Name := #[`ActualLevelSpheres,`ActualNativeLevelSpheres,`BeltNormalCoordinates,`ActualBeltProductNeighborhood,`ActualNativeBeltNeighborhood,`ActualBeltAmbientSmooth,`AttachingNormalCoordinates,`ActualAttachingProductNeighborhood,`ActualNativeAttachingNeighborhood]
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

#check @Poincare4D.ActualMorseLevelSpheres.attachingSphereAt
#check @Poincare4D.ActualMorseLevelSpheres.beltSphereAt
#check @Poincare4D.ActualMorseLevelSpheres.jointBeltSphere_native_interior
#print axioms Poincare4D.ActualMorseLevelSpheres.isClosedEmbedding_attachingSphereAt
#print axioms Poincare4D.ActualMorseLevelSpheres.isClosedEmbedding_beltSphereAt
#print axioms Poincare4D.ActualMorseLevelSpheres.joint_indexTwo_belt_resident
#print axioms Poincare4D.ActualMorseLevelSpheres.joint_indexThree_attaching_resident

#check @Poincare4D.ActualMorseLevelSpheres.beltTubeHomeomorph
#check @Poincare4D.ActualMorseLevelSpheres.indexTwo_belt_product_neighborhood
#print axioms Poincare4D.ActualMorseLevelSpheres.beltTubeHomeomorph
#print axioms Poincare4D.ActualMorseLevelSpheres.isOpen_beltTubeSet
#print axioms Poincare4D.ActualMorseLevelSpheres.indexTwo_belt_product_neighborhood

#check @Poincare4D.ActualMorseLevelSpheres.jointBeltTube_native_interior
#print axioms Poincare4D.ActualMorseLevelSpheres.jointBeltTube_native_interior
#print axioms Poincare4D.ActualMorseLevelSpheres.jointBeltTube_original_band

#check @Poincare4D.ActualMorseLevelSpheres.beltTube_ambient_smooth
#print axioms Poincare4D.ActualMorseLevelSpheres.beltTube_ambient_smooth

#check @Poincare4D.ActualMorseLevelSpheres.attachingTubeHomeomorph
#check @Poincare4D.ActualMorseLevelSpheres.indexThree_attaching_product_neighborhood
#check @Poincare4D.ActualMorseLevelSpheres.attachingTube_ambient_smooth
#print axioms Poincare4D.ActualMorseLevelSpheres.attachingTubeHomeomorph
#print axioms Poincare4D.ActualMorseLevelSpheres.indexThree_attaching_product_neighborhood
#print axioms Poincare4D.ActualMorseLevelSpheres.jointAttachingTube_native_interior
#print axioms Poincare4D.ActualMorseLevelSpheres.jointAttachingTube_original_band
#print axioms Poincare4D.ActualMorseLevelSpheres.attachingTube_ambient_smooth
