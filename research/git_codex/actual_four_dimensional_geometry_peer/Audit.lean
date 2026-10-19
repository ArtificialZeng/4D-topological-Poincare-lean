import ActualSmoothLevelResident
import ActualFullLevelSmoothFactor
import ActualBeltAmbientSmooth
import ActualNativeAttachingNeighborhood
import ActualLevelTransport
import Lean

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let moduleNames := env.header.moduleNames
  let targets : Array Name := #[`ActualLevelSpheres, `AmbientSmoothLevelAtlas, `LevelSlices, `ActualLevelTransport, `ActualNativeLevelSpheres, `AmbientSmoothChartTransfer, `BeltNormalCoordinates, `BoundarySliceData, `SliceAmbientSmoothChart, `ActualBeltProductNeighborhood, `AttachingNormalCoordinates, `BoundarySliceSmoothFormulas, `ActualAttachingProductNeighborhood, `ActualNativeBeltNeighborhood, `NativeProductSmoothChart, `ActualBeltAmbientSmooth, `ActualBoundarySmoothCharts, `ActualNativeAttachingNeighborhood, `ActualInteriorSmoothChart, `ActualFullLevelSmoothStructure, `ActualSmoothLevelResident, `AmbientSmoothLevelFactor, `ActualFullLevelSmoothFactor]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut seen : Array Name := #[]
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy declaration: {n}"
        if ci.isAxiom then throwError "Unexpected owned mathematical axiom: {n}"
        count := count+1
        unless seen.contains m do seen := seen.push m
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless targets.all seen.contains do throwError "Missing frozen target mathematical module"
  if count != 324 then throwError "Unexpected frozen all-owned declaration count {count}"
  -- A dependency's lazy equation lemma is first exported by an earlier reused
  -- dependency in this joint bank, rather than by ActualBeltProductNeighborhood.
  let relocated := `DifferentialGeometry.Topology.Morse.CellAttachment.modelHandleMap.eq_1
  let some ci := env.find? relocated | throwError "Missing relocated equation theorem"
  let axs ← collectAxioms relocated
  unless axs.all allowed.contains do throwError "Nonstandard relocated axioms {axs}"
  if ci.isUnsafe || ci.isPartial || ci.isAxiom || (Lean.Compiler.getImplementedBy? env relocated).isSome then
    throwError "Unsafe relocated equation theorem"
  let some idx := env.getModuleIdxFor? relocated | throwError "Missing relocated ownership"
  liftIO <| IO.println s!"RELOCATED\t{relocated}\t{moduleNames[idx.toNat]!}\t{axs}"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.ActualRegularMiddleLevelSmooth.exists_actual_full_level_smooth_structure
#check @Poincare4D.ActualRegularMiddleLevelSmooth.actualFullLevel_boundary_iff
#check @Poincare4D.ActualRegularMiddleLevelSmooth.actualFullLevel_contMDiff_factor
#check @Poincare4D.ActualRegularMiddleLevelSmooth.actual_resident_full_level_smooth
#check @Poincare4D.ActualMorseLevelSpheres.jointBeltSphereAt
#check @Poincare4D.ActualMorseLevelSpheres.indexTwo_belt_product_neighborhood
#check @Poincare4D.ActualMorseLevelSpheres.indexThree_attaching_product_neighborhood
#check @Poincare4D.ActualMorseLevelSpheres.beltTube_ambient_smooth
#check @Poincare4D.ActualMorseLevelSpheres.attachingTube_ambient_smooth
#check @Poincare4D.RegularLevelTransport.exists_actual_regular_level_transport
#print axioms Poincare4D.ActualRegularMiddleLevelSmooth.exists_actual_full_level_smooth_structure
#print axioms Poincare4D.ActualRegularMiddleLevelSmooth.actualFullLevel_contMDiff_factor
#print axioms Poincare4D.ActualMorseLevelSpheres.indexTwo_belt_product_neighborhood
#print axioms Poincare4D.ActualMorseLevelSpheres.indexThree_attaching_product_neighborhood
#print axioms Poincare4D.RegularLevelTransport.exists_actual_regular_level_transport
