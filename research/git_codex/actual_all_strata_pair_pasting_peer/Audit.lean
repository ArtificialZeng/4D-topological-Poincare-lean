import ActualAllCellUpperTransport
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`AllRegions, `AllLocalPairs, `AllPasting, `ActualAllCellUpperTransport]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut seen : Array Name := #[]
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy declaration: {n}"
        if ci.isAxiom then throwError "Unexpected owned mathematical axiom: {n}"
        count := count + 1
        unless seen.contains m do seen := seen.push m
        liftIO <| IO.println s!"PEER_AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless targets.all seen.contains do throwError "Missing original module in independent all-owned gate"
  if count != 29 then throwError "Unexpected original owned declaration count {count}, expected 29"
  liftIO <| IO.println s!"COUNT\t{count}"

#print Poincare4D.ActualAllStrataPairPasting.allAttachmentSource
#print Poincare4D.ActualAllStrataPairPasting.allRegion
#check @Poincare4D.ActualNativeInteriorPair.interiorPhysicalFaceHomeomorph
#check @Poincare4D.ActualNativeInteriorPair.nativeInteriorSource_original_cell
#check @Poincare4D.ActualNativeInteriorPair.nativeInteriorSource_range_eq
#check @Poincare4D.ActualNativeInteriorPair.nativeInteriorLiteralPairHomeomorph
#check @Poincare4D.ActualAllStrataPairPasting.allRegionPair
#check @Poincare4D.ActualAllStrataPairPasting.allStrataPastingHomeomorph
#check @Poincare4D.ActualAllStrataPairPasting.exists_actual_all_cell_upper_transport
#print axioms Poincare4D.ActualAllStrataPairPasting.allSource_inter_region_eq_local
#print axioms Poincare4D.ActualAllStrataPairPasting.allRegionPair_fixes_seam
#print axioms Poincare4D.ActualAllStrataPairPasting.allSourceTarget_outside_interiors
#print axioms Poincare4D.ActualAllStrataPairPasting.allStrataPastingHomeomorph
#print axioms Poincare4D.ActualAllStrataPairPasting.exists_actual_all_cell_upper_transport
