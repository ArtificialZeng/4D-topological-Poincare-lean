import RelativeExtensionConsequences
import Lean
open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let targets : Array Name := #[`CompactLevelIsotopy,`CollarIsotopyAutomorphism,`SublevelCollarExtension,`SublevelExtensionSupport,`SublevelExtensionTraces,`SublevelIsotopyExtensionData,`ActualNativeSublevelExtension,`ChangedOriginalAttachment,`FixedPhysicalEndExtension,`RelativeExtensionConsequences]
  let moduleNames := env.header.moduleNames
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut count : Nat := 0
  let mut seen : Array Name := #[]
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := moduleNames[idx.toNat]!
      if targets.contains m then
        let axs ←collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms: {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Unproved mathematical axiom: {n}"
        count:=count+1
        unless seen.contains m do seen:=seen.push m
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless targets.all seen.contains do throwError "Missing audited source"
  liftIO <| IO.println s!"COUNT_OWNED\t{count}"

#check @Poincare4D.ActualLevelIsotopySlabExtension.compactLevelIsotopyOfSimultaneous
#print axioms Poincare4D.ActualLevelIsotopySlabExtension.compactLevelIsotopyOfSimultaneous

#check @Poincare4D.ActualLevelIsotopySlabExtension.collarIsotopyHomeomorph
#print axioms Poincare4D.ActualLevelIsotopySlabExtension.collarIsotopyHomeomorph

#check @Poincare4D.ActualLevelIsotopySlabExtension.sublevelExtension
#print axioms Poincare4D.ActualLevelIsotopySlabExtension.sublevelExtension

#check @Poincare4D.ActualLevelIsotopySlabExtension.sublevelExtension_fixed_below
#print axioms Poincare4D.ActualLevelIsotopySlabExtension.sublevelExtension_fixed_below

#check @Poincare4D.ActualLevelIsotopySlabExtension.sublevelExtension_value
#print axioms Poincare4D.ActualLevelIsotopySlabExtension.sublevelExtension_value

#check @Poincare4D.ActualLevelIsotopySlabExtension.sublevelExtension_upper
#print axioms Poincare4D.ActualLevelIsotopySlabExtension.sublevelExtension_upper

#check @Poincare4D.ActualLevelIsotopySlabExtension.sublevelSupport_compact
#print axioms Poincare4D.ActualLevelIsotopySlabExtension.sublevelSupport_compact

#check @Poincare4D.ActualLevelIsotopySlabExtension.sublevelExtension_stationary
#print axioms Poincare4D.ActualLevelIsotopySlabExtension.sublevelExtension_stationary

#check @Poincare4D.ActualLevelIsotopySlabExtension.exists_actual_native_sublevel_extension
#print axioms Poincare4D.ActualLevelIsotopySlabExtension.exists_actual_native_sublevel_extension

#check @Poincare4D.ActualLevelIsotopySlabExtension.exists_original_morse_sublevel_extension
#print axioms Poincare4D.ActualLevelIsotopySlabExtension.exists_original_morse_sublevel_extension

#check @Poincare4D.ActualLevelIsotopySlabExtension.changedAttachmentHomeomorph
#print axioms Poincare4D.ActualLevelIsotopySlabExtension.changedAttachmentHomeomorph

#check @Poincare4D.ActualLevelIsotopySlabExtension.changedAttachmentHomeomorph_lower
#print axioms Poincare4D.ActualLevelIsotopySlabExtension.changedAttachmentHomeomorph_lower

#check @Poincare4D.ActualLevelIsotopySlabExtension.changedAttachmentHomeomorph_cell
#print axioms Poincare4D.ActualLevelIsotopySlabExtension.changedAttachmentHomeomorph_cell

#check @Poincare4D.ActualLevelIsotopySlabExtension.changedAttachmentHomeomorph_cell_range_iff
#print axioms Poincare4D.ActualLevelIsotopySlabExtension.changedAttachmentHomeomorph_cell_range_iff

#check @Poincare4D.ActualLevelIsotopySlabExtension.exists_original_morse_sublevel_extension_fixing_ends
#print axioms Poincare4D.ActualLevelIsotopySlabExtension.exists_original_morse_sublevel_extension_fixing_ends

#check @Poincare4D.ActualLevelIsotopySlabExtension.SublevelIsotopyExtension.inverse_upper
#print axioms Poincare4D.ActualLevelIsotopySlabExtension.SublevelIsotopyExtension.inverse_upper
