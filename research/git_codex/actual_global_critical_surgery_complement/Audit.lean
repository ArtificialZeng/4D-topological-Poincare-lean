import OriginalSelectedSurgeryUnion
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`SurgeryOpenRegions, `SurgeryUnionHomeomorph,
    `JointSurgeryUnionHomeomorph, `OriginalSelectedSurgeryUnion]
  let moduleNames := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let moduleName := moduleNames[idx.toNat]!
      if owned.contains moduleName then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy: {n}"
        if ci.isAxiom then throwError "Owned axiom: {n}"
        count := count+1
        counts := counts.insert moduleName (counts.getD moduleName 0+1)
        liftIO <| IO.println s!"AUDIT\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  for moduleName in owned do
    let moduleCount := counts.getD moduleName 0
    if moduleCount == 0 then throwError "No audited declarations in {moduleName}"
    liftIO <| IO.println s!"MODULE\t{moduleName}\t{moduleCount}"
  liftIO <| IO.println s!"COUNT\t{count}"

#check @Poincare4D.ActualGlobalCriticalSurgeryComplement.incomingLocal_eq
#check @Poincare4D.ActualGlobalCriticalSurgeryComplement.outgoingLocal_eq
#check @Poincare4D.ActualGlobalCriticalSurgeryComplement.incoming_overlap_eq
#check @Poincare4D.ActualGlobalCriticalSurgeryComplement.outgoing_overlap_eq
#check @Poincare4D.ActualGlobalCriticalSurgeryComplement.joint_branches_agree
#check @Poincare4D.ActualGlobalCriticalSurgeryComplement.joint_inverse_branches_agree
#check @Poincare4D.ActualGlobalCriticalSurgeryComplement.jointSurgeryUnionHomeomorph
#check @Poincare4D.ActualGlobalCriticalSurgeryComplement.jointSurgeryUnionHomeomorph_exterior_iff
#check @Poincare4D.ActualGlobalCriticalSurgeryComplement.jointSurgeryUnionHomeomorph_local_iff
#check @Poincare4D.ActualGlobalCriticalSurgeryComplement.jointSurgeryUnionHomeomorph_overlap_iff
#check @Poincare4D.ActualGlobalCriticalSurgeryComplement.jointSurgeryUnionHomeomorph_ends
#check @Poincare4D.ActualGlobalCriticalSurgeryComplement.jointSurgeryUnionHomeomorph_symm_ends
#check @Poincare4D.ActualGlobalCriticalSurgeryComplement.exists_original_selected_surgery_union_homeomorph
#print axioms Poincare4D.ActualGlobalCriticalSurgeryComplement.jointSurgeryUnionHomeomorph
#print axioms Poincare4D.ActualGlobalCriticalSurgeryComplement.exists_original_selected_surgery_union_homeomorph
