import OriginalSelectedLiteralDiffeomorph
import Lean

set_option pp.deepTerms true
set_option pp.maxSteps 100000

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`CanonicalLiteralOpens, `CanonicalLiteralDiffeomorph,
    `OriginalSelectedLiteralDiffeomorph]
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

#check @Poincare4D.ActualSmoothLiteralCriticalComplement.incomingLiteralOpen
#check @Poincare4D.ActualSmoothLiteralCriticalComplement.outgoingLiteralOpen
#check @Poincare4D.ActualSmoothLiteralCriticalComplement.actualLocalForward_ambient_smooth
#check @Poincare4D.ActualSmoothLiteralCriticalComplement.actualLocalBackward_ambient_smooth
#check @Poincare4D.ActualSmoothLiteralCriticalComplement.canonicalActualLocalHomeomorph_smooth
#check @Poincare4D.ActualSmoothLiteralCriticalComplement.canonicalActualLocalHomeomorph_symm_smooth
#check @Poincare4D.ActualSmoothLiteralCriticalComplement.canonicalIncomingLiteralOpen_isManifold
#check @Poincare4D.ActualSmoothLiteralCriticalComplement.canonicalOutgoingLiteralOpen_isManifold
#check @Poincare4D.ActualSmoothLiteralCriticalComplement.canonicalLiteralHomeomorph_ambient_smooth
#check @Poincare4D.ActualSmoothLiteralCriticalComplement.canonicalLiteralHomeomorph_symm_ambient_smooth
#check @Poincare4D.ActualSmoothLiteralCriticalComplement.canonicalLiteralHomeomorph_smooth
#check @Poincare4D.ActualSmoothLiteralCriticalComplement.canonicalLiteralHomeomorph_symm_smooth
#check @Poincare4D.ActualSmoothLiteralCriticalComplement.canonicalLiteralDiffeomorph
#check @Poincare4D.ActualSmoothLiteralCriticalComplement.canonicalLiteralDiffeomorph_toEquiv
#check @Poincare4D.ActualSmoothLiteralCriticalComplement.exists_original_selected_literal_tube_complement_diffeomorph
#print axioms Poincare4D.ActualSmoothLiteralCriticalComplement.canonicalLiteralDiffeomorph
#print axioms Poincare4D.ActualSmoothLiteralCriticalComplement.exists_original_selected_literal_tube_complement_diffeomorph
