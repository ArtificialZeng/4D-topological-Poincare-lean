import IndexTwoDeformation
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  liftIO do
    for m in env.header.moduleNames do IO.println s!"LOAD	{m}	{← findOLean m}"
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for (n, ci) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if #[`IndexTwoModel, `IndexTwoConjugatedFamily, `IndexTwoTorusFamily, `IndexTwoBoundedLift, `IndexTwoDeformation].contains env.header.moduleNames[i.toNat]! then
        if ci.isAxiom then throwError "Own axiom {n}"
        if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial {n}"
        if (Lean.Compiler.getImplementedBy? env n).isSome then throwError "implemented_by {n}"
        let axs ← collectAxioms n
        unless axs.all (allowed.contains ·) do throwError "Disallowed axioms {n}: {axs}"
        liftIO <| IO.println s!"DECL	{env.header.moduleNames[i.toNat]!}	{n}	{n.isInternalDetail}	{isPrivateName n}	{axs.toList}"

#check EdwardsKirbyMultiHandle.exists_original_indexTwo_deformation
#check EdwardsKirbyMultiHandle.originalIndexTwoDeformation_one_central
#check EdwardsKirbyMultiHandle.originalIndexTwoDeformation_sourceBoundary2
#check MultiCoordinateBlock.parametric_alexander_spec
