import LocalDeformationComposition
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  liftIO do
    for owner in env.header.moduleNames do IO.println s!"LOAD\t{owner}\t{← findOLean owner}"
  for (name,info) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      let owner := env.header.moduleNames[index.toNat]!
      if owner == `LocalDeformationComposition then
        let impl := (Lean.Compiler.getImplementedBy? env name).isSome
        if info.isAxiom || info.isUnsafe || info.isPartial || impl then
          throwError "Rejected declaration {name}"
        let axioms ← collectAxioms name
        unless axioms.all allowed.contains do throwError "Disallowed axioms {name}: {axioms}"
        count := count + 1
        liftIO <| IO.println s!"OWNED\t{owner}\t{name}\t{isPrivateName name}\t{name.isInternalDetail}\t{info.isAxiom}\t{info.isUnsafe}\t{info.isPartial}\t{impl}\t{axioms}"
  unless count > 0 do throwError "Empty ownership census"
  liftIO <| IO.println s!"TOTAL\t{count}"
#check EdwardsKirbyFiniteComposition.LocalDeformation
#check EdwardsKirbyFiniteComposition.LocalDeformation.trans
#check EdwardsKirbyFiniteComposition.LocalDeformation.transDomain_subset
#check EdwardsKirbyFiniteComposition.LocalDeformation.base_mem_transDomain
#check EdwardsKirbyFiniteComposition.LocalDeformation.trans_value
#check EdwardsKirbyFiniteComposition.LocalDeformation.trans_preserves
#check EdwardsKirbyFiniteComposition.LocalDeformation.trans_preserves_relation
#check EdwardsKirbyFiniteComposition.LocalDeformation.controlled_trans
#check EdwardsKirbyFiniteComposition.exists_finite_controlled_composition
#check EdwardsKirbyFiniteComposition.realExpansion
#check EdwardsKirbyFiniteComposition.two_expansions_move_one
