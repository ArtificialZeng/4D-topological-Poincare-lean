import ActualNativeIndexReversal
import Lean

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let own : Array Name := #[`FiniteDimensionalIndexReversal,`ActualNativeIndexReversal]
  let inherited : Array Name := #[`DifferentialGeometry.Topology.Morse.Rearrangement.NegDual]
  let moduleNames := env.header.moduleNames
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut ownCount := 0
  let mut inheritedCount := 0
  let mut seen : Array Name := #[]
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      let m := moduleNames[idx.toNat]!
      if own.contains m || inherited.contains m then
        let axs ←collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
        if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Unsafe/partial/implementedBy {n}"
        if ci.isAxiom then throwError "Mathematical axiom {n}"
        if own.contains m then ownCount := ownCount+1
        else inheritedCount := inheritedCount+1
        unless seen.contains m do seen := seen.push m
        liftIO <| IO.println s!"AUDIT\t{m}\t{n}\t{isPrivateName n}\t{n.isInternalDetail}\t{axs}"
  unless (own++inherited).all seen.contains do throwError "Missing expected module"
  if ownCount < 3 || inheritedCount < 20 then throwError "Unexpected declaration count"
  liftIO <| IO.println s!"OWN_COUNT\t{ownCount}"
  liftIO <| IO.println s!"INHERITED_COUNT\t{inheritedCount}"

#check @Poincare4D.ActualMorseIndexReversal.morseIndex_neg_add_finrank
#check @Poincare4D.ActualMorseIndexReversal.actual_native_index_neg_add
#check @Poincare4D.ActualMorseIndexReversal.actual_native_index_reversal
#print axioms Poincare4D.ActualMorseIndexReversal.morseIndex_neg_add_finrank
#print axioms Poincare4D.ActualMorseIndexReversal.actual_native_index_neg_add
#print axioms Poincare4D.ActualMorseIndexReversal.actual_native_index_reversal
