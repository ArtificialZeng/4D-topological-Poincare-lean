import Audit006
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`ReverseClaspDisk, `ReverseClaspIntersections, `ReverseClaspAssembly, `ReverseClaspNormalCoordinates, `ReverseClaspLocalHomology, `ReverseClaspClassNormalization, `Audit006]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  liftIO do
    for owner in env.header.moduleNames do IO.println s!"LOAD\t{owner}\t{← findOLean owner}"
  for (name, info) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      let owner := env.header.moduleNames[index.toNat]!
      if targets.contains owner then
        if info.isAxiom then throwError "Own axiom {name}"
        if info.isUnsafe || info.isPartial then throwError "Unsafe/partial declaration {name}"
        if (Lean.Compiler.getImplementedBy? env name).isSome then throwError "implemented_by {name}"
        let axioms ← collectAxioms name
        unless axioms.all allowed.contains do throwError "Disallowed axioms for {name}: {axioms}"
        count := count + 1
        liftIO <| IO.println s!"OWNED\t{owner}\t{name}\t{isPrivateName name}\t{name.isInternalDetail}\t{axioms}"
  if count == 0 then throwError "Empty target census"
  liftIO <| IO.println s!"TOTAL\t{count}"
#check Poincare4D.ReverseClasp.reverseDisk_boundary
#check Poincare4D.ReverseClasp.disk_hits_core_iff
#check Poincare4D.ReverseClasp.root_tight_bounds
#check Poincare4D.ReverseClasp.frozen_parallel_homology_sum
#check Poincare4D.ReverseClasp.domain_factorization
#check Poincare4D.ReverseClasp.normalCoordinate_hasFDerivAt
#check Poincare4D.ReverseClasp.normalDerivative_sign
#check Poincare4D.ReverseClasp.actual_normal_local_homology
#check Poincare4D.ReverseClasp.localizedDiskClass_eq_origin
#check Poincare4D.ReverseClasp.meridianAt_homology
#print Poincare4D.ClaspSpanning.ZeroFraming
