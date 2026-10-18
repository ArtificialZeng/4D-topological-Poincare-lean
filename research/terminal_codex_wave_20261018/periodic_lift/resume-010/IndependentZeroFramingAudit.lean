import Audit007
import Lean
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let targets : Array Name := #[`ReverseClaspLocalization, `ReverseClaspTubeHomology, `ReverseClaspZeroFraming, `Audit007]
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
#check Poincare4D.ReverseClasp.other_localization_zero
#check Poincare4D.ReverseClasp.localDiskClass_normalization
#check Poincare4D.ReverseClasp.root_margin
#check Poincare4D.ReverseClasp.localTranslationIso_hom
#check Poincare4D.ReverseClasp.small_translation_square
#check Poincare4D.ReverseClasp.localDiskClass_from_small
#check Poincare4D.ReverseClasp.radialTube_fixed_radius
#check Poincare4D.ReverseClasp.tubeCoordinates_boundary
#check Poincare4D.ReverseClasp.small_punctured_factorization
#check Poincare4D.ReverseClasp.actual_local_contribution
#check Poincare4D.ReverseClasp.frozen_zeroFraming
#print Poincare4D.ClaspSpanning.ZeroFraming
#check (Poincare4D.ReverseClasp.frozen_zeroFraming :
  ∀ (b : Bool) (c : DifferentialGeometry.Topology.integralSingularHomology 1 Circle),
    DifferentialGeometry.Topology.integralSingularHomologyMap 1
      (Poincare4D.ClaspSpanning.parallelInComplement b) c = 0)
