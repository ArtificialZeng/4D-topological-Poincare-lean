import PuncturedRadialStemFamily
import PuncturedRegularRayFamily
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`PuncturedRadialStemFamily, `PuncturedRegularRayFamily]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 for target in targets do
  let mut stored : Array Name := #[]
  let mut indexed : Array Name := #[]
  for idx in [:env.header.moduleNames.size] do
   if env.header.moduleNames[idx]! == target then
    for ci in env.header.moduleData[idx]!.constants do
     let n := ci.name
     stored := stored.push n
     if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Rejected safety {n}"
     let axs ← collectAxioms n
     unless axs.all allowed.contains do throwError "Rejected axioms {n}: {axs}"
     liftIO <| IO.println s!"DECL\t{target}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{ci.isAxiom}\t{ci.isUnsafe}\t{ci.isPartial}\t{axs.toList}"
  for (n, _) in env.constants.toList do
   if let some i := env.getModuleIdxFor? n then
    if env.header.moduleNames[i.toNat]! == target then
     indexed := indexed.push n
  unless stored.size == indexed.size && stored.all indexed.contains do
   throwError "Native declaration coverage mismatch {target}"
  liftIO <| IO.println s!"COVERAGE\t{target}\t{stored.size}\t{indexed.size}"
#check PuncturedRadialStemFamily.stem
#check PuncturedRadialStemFamily.isClosed_stem
#check PuncturedRadialStemFamily.disjoint_stems
#check PuncturedRadialStemFamily.locallyFinite_stems
#check PuncturedRadialStemFamily.exists_controlled_corridors
#check PuncturedRadialStemFamily.infinite_calibration
#check PuncturedRegularRayFamily.exists_regular_ray_family
#check PuncturedRegularRayFamily.exists_anchored_family
#check PuncturedRegularRayFamily.infinite_calibration
#print axioms PuncturedRadialStemFamily.exists_controlled_corridors
#print axioms PuncturedRadialStemFamily.infinite_calibration
#print axioms PuncturedRegularRayFamily.exists_regular_ray_family
#print axioms PuncturedRegularRayFamily.exists_anchored_family
#print axioms PuncturedRegularRayFamily.infinite_calibration
