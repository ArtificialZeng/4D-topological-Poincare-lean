import PushOffConjugation
import Lean
set_option maxRecDepth 10000
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`PushOffConjugation]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in targets do
  unless env.header.moduleNames.contains m do throwError "Missing owned module {m}"
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 let mut stored : Array Name := #[]
 let mut indexed : Array Name := #[]
 for idx in [:env.header.moduleNames.size] do
  if env.header.moduleNames[idx]! == `PushOffConjugation then
   for ci in env.header.moduleData[idx]!.constants do
    let n := ci.name
    stored := stored.push n
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected safety {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Rejected axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
 for (n, _) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   if env.header.moduleNames[i.toNat]! == `PushOffConjugation then
    indexed := indexed.push n
 unless stored.size == indexed.size && stored.all indexed.contains do
  throwError "Native declaration coverage mismatch"
 liftIO <| IO.println s!"COVERAGE\t{stored.size}\t{indexed.size}"
#check PushOffConjugation.conjugate
#check PushOffConjugation.conjugate_apply
#check PushOffConjugation.conjugate_zero
#check PushOffConjugation.conjugate_starts_at_id
#check PushOffConjugation.conjugate_isOpenEmbedding_slice
#check PushOffConjugation.conjugate_bijective_slice
#check PushOffConjugation.range_conjugate_one
#check PushOffConjugation.conjugate_avoids_original
#check PushOffConjugation.conjugate_companion_avoids_original
#check PushOffConjugation.calibration_translation
#print axioms PushOffConjugation.conjugate
#print axioms PushOffConjugation.conjugate_avoids_original
#print axioms PushOffConjugation.conjugate_companion_avoids_original
#print axioms PushOffConjugation.calibration_translation
