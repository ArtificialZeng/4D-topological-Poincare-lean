import B2CReversedUnpairedMinimum
import B2CSeedSupportAtPhysicalEnd

set_option autoImplicit false
open Lean Elab Command

private def hasUnsafeRecComponent : Name → Bool
  | .anonymous => false
  | .str pre part => part == "_unsafe_rec" || hasUnsafeRecComponent pre
  | .num pre _ => hasUnsafeRecComponent pre

run_cmd do
  let env ← getEnv
  let modules := #[
    `B2CBandedPhysicalSeedHeight, `B2CHalfBirthAdmissible, `B2CHalfBirthAffine,
    `B2CHalfBirthBounds, `B2CHalfBirthBox, `B2CHalfBirthChart, `B2CHalfBirthCritical,
    `B2CHalfBirthDeriv, `B2CHalfBirthHeight, `B2CHalfBirthLine, `B2CHalfBirthPi1,
    `B2CHalfBirthRead, `B2CLocalDescentAtEnds, `B2CLocalDescentRate,
    `B2CReversedUnpairedMinimum, `B2CSeedSupportAtPhysicalEnd, `B2CUnpairedMinimum]
  for m in modules do
    let some idx := env.getModuleIdx? m | throwError "Missing local module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing local module data {m}"
    if data.constNames.isEmpty then throwError "Empty local module {m}"
    for n in data.constNames do
      let some ci := env.find? n | throwError "Unresolved local declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || hasUnsafeRecComponent n ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden local declaration {n}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let roots := #[
    `Poincare4D.B2S.HalfBirth.admissible_does_not_mark_physical_end,
    `Poincare4D.B2S.HalfBirth.not_supported_zero_one_isolation,
    `Poincare4D.B2S.HalfBirth.not_prepared_zero_one_supply,
    `Poincare4D.B2S.HalfBirth.exists_signed_count_obstruction,
    `Poincare4D.B2S.HalfBirth.unpaired_example_has_leaf_output,
    `Poincare4D.B2S.HalfBirth.reversed_unpaired_minimum_obstructs_low_supplies,
    `Poincare4D.B2S.HalfBirth.exists_seed_without_interior_working_support]
  for n in roots do
    let axioms ← collectAxioms n
    unless axioms.all allowed.contains do throwError "Unexpected axioms for {n}: {axioms}"
  logInfo m!"Audited {modules.size} local modules and {roots.size} roots"
