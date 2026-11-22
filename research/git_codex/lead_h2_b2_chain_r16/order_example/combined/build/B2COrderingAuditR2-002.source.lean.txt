import B2CAdmissibleOrderCounterexample
import Lean

set_option autoImplicit false
open Poincare4D.Section10Skeleton

namespace Poincare4D.B2S

example : ∃ D : BoundaryData productTriadR2,
    AdmissibleInput productTriadR2 D ∧ Nonempty (MorseState D) ∧ ¬ B2S2 D :=
  exists_admissible_not_b2s2_R2

example : Nonempty B2CProductBirthBands := exists_product_birth_bandsR2

example : ¬ (∀ D : BoundaryData productTriadR2, AdmissibleInput productTriadR2 D → B2S2 D) :=
  not_all_admissible_orderableR2

#print axioms exists_admissible_not_b2s2_R2
#print axioms exists_not_b2s2_R2
#print axioms no_clear_window_two_band

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  unless Lean.versionString == "4.35.0" do throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let modules := #[`B2CFirstBirthSupport, `B2CProductInversion, `B2COrderSlabs,
    `B2CAdmissibleOrderCounterexample]
  let mut roots : Array Name := #[]
  for m in modules do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {m}"
    if data.constNames.isEmpty then throwError "No declarations in {m}"
    for n in data.constNames do
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
        throwError "Unexpected declaration owner {n}"
      let some ci := env.find? n | throwError "Unresolved declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration {n}"
    roots := roots ++ data.constNames

  let suppliers := #[
    (`Poincare4D.B2S.B2S2, `B2SStatements),
    (`Poincare4D.B2S.AdmissibleInput, `B2CStatementsR2),
    (`Poincare4D.B2S.exists_native_birth_state_at_clear_point, `B2SNativeBirthState),
    (`Poincare4D.B2S.exists_native_birth_field, `B2SNativeBirthField),
    (`Poincare4D.B2S.exists_native_birth_at_regular_point, `B2SNativeBirthAtRegularPoint)]
  for (n, m) in suppliers do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected supplier owner for {n}"
    roots := roots.push n

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut axioms : Array Name := #[]
  let mut pending := roots
  let mut visited : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless visited.contains n do
      visited := visited.insert n
      let some ci := env.find? n | throwError "Unresolved dependency {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Forbidden dependency {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Unexpected axiom {n}"
        axioms := axioms.push n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for rule in v.rules do
          pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  logInfo m!"B2COrderingAuditR2 passed for {roots.size} roots and {visited.size} declarations. Axioms {axioms}"
