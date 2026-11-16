import PCEGlue
import PCEInterpolation
import Lean

/- Throwing audit over all declarations, including private/generated constants,
   supplied by the twelve owned proof modules and their transitive closure. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`PCEContinuous, `PCEHalfSpaceID, `PCEBlockBoundary,
    `PCEHalfCoordinates, `PCEManifoldID, `PCEWindowGeometry, `PCEMain, `PCEInterpolation,
    `PCEPieces, `PCEAgree, `PCEPeriodic, `PCEGlue]
  let mut owned : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let names := env.header.moduleData[i]!.constNames
        if names.isEmpty then throwError "Empty owned module {m}"
        owned := owned ++ names
    unless found do throwError "Missing owned module {m}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut theorems : Nat := 0
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Disallowed owned declaration {n}"
    if ci.isTheorem then theorems := theorems + 1
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  let mut libraryOverrides : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Missing closure constant {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial closure constant {n}"
      if (Lean.Compiler.getImplementedBy? env n).isSome then
        libraryOverrides := libraryOverrides.push n
      if ci.isAxiom then
        unless allowed.contains n do throwError "Nonstandard closure axiom {n}"
        axioms := axioms.push n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
      | _ => pure ()
  unless axioms.size == 3 do throwError "Expected three standard axioms, found {axioms}"
  logInfo m!"PCE_AUDIT2_PASS modules={modules.size} owned={owned.size} theorems={theorems} closure={seen.size} axioms={axioms} libraryImplementationOverrides={libraryOverrides}"

#print axioms Poincare4D.ParentCollarLead.PCE.embProduced_of_inj_of_continuous

#print axioms Poincare4D.ParentCollarLead.PCE.continuousProduced_holds
#print axioms Poincare4D.ParentCollarLead.PCE.embProduced_of_inj
#check Poincare4D.ParentCollarLead.PCE.continuousProduced_holds
#check Poincare4D.ParentCollarLead.PCE.embProduced_of_inj
