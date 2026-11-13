import CylSHomeo
import Lean

noncomputable section
set_option autoImplicit false
open Poincare4D.Thm51Rows34

example : CylinderSphere ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  cylinderSphereHomeomorph

example (p : CylinderSphere) :
    (cylinderSphereHomeomorph p : EuclideanSpace ℝ (Fin 3)) =
      ‖CylSv p‖⁻¹ • CylSv p := cylinderSphereHomeomorph_apply p

example (p : CylinderSphere) :
    CylSv p = WithLp.toLp 2
      ![(p.val.1 : ℂ).re, (p.val.1 : ℂ).im, (p.val.2 : ℝ) - 1/2] := rfl

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`CylSGauge, `CylSMaps, `CylSHomeo]
  let mut owned : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let names := env.header.moduleData[i]!.constNames
        if names.isEmpty then throwError "EMPTY_OWNED_MODULE {m}"
        owned := owned ++ names
    unless found do throwError "MISSING_OWNED_MODULE {m}"
  let mut localOwned : Array Name := #[]
  for (n,_) in env.constants.toList do
    if (env.getModuleIdxFor? n).isNone then
      localOwned := localOwned.push n
  owned := owned ++ localOwned
  logInfo m!"CURRENT_AUDIT_OWNED {localOwned.size}"
  for n in owned do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED_CONSTANT {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "DISALLOWED_OWNED_CONSTANT {n}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let walk (roots : Array Name) : CommandElabM (Nat × Array Name) := do
    let mut pending := roots
    let mut seen : Std.HashSet Name := {}
    let mut axioms : Array Name := #[]
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      unless seen.contains n do
        seen := seen.insert n
        let some ci := env.find? n | throwError "UNKNOWN_CONSTANT_IN_CLOSURE {n}"
        if ci.isUnsafe || ci.isPartial then
          throwError "UNSAFE_PARTIAL_IN_CLOSURE {n}"
        if ci.isAxiom then
          unless allowed.contains n do throwError "NONSTANDARD_AXIOM {n}"
          axioms := axioms.push n
        pending := pending ++ ci.type.getUsedConstants
        if let some value := ci.value? (allowOpaque := true) then
          pending := pending ++ value.getUsedConstants
        match ci with
        | .inductInfo v => pending := pending ++ v.ctors.toArray
        | .recInfo v =>
          for rule in v.rules do pending := pending ++ rule.rhs.getUsedConstants
        | _ => pure ()
    return (seen.size,axioms)
  let ns := `Poincare4D.Thm51Rows34
  for short in #[`cylinderSphereHomeomorph, `cylinderSphereHomeomorph_apply] do
    let root := ns ++ short
    unless owned.contains root do throwError "UNOWNED_ROOT {root}"
    let (count,axioms) ← walk #[root]
    unless axioms.size == 3 do throwError "ROOT_STD3_MISMATCH {root}: {axioms}"
    logInfo m!"ROOT_CLOSURE_PASS {root} CONSTANTS {count} AXIOMS {axioms}"
  let (count,axioms) ← walk owned
  unless axioms.size == 3 do throwError "OWNED_STD3_MISMATCH {axioms}"
  logInfo m!"ALL_OWNED_SAFE_STD3_PASS OWNED {owned.size} CLOSURE {count} AXIOMS {axioms}"
  logInfo "CYLINDER_SPHERE_EXACT_TYPES_PASS; HELPER_A8_ONLY; ORIGINAL_POINCARE_INCOMPLETE"
