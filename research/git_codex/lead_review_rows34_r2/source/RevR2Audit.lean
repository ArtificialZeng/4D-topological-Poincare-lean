import RevR2Checks
import Lean

/- Independent declaration/axiom audit of the imported frozen package and review checks. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`R34IntersectionDefs, `R34Row3R2, `R34Row4R2,
    `R34R2Sanity, `RevR2Checks]
  let mut roots : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let owned := env.header.moduleData[i]!.constNames
        if owned.isEmpty then throwError "EMPTY_MODULE {m}"
        for n in owned do
          let some ci := env.find? n | throwError "MISSING_CONSTANT {n}"
          if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
              (Lean.Compiler.getImplementedBy? env n).isSome then
            throwError "DISALLOWED_OWNED_DECLARATION {n}"
        liftIO <| IO.println s!"REVIEW_MODULE {m}: {owned.size} owned declarations"
        roots := roots ++ owned
    unless found do throwError "MISSING_MODULE {m}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "UNKNOWN_CLOSURE_CONSTANT {n}"
      if ci.isUnsafe || ci.isPartial then throwError "UNSAFE_OR_PARTIAL {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "FORBIDDEN_AXIOM {n}"
        axioms := axioms.insert n
      pending := pending ++ ci.type.getUsedConstants
      if let some body := ci.value? (allowOpaque := true) then
        pending := pending ++ body.getUsedConstants
      match ci with
      | .inductInfo info => pending := pending ++ info.ctors.toArray
      | .recInfo info =>
        for rule in info.rules do pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  unless axioms.size == 3 do throwError "UNEXPECTED_AXIOM_SET {axioms.toArray}"
  let ns := `Poincare4D.Thm51Rows34.R2
  let targets : Array Name := #[`secondMeridianNullTarget, `lowSpinePi1Target,
    `torusOffTarget, `row3OutputTarget, `torusTransverseOnceTarget,
    `torusCompressionBridgeTarget, `row3AlgebraicDualTarget, `visibleInfiniteBridgeTarget,
    `terminalReductionTarget, `basedContainmentNoLinkingTarget, `theorem41Target,
    `theorem42Target, `theorem43Target, `theorem44Target, `embeddedShadowTarget,
    `cleanCollarTarget, `rootNormalizationTarget, `connectedExteriorNormalizationTarget]
  for short in targets do
    let some (.defnInfo info) := env.find? (ns ++ short) |
      throwError "TARGET_NOT_A_DEFINITION {short}"
    let mut result := info.type
    while result.isForall do result := result.bindingBody!
    unless result.isProp do throwError "TARGET_NOT_PROP_VALUED {short}"
  liftIO <| IO.println s!"REV_R2_AUDIT_PASS roots={roots.size} closure={seen.size} targets={targets.size} axioms={axioms.toArray}"
