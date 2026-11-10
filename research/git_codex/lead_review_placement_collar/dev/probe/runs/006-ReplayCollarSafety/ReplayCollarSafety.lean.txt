import CollarEndpoint
import Lean

/-! Throwing audit for every declaration of the three mathematical modules.
This command-only module certifies neither geometry nor any producer existence. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`CollarEndpointTarget, `CommonQuotientTarget, `CollarEndpoint]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut owned : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let ns := env.header.moduleData[i]!.constNames
        if ns.isEmpty then throwError "Empty owned module {m}"
        owned := owned ++ ns
    unless found do throwError "Missing owned module {m}"
  if owned.isEmpty then throwError "Vacuous owned audit"
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom then throwError "Owned axiom {n}"
    if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Unsafe/partial/implementedBy constant {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Nonstandard axioms for {n}: {axs}"
  let ns := `Poincare4D.CollarEndpoint
  for (short, module) in #[
      (`RelativeCollarNormalization, `CollarEndpointTarget),
      (`WindowAdmissible, `CollarEndpointTarget),
      (`ShrunkRelativeCollarNormalization, `CollarEndpointTarget),
      (`normalizationStatement, `CollarEndpointTarget),
      (`commonQuotientProducer, `CommonQuotientTarget),
      (`commonQuotientConsumerStatement, `CommonQuotientTarget)] do
    let n := ns ++ short
    match env.find? n with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Target/obligation must remain a definition {n}"
    let some idx := env.getModuleIdxFor? n | throwError "Missing target module {n}"
    unless env.header.moduleNames[idx.toNat]! == module do throwError "Wrong target module {n}"
  for short in #[`normalizeByExtension, `normalization_iff, `restrictToWindow,
      `normalizeOnWindow, `window_normalization_iff, `full_extension_on_window,
      `compactCollarInWindow, `window_compact_equation, `chooseAlignedApproximants,
      `ofAlignedApproximants, `ofCommonQuotient, `commonQuotientConsumerStatement_holds,
      `ofCommonQuotient_formula] do
    let n := ns ++ short
    unless owned.contains n do throwError "Proof/constructor not owned {n}"
    let some ci := env.find? n | throwError "Missing proved name {n}"
    match ci with
    | .defnInfo _ | .thmInfo _ => pure ()
    | _ => throwError "Expected safe definition/theorem {n}"
    let some idx := env.getModuleIdxFor? n | throwError "Missing proof module {n}"
    unless env.header.moduleNames[idx.toNat]! == `CollarEndpoint do throwError "Wrong proof module {n}"
    logInfo m!"PROVED_CONDITIONAL {n}\n{ci.type}"
  -- Follow owned private proof helpers as well as direct references.
  for (short, supplier) in #[
      (`normalization_iff, ns ++ `normalizeByExtension),
      (`window_normalization_iff, ns ++ `normalizeOnWindow),
      (`chooseAlignedApproximants, ns ++ `CommonQuotientInput.alpha_relative),
      (`chooseAlignedApproximants, ns ++ `CommonQuotientInput.beta_relative),
      (`ofAlignedApproximants, ns ++ `AlignedApproximants.a),
      (`ofAlignedApproximants, ns ++ `AlignedApproximants.b),
      (`ofAlignedApproximants, ns ++ `CommonQuotientInput.collar_eq),
      (`ofCommonQuotient, ns ++ `chooseAlignedApproximants),
      (`ofCommonQuotient, ns ++ `ofAlignedApproximants),
      (`commonQuotientConsumerStatement_holds, ns ++ `ofCommonQuotient)] do
    let n := ns ++ short
    let mut pending : Array Name := #[n]
    let mut seen : Array Name := #[]
    let mut found := false
    while !pending.isEmpty && !found do
      let c := pending.back!
      pending := pending.pop
      unless seen.contains c do
        seen := seen.push c
        let body ← match env.find? c with
          | some (.defnInfo v) => pure v.value
          | some (.thmInfo v) => pure v.value
          | _ => throwError "Missing body {c}"
        for d in body.getUsedConstants do
          if d == supplier then found := true
          if owned.contains d && !seen.contains d then
            match env.find? d with
            | some (.defnInfo _) | some (.thmInfo _) => pending := pending.push d
            | _ => pure ()
    unless found do throwError "Missing owned-closure supplier use {n}: {supplier}"
  for n in #[ns ++ `CommonQuotientInput.qα, ns ++ `CommonQuotientInput.qβ,
      ns ++ `CommonQuotientInput.collar_eq, ns ++ `CommonQuotientInput.alpha_relative,
      ns ++ `CommonQuotientInput.beta_relative] do
    let some ci := env.find? n | throwError "Missing common-Y field {n}"
    logInfo m!"COMMON_Y_FIELD {n}\n{ci.type}"
  for (n, m) in #[
      (`Poincare4D.ThreadingContract.OpenHandle, `ThreadingChartTarget),
      (`Poincare4D.ThreadingContract.OpenCassonPlacement, `ThreadingChartTarget),
      (`Poincare4D.ThreadingContract.RelativeOpenStandard, `ThreadingChartTarget)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing upstream {n}"
    unless env.header.moduleNames[idx.toNat]! == m do throwError "Rebound upstream {n}"
  liftIO <| IO.println s!"ALL_OWNED_COUNT {owned.size}"
  liftIO <| IO.println "COLLAR_ENDPOINT_SAFE_STD3_PASS"
  liftIO <| IO.println "ELEMENTARY_CONDITIONAL_CONSUMERS_ONLY; GEOMETRIC_PRODUCERS_OPEN; ORIGINAL_THEOREM_INCOMPLETE"

#print axioms Poincare4D.CollarEndpoint.normalizeByExtension
#print axioms Poincare4D.CollarEndpoint.normalization_iff
#print axioms Poincare4D.CollarEndpoint.ofCommonQuotient
