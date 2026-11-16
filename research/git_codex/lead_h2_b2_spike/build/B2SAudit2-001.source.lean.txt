import B2SBirth
import B2SDiskAssembly
import B2SWorkerTargets2
import Lean
set_option autoImplicit false

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`B2SBirthSlopeX,`B2SBirthSlopeT,`B2SBirthProduct,
    `B2SBirthProductDeriv,`B2SBirthNoCrit,`B2SBirthChart,`B2SBirth,
    `B2SDiskCenters,`B2SDiskReparam,`B2SDiskAssembly,`B2SWorkerTargets2]
  for m in env.header.moduleNames do
    if m == `B2SBirthAnnulus || m == `B2SInventoryAudit then
      throwError "B2S_EXCLUDED_MODULE_IMPORTED {m}"
  let mut owned : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let ns := env.header.moduleData[i]!.constNames
        if ns.isEmpty then throwError "B2S_EMPTY_MODULE {m}"
        owned := owned ++ ns
    unless found do throwError "B2S_MISSING_MODULE {m}"
  let rec codomain : Expr → Expr
    | .forallE _ _ b _ => codomain b
    | e => e
  for n in #[`W2TransitionDerivativeBound,`W2AxialProfile,`W2TransverseProfile,
      `W2SmallProductSupport,`W2GlobalBaselineBijective,`W2UniformDiagonalGap,
      `EuclideanNormalFillingInput,`FiniteSourceShiftInput] do
    let full := `Poincare4D.B2S ++ n
    match env.find? full with
    | some (.defnInfo ci) =>
      unless (codomain ci.type).isProp do throwError "B2S_NOT_PROP_VALUED {full}"
    | _ => throwError "B2S_NOT_FROZEN_DEFINITION {full}"
  for n in owned do
    let some ci := env.find? n | throwError "B2S_UNKNOWN_OWNED {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "B2S_DISALLOWED_OWNED {n}"
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let dangling := `Poincare4D.ActualMarkedTubeRadiusTransport.radialTransportLaws
  let affected := `Poincare4D.ActualRelativeCancellationAssemblyProof.relativeCancellationAssemblyTarget_holds
  let workers : Array Name := #[`Poincare4D.B2S.WFlatCutoff,
    `Poincare4D.B2S.WBirthNondegenerate,`Poincare4D.B2S.WBirthOrbit,
    `Poincare4D.B2S.WFiniteRadialGap,`Poincare4D.B2S.WChangesTrans]
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      if workers.contains n then throwError "B2S_UNEXPECTED_ACTIVE_WORKER_DEPENDENCY {n}"
      if n == dangling || n == affected then throwError "B2S_AFFECTED_DEPENDENCY {n}"
      let some ci := env.find? n | throwError "B2S_UNKNOWN_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then throwError "B2S_UNSAFE_PARTIAL_IN_CLOSURE {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "B2S_NONSTANDARD_AXIOM {n}"
        axioms := axioms.push n
      pending := pending ++ ci.type.getUsedConstants
      if let some v := ci.value? (allowOpaque := true) then pending := pending ++ v.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v => for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
      | _ => pure ()
  logInfo m!"B2S_AUDIT2_ALL_OWNED_PASS MODULES {modules.size} OWNED {owned.size} CLOSURE {seen.size} AXIOMS {axioms}"
  logInfo "B2S_AUDIT2_TAINT_AND_WORKER_EXCLUSION_PASS; FULL_B2S4_OPEN; ORIGINAL THEOREM INCOMPLETE"
