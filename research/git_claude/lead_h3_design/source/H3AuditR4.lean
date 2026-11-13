import H3SanityR4
import Lean

/-! Throwing audit of every owned declaration and complete constant closure.
Unknown constants and nonstandard axioms throw. Implementation metadata is banned
for owned declarations; standard imported constructor codegen is not proof evidence.
Open design leaves remain definitions. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.H3
  for n in #[`excisionR4, `h3b_of_jointR4, `h3_assemblyR4,
      `h3StatementR4_of_subtargets, `no_B0_threeR4, `no_B0_towerR4,
      `B0_tower_countR4, `formula0_uniqueR4, `port_removed_zeroR4,
      `joint_evenR4, `joint_signR4, `full_endpointR4,
      `plus_source_full_endpointR4, `final_deltaR4,
      `SanityR4.review_model_rejectedR4, `SanityR4.identity_supportR4,
      `SanityR4.even_identity_signR4, `SanityR4.odd_identity_signR4,
      `SanityR4.two_formulas_rejectedR4, `SanityR4.two_tricks_rejectedR4,
      `SanityR4.zeroFlow_rejectedR4, `SanityR4.two_returns_same_towerR4,
      `SanityR4.oneMove_trivialR4] do
    match env.find? (ns ++ n) with
    | some (.thmInfo _) => pure ()
    | _ => throwError "Missing compiled theorem: {n}"
  liftIO <| IO.println "R4_COMPILED_CHECKS_PRESENT PASS"
  for n in #[`H3aTargetR4, `H3cTargetR4, `H3dTargetR4, `H3TargetAtR4, `H3StatementR4,
      `FinalPairingR4] do
    match env.find? (ns ++ n) with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Open leaf is not a definition: {n}"
  let uses (a b : Name) : CommandElabM Bool := do
    let some ci := env.find? a | throwError "Missing constant {a}"
    let used := ci.type.getUsedConstants ++
      (match ci.value? (allowOpaque := true) with | some v => v.getUsedConstants | none => #[])
    return used.contains b
  for (a,b) in #[(ns ++ `JointExportR4.mk, ns ++ `CellularExportR3.Identified),
      (ns ++ `JointExportR4.mk, ns ++ `relativeComplexR4),
      (ns ++ `JointExportR4.mk, ns ++ `ConnectingR4),
      (ns ++ `CellularExportR4.mk, ns ++ `PairCompatibilityR4),
      (ns ++ `CellularExportR4.mk, ns ++ `IncidenceSupportR4),
      (ns ++ `OneMoveActionR4.mk, ns ++ `MinusReturned.chosen),
      (ns ++ `OneMoveActionR4.mk, ns ++ `firstHalf),
      (ns ++ `OneMoveActionR4.mk, ns ++ `secondHalf),
      (ns ++ `FinalBeltDataR4.mk, ns ++ `AlongFlow),
      (ns ++ `H3StatementR4, ns ++ `JointExportR4)] do
    unless ← uses a b do throwError "R4 shape pin failed: {a} -> {b}"
  for b in #[ns ++ `AlongFlow, ns ++ `OneMoveActionR3] do
    if ← uses (ns ++ `OneMoveActionR4.mk) b then
      throwError "Deleted transport reintroduced: {b}"
  for a in #[ns ++ `PairCompatibilityR4.mk, ns ++ `CellularExportR4.mk] do
    for b in #[`Function.Bijective, ns ++ `CellularExportR3.Excision] do
      if ← uses a b then throwError "Excision assumed as a field: {a}"
  if (env.getProjectionFnInfo? (ns ++ `OneMoveActionR4.plus_transport)).isSome then
    throwError "Deleted plus_transport field found"
  liftIO <| IO.println "R4_SHAPE_AND_SEPARATION PASS"
  let ownedModules : Array Name := #[`H3Target,`H3Assembly,`H3Sanity,`H3TargetR2,`H3AssemblyR2,`H3SanityR2,
      `H3TargetR3,`H3AssemblyR3,`H3SanityR3,`H3TargetR4,`H3AssemblyR4,`H3SanityR4]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut roots : Array Name := #[]
  let mut counts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => env.mainModule
    if ownedModules.contains m || m == env.mainModule then
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Owned declaration rejected: {n}"
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Owned axioms rejected: {n}: {axs}"
      roots := roots.push n
      counts := counts.insert m (counts.getD m 0 + 1)
  for m in ownedModules do
    if counts.getD m 0 == 0 then throwError "Missing owned module: {m}"
    liftIO <| IO.println s!"MODULE {m} {counts.getD m 0}"
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  for root in roots do
    let mut pending := [root]
    while !pending.isEmpty do
      let name := pending.head!
      pending := pending.tail!
      let some ci := env.find? name | throwError "Unknown constant in closure of {root}: {name}"
      unless seen.contains name do
        seen := seen.insert name
        pending := ci.type.getUsedConstants.toList ++ pending
        if let some value := ci.value? (allowOpaque := true) then
          pending := value.getUsedConstants.toList ++ pending
        match ci with
        | .inductInfo v => pending := v.all ++ v.ctors ++ pending
        | .ctorInfo v => pending := v.induct :: pending
        | .recInfo v =>
          pending := v.all ++ pending
          for rule in v.rules do
            pending := rule.ctor :: (rule.rhs.getUsedConstants.toList ++ pending)
        | .axiomInfo _ =>
          unless allowed.contains name do throwError "Nonstandard closure axiom: {name}"
          axioms := axioms.insert name
        | _ => pure ()
  liftIO <| IO.println s!"CLOSURE_CONSTANTS {seen.size}; ROOTS {roots.size}; AXIOMS {axioms.toArray}"
  liftIO <| IO.println "ALL_OWNED_SAFE_STD3_KNOWN_CLOSURE PASS"


#print axioms Poincare4D.H3.excisionR4
#print axioms Poincare4D.H3.h3_assemblyR4
#print axioms Poincare4D.H3.final_deltaR4
#print axioms Poincare4D.H3.SanityR4.review_model_rejectedR4
#print axioms Poincare4D.H3.SanityR4.oneMove_trivialR4
