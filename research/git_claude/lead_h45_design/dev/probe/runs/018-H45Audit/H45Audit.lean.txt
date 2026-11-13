import H45Sanity
import Lean

/-! Throwing gate over every declaration in this scope and its transitive
constant closure. It certifies safe conditional design, not geometric existence. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.H45
  let targets : Array Name := #[`threadingTarget, `suppliedThreadingTarget,
    `returnTarget, `requestTarget, `H4aTarget, `H4bTarget, `H4TargetAt,
    `H5BTarget, `H5XTarget, `H5TargetAt, `H4Statement, `H5Statement, `H45Statement]
  for short in targets do
    let n := ns ++ short
    match env.find? n with
    | some (.defnInfo _) => pure ()
    | _ => throwError "OPEN target missing or not a definition: {n}"
    let some idx := env.getModuleIdxFor? n | throwError "No target module: {n}"
    unless env.header.moduleNames[idx.toNat]! == `H45Target do
      throwError "Wrong target origin: {n}"
  let checks : Array Name := #[`threading_of_supplied, `compact_in_tower,
    `requestTarget_of, `h4_assembly, `H4Output.portH4, `H4Output.portRequest,
    `H4Output.minus_same_tower, `h5_assembly, `formula_eq_motionOf,
    `toPort_movedDescending, `toPort_movedAscending, `toPort_removed, `toPort_added,
    `H5Output.portH5, `RemovesPair.comp, `two_tricks_rejected,
    `legacy_point_on_track, `h4Statement_of_subtargets, `h45_of_h4_h5, `chain_h3_h45,
    `Sanity.h4_trivial, `Sanity.h5_trivial, `Sanity.h5_trivial_oneMove,
    `Sanity.twoTricksOnePair_rejected, `Sanity.legacy_support_rejected]
  for short in checks do
    match env.find? (ns ++ short) with
    | some (.thmInfo _) => pure ()
    | _ => throwError "Required compiled theorem missing: {short}"
  let uses (a b : Name) : CommandElabM Bool := do
    let some ci := env.find? a | throwError "Missing pin constant: {a}"
    let used := ci.type.getUsedConstants ++
      (match ci.value? (allowOpaque := true) with | some v => v.getUsedConstants | none => #[])
    return used.contains b
  for (a,b) in #[
      (ns ++ `Threaded.input, `Poincare4D.H2R5PortBridge.PlacementInput),
      (ns ++ `Threaded.standard, ns ++ `placementOf),
      (ns ++ `Threaded.chosen, `Poincare4D.ThreadingContract.chosenHandleOfRelative),
      (ns ++ `Produced, ns ++ `Threaded.chosen),
      (ns ++ `H4Output.Bproduced, ns ++ `Produced),
      (ns ++ `H4Output.Mproduced, ns ++ `Produced),
      (ns ++ `H4Output.Xproduced, ns ++ `Produced),
      (ns ++ `BSupport, `Poincare4D.H3.BsupportR2),
      (ns ++ `BSide.support, ns ++ `BSupport),
      (ns ++ `BSide.half_casson, `Poincare4D.H3.firstHalf),
      (ns ++ `BSide.half_whitney, `Poincare4D.H3.secondHalf),
      (ns ++ `XSide.delta, ns ++ `movedD),
      (ns ++ `XSide.delta, ns ++ `movedA)] do
    unless ← uses a b do throwError "Shape/provenance pin failed: {a} -> {b}"
  if ← uses (ns ++ `BSupport) (ns ++ `bRegion) then
    throwError "Lead support was widened to the own-region diagnostic"
  liftIO <| IO.println "OPEN_TARGETS_AND_PROVENANCE_PINS PASS"
  let modules : Array Name := #[`H45Target, `H45Assembly, `H45Sanity]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut roots : Array Name := #[]
  let mut counts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => env.mainModule
    if modules.contains m || m == env.mainModule then
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Rejected owned declaration: {n}"
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Rejected owned axioms: {n}: {axs}"
      roots := roots.push n
      counts := counts.insert m (counts.getD m 0 + 1)
  for m in modules do
    if counts.getD m 0 == 0 then throwError "Missing or empty owned module: {m}"
    liftIO <| IO.println s!"MODULE {m} {counts.getD m 0}"
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  for root in roots do
    let mut pending := [root]
    while !pending.isEmpty do
      let name := pending.head!
      pending := pending.tail!
      let some ci := env.find? name | throwError "Unknown closure constant from {root}: {name}"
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

#print axioms Poincare4D.H45.h4_assembly
#print axioms Poincare4D.H45.chain_h3_h45
#print axioms Poincare4D.H45.Sanity.twoTricksOnePair_rejected
