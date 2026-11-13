import TriadR5SideObstruction
import Lean

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`TriadR5SideObstruction]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let fields : Array Name := #[`lower, `upper, `side, `initialSide, `middleSide,
    `twoInclusion, `threeInclusion, `two_side, `three_side, `height, `cut,
    `cut_lt_one, `upper_height, `initial, `transport, `transport_start,
    `transport_end, `side_fixed, `side_product, `side_upper]
  unless getStructureFields env
      `Poincare4D.TriadContractR5.Obstruction.SideCutTransport == fields do
    throwError "Diagnostic field inventory changed"
  let conclusions : Array Name := #[
    `Poincare4D.TriadContractR5.Obstruction.SideCutTransport.side_below_cut,
    `Poincare4D.TriadContractR5.Obstruction.SideCutTransport.upper_endpoint,
    `Poincare4D.TriadContractR5.Obstruction.SideCutTransport.side_empty,
    `Poincare4D.TriadContractR5.Obstruction.SideCutTransport.not_nonempty,
    `Poincare4D.TriadContractR5.Obstruction.product_compression_not_side_fixed]
  for n in conclusions do
    match env.find? n with
    | some (.thmInfo _) => pure ()
    | _ => throwError "Missing obstruction theorem: {n}"
  liftTermElabM do
    let expected ← Term.elabTerm (← `(∀ {A B X : Type}
      [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
      (D : Poincare4D.TriadContractR5.Obstruction.SideCutTransport A B X),
      D.side = ∅)) none
    let ci ← getConstInfo
      `Poincare4D.TriadContractR5.Obstruction.SideCutTransport.side_empty
    unless ← Meta.isDefEq ci.type expected do
      throwError "Side-empty conclusion type changed"
  let mut roots : Array Name := #[]
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!
      | none => env.mainModule
    if owned.contains m || m == env.mainModule then
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Rejected owned declaration: {n}"
      let axs ← collectAxioms n
      unless axs.all allowed.contains do
        throwError "Rejected owned axioms: {n}: {axs}"
      roots := roots.push n
  if roots.size < conclusions.size then throwError "Missing owned declarations"
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  for root in roots do
    let mut pending := [root]
    while !pending.isEmpty do
      let n := pending.head!
      pending := pending.tail!
      let some ci := env.find? n | throwError "Unknown constant: {n}"
      unless seen.contains n do
        seen := seen.insert n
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
          unless allowed.contains n do throwError "Rejected closure axiom: {n}"
          axioms := axioms.insert n
        | _ => pure ()
  liftIO <| IO.println "DIAGNOSTIC_FIELDS PASS; EXACT_SIDE_EMPTY_TYPE PASS"
  liftIO <| IO.println s!"OWNED_CONSTANTS {roots.size}; THEOREMS {conclusions.size}"
  liftIO <| IO.println s!"CLOSURE_CONSTANTS {seen.size}; AXIOMS {axioms.toArray}"
  liftIO <| IO.println "THROWING_AUDIT PASS (diagnostic only; no R5 contract or instance)"
