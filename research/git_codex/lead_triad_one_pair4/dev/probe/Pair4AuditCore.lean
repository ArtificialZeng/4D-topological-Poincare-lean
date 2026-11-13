import Pair4ThreeAttach
import Lean
open scoped ContinuousMap

/-! This audits the completed topological modules only, not a triad instance. -/
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let expected ← Term.elabTerm (← `(C(Fin 1 × Poincare4D.CompactTriadInterface.Foot 2,
      Poincare4D.TriadContractR4.OnePair4.A))) none
    let ci ← getConstInfo `Poincare4D.TriadContractR4.OnePair4.alphaTwo
    unless ← Meta.isDefEq ci.type expected do throwError "alphaTwo exact type mismatch"
    let expected ← Term.elabTerm (← `(Poincare4D.TriadContractR3.Layer
      Poincare4D.TriadContractR4.OnePair4.initialFaces
      Poincare4D.TriadContractR4.OnePair4.middleFaces 2 1)) none
    let ci ← getConstInfo `Poincare4D.TriadContractR4.OnePair4.twoLayer
    unless ← Meta.isDefEq ci.type expected do throwError "twoLayer exact type mismatch"
    let expected ← Term.elabTerm (← `(C(Fin 1 × Poincare4D.CompactTriadInterface.Foot 3,
      Poincare4D.TriadContractR4.OnePair4.B))) none
    let ci ← getConstInfo `Poincare4D.TriadContractR4.OnePair4.alphaThree
    unless ← Meta.isDefEq ci.type expected do throwError "alphaThree exact type mismatch"
  liftIO <| IO.println "PARTIAL_TOPOLOGICAL_EXACT_TYPES PASS"
  let env := (← getEnv).setExporting false
  let ownedModules : Array Name := #[`Pair4Attach,`Pair4Quotients,`Pair4Faces,`Pair4ThreeAttach]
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
  liftIO <| IO.println "PARTIAL_ALL_OWNED_SAFE_STD3_KNOWN_CLOSURE PASS"
