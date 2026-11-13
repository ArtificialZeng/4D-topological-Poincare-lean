import Instances
import InstanceOnePair
import Lean

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let expected ← Term.elabTerm (← `(Poincare4D.TriadContractR3.OneTriad
      Poincare4D.TriadContractR3.NoHandles.X Poincare4D.TriadContractR3.NoHandles.X
      Poincare4D.TriadContractR3.NoHandles.X Poincare4D.Sphere4 Poincare4D.Sphere4)) none
    let info ← getConstInfo `Poincare4D.TriadContractR3.ProductInstance.noHandles
    unless ← Meta.isDefEq info.type expected do throwError "noHandles exact type mismatch"
    let expected ← Term.elabTerm (← `(Poincare4D.TriadContractR3.OnePair.orientedIncidence = (1 : Int))) none
    let info ← getConstInfo `Poincare4D.TriadContractR3.OnePair.orientedIncidence_one
    unless ← Meta.isDefEq info.type expected do throwError "local incidence exact type mismatch"
  liftIO <| IO.println "EXACT_TYPES PASS"
  let env := (← getEnv).setExporting false
  let ownedModules : Array Name := #[`InstanceNoHandles,`InstanceOnePair,`TriadContractR3Target,`Instances]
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
      liftIO <| IO.println s!"OWNED {m} {n} {axs}"
  for m in ownedModules do
    if counts.getD m 0 == 0 then throwError "Missing owned module: {m}"
    liftIO <| IO.println s!"MODULE {m} {counts.getD m 0}"
  liftIO <| IO.println s!"AUDIT_MODULE_CONSTANTS {counts.getD env.mainModule 0}"
  -- Multi-root DFS. The cache contains only constants whose lookup succeeded.
  -- Every root is visited, including private/generated declarations.
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  for root in roots do
    let mut pending := [root]
    let start := seen.size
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
    liftIO <| IO.println s!"ROOT_CLOSURE {root} new={seen.size-start} PASS"
  for n in #[`Poincare4D.TriadContractR3.incidence,
      `Poincare4D.TriadContractR3.OneTriad.boundary,
      `Poincare4D.TriadContractR3.OneTriad.threeTrace,
      `Poincare4D.TriadContractR3.OneTriad.handleToRelativeHomology] do
    if (env.getProjectionFnInfo? n).isSome then throwError "Derived map became a record field: {n}"
    match env.find? n with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Missing derived definition: {n}"
  liftIO <| IO.println s!"CLOSURE_CONSTANTS {seen.size}; ROOTS {roots.size}; AXIOMS {axioms.toArray}"
  liftIO <| IO.println "ALL_OWNED_SAFE_STD3_KNOWN_CLOSURE PASS"

#check Poincare4D.TriadContractR3.ProductInstance.noHandles
#check (Poincare4D.TriadContractR3.ProductInstance.noHandles_nonempty :
  Nonempty (Poincare4D.TriadContractR3.OneTriad
    Poincare4D.TriadContractR3.NoHandles.X Poincare4D.TriadContractR3.NoHandles.X
    Poincare4D.TriadContractR3.NoHandles.X Poincare4D.Sphere4 Poincare4D.Sphere4))
#check (Poincare4D.TriadContractR3.ProductInstance.noHandles_boundary_zero :
  Poincare4D.TriadContractR3.ProductInstance.noHandles.boundary = 0)
#check (Poincare4D.TriadContractR3.OnePair.orientedIncidence_one :
  Poincare4D.TriadContractR3.OnePair.orientedIncidence = (1 : Int))
#check Poincare4D.TriadContractR3.predecessor_transport
#print axioms Poincare4D.TriadContractR3.ProductInstance.noHandles
#print axioms Poincare4D.TriadContractR3.OnePair.orientedIncidence_one
