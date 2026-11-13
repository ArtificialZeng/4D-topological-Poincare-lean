import CornerModel
import Lean

open Set Function Filter
open scoped Topology
open Poincare4D.TriadContractR3.OnePair.CornerObstruction

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let expected ← Term.elabTerm (← `(∀     (G : E → E) (D : E →L[ℝ] E) (H : F → E) (DH : F →L[ℝ] E)
    (hG : HasFDerivAt G D 0) (hH : HasFDerivAt H DH 0)
    (hseam0 : G 0 = H 0) (hboundary : normal (G 0) = 0)
    (hold : ∀ᶠ w in 𝓝 (0 : F), 0 ≤ normal (H w))
    (hfree : (fun t : ℝ => normal (G (t • Pi.single 0 1)))
      =ᶠ[𝓝[Ici (0 : ℝ)] 0] (fun _ => 0))
    (hfoot : ∀ i : Fin 4,
      (fun t : ℝ => G (t • Pi.single i.succ 1))
        =ᶠ[𝓝[Ici (0 : ℝ)] 0] (fun t => H (t • Pi.single i 1))),
    ¬ Injective D)) none
    let info ← getConstInfo `Poincare4D.TriadContractR3.OnePair.CornerObstruction.no_immersed_last_handle_corner
    unless ← Meta.isDefEq info.type expected do
      throwError "local corner obstruction exact type mismatch"
    let expected ← Term.elabTerm (← `(InjOn cornerMap {x : E | 0 ≤ x 0 ∧ 0 ≤ x 1})) none
    let info ← getConstInfo `Poincare4D.TriadContractR3.OnePair.CornerObstruction.cornerMap_injective_on_quadrant
    unless ← Meta.isDefEq info.type expected do
      throwError "corner smoothing injectivity exact type mismatch"
    let expected ← Term.elabTerm (← `(¬ Injective (fderiv ℝ cornerMap 0))) none
    let info ← getConstInfo `Poincare4D.TriadContractR3.OnePair.CornerObstruction.cornerMap_not_immersed
    unless ← Meta.isDefEq info.type expected do
      throwError "corner smoothing rank exact type mismatch"
  liftIO <| IO.println "OBSTRUCTION_EXACT_TYPES PASS"
  let env := (← getEnv).setExporting false
  let ownedModules : Array Name := #[`LocalCornerObstruction,`CornerModel]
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
  liftIO <| IO.println s!"AUDIT_MODULE_CONSTANTS {counts.getD env.mainModule 0}"
  -- Multi-root DFS. The cache contains only constants whose lookup succeeded.
  -- Every root is visited, including private/generated declarations.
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
  for n in #[`Poincare4D.TriadContractR3.OnePair.triad,
      `Poincare4D.TriadContractR3.OnePair.triad_boundary] do
    if env.contains n then throwError "Unexpected claimed construction anchor: {n}"
  liftIO <| IO.println "REQUESTED_TRIAD_ANCHORS_ABSENT construction stopped at contract defect"
  liftIO <| IO.println s!"CLOSURE_CONSTANTS {seen.size}; ROOTS {roots.size}; AXIOMS {axioms.toArray}"
  liftIO <| IO.println "ALL_OWNED_SAFE_STD3_KNOWN_CLOSURE PASS"

#print axioms Poincare4D.TriadContractR3.OnePair.CornerObstruction.no_immersed_last_handle_corner
#print axioms Poincare4D.TriadContractR3.OnePair.CornerObstruction.cornerMap_not_immersed
