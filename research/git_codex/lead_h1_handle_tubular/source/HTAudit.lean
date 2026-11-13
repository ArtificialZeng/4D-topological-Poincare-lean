import HTEquivalence
import Lean

/-! Throwing exact CONDITIONAL type and transitive axiom/safety audit. -/
open scoped Manifold ContDiff in
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let expected ← Term.elabTerm (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P]
      [ChartedSpace Poincare4D.Euclidean4 P]
      [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P},
      Poincare4D.H1.Handle.ht_singleSiteTubularTarget U →
      Poincare4D.H1.Handle.handleTubularTarget U)) none
    Term.synthesizeSyntheticMVarsNoPostponing
    let expected ← instantiateMVars expected
    if expected.hasMVar then throwError "Unresolved conditional terminal type"
    let ci ← getConstInfo `Poincare4D.H1.Handle.handleTubularTarget_holds
    unless ← Meta.isDefEq ci.type expected do
      throwError "Conditional frozen HA0b terminal type mismatch"
  liftTermElabM do
    let expected ← Term.elabTerm (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P]
      [ChartedSpace Poincare4D.Euclidean4 P]
      [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P},
      Poincare4D.H1.Handle.ht_oneCoreTubularTarget U →
      Poincare4D.H1.Handle.handleTubularTarget U)) none
    Term.synthesizeSyntheticMVarsNoPostponing
    let expected ← instantiateMVars expected
    if expected.hasMVar then throwError "Unresolved one-core terminal type"
    let ci ← getConstInfo `Poincare4D.H1.Handle.handleTubularTarget_of_oneCore
    unless ← Meta.isDefEq ci.type expected do
      throwError "One-core conditional frozen HA0b terminal type mismatch"
  liftTermElabM do
    let expected ← Term.elabTerm (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P]
      [ChartedSpace Poincare4D.Euclidean4 P]
      [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : TopologicalSpace.Opens P},
      Poincare4D.H1.Handle.handleTubularTarget U ↔
      Poincare4D.H1.Handle.ht_oneCoreTubularTarget U)) none
    Term.synthesizeSyntheticMVarsNoPostponing
    let expected ← instantiateMVars expected
    if expected.hasMVar then throwError "Unresolved equivalence type"
    let ci ← getConstInfo `Poincare4D.H1.Handle.handleTubularTarget_iff_oneCore
    unless ← Meta.isDefEq ci.type expected do
      throwError "Frozen HA0b singleton equivalence type mismatch"
  liftIO <| IO.println "EXACT_CONDITIONAL_FROZEN_HA0B_TYPES_AND_EQUIVALENCE PASS"

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let ownedModules : Array Name := #[`HTCompact, `HTLocal, `HTMain, `HTCollar,
    `HTProjection, `HTEquivalence]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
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

#print axioms Poincare4D.H1.Handle.handleTubularTarget_of_oneCore
