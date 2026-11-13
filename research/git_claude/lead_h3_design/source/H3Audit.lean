import H3Sanity
import Lean

/-! LEAD-CL-H3-DESIGN: throwing audit of the H3 modules. Exact types of the reductions
and sanity results, open statements are unproved definitions, shape and separation
pins, and a closure walk over every owned declaration that throws on an unknown
constant, an unsafe/partial/implemented_by declaration or a nonstandard axiom. -/
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabTerm stx none
      let expected ← instantiateMVars expected
      let info ← getConstInfo n
      unless ← Meta.isDefEq info.type expected do throwError "exact type mismatch: {n}"
    check `Poincare4D.H3.not_passNormalForm_two
      (← `(¬ Poincare4D.H3.PassNormalForm Poincare4D.H3.twiceMap))
    check `Poincare4D.H3.not_forall_passNormalForm
      (← `(¬ ∀ (n : ℕ) (M : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℤ)), Poincare4D.H3.PassNormalForm M))
    check `Poincare4D.H3.passNormalForm_iff
      (← `(∀ {n : ℕ} {α : Type} [Fintype α] (M : (Fin n → ℤ) →ₗ[ℤ] (α → ℤ)),
        Poincare4D.H3.PassNormalForm M ↔ Function.Bijective M))
    check `Poincare4D.H3.Sanity.passNormalForm_slide
      (← `(Poincare4D.H3.PassNormalForm Poincare4D.H3.Sanity.slide))
  liftIO <| IO.println "EXACT_TYPES PASS"
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.H3
  let uses (a b : Name) : CommandElabM Bool := do
    let some ci := env.find? a | throwError "Missing constant {a}"
    let used := ci.type.getUsedConstants ++
      (match ci.value? (allowOpaque := true) with | some v => v.getUsedConstants | none => #[])
    return used.contains b
  -- the conclusion head of a theorem, through binders
  let openNames : Array Name := #[`H3aTarget, `H3bTarget, `H3cTarget, `H3dTarget, `H3TargetAt,
    `H3Target, `exchangedComplexTarget, `AugmentedNonsingular, `Hypotheses]
  for short in openNames do
    let n := ns ++ short
    match env.find? n with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Frozen statement is not a definition: {n}"
    let some idx := env.getModuleIdxFor? n | throwError "No module for {n}"
    unless env.header.moduleNames[idx.toNat]! == `H3Target do throwError "Wrong module {n}"
  -- theorems allowed to CONCLUDE an open statement: reductions, vacuous-slot facts and the
  -- projection of a package onto its own nonsingularity field
  let allowedConclusions : Array Name := #[ns ++ `Package.nonsingular, ns ++ `h3_assembly, ns ++ `h3Target_of_subtargets,
    ns ++ `augmentedNonsingular_of_pass, ns ++ `Sanity.h3bTarget_falseSlot,
    ns ++ `Sanity.h3cTarget_falseSlot, ns ++ `Sanity.h3dTarget_falseSlot]
  for (_,ci) in env.constants.toList do
    if let .thmInfo v := ci then
      match v.type.getForallBody.getAppFn with
      | .const c _ =>
        if openNames.any (fun s => c == ns ++ s) then
          unless allowedConclusions.contains v.name do
            throwError "A theorem concludes an open statement: {v.name}"
      | _ => pure ()
  -- no theorem at all has an EMPTY hypothesis list and an open conclusion
  for n in allowedConclusions do
    let some ci := env.find? n | throwError "Missing reduction {n}"
    unless ci.type.isForall do throwError "Unconditional proof of an open statement: {n}"
  liftIO <| IO.println "OPEN_STATEMENTS_ARE_UNPROVED_DEFINITIONS PASS"
  let br := `Poincare4D.H2R5PortBridge
  for (a,b) in #[
      (ns ++ `Package.mk, br ++ `RawMiddle),
      (ns ++ `Package.mk, br ++ `PassNormalization),
      (ns ++ `Package.mk, br ++ `PostPassConfiguration),
      (ns ++ `Package.mk, br ++ `PostPassTowers),
      (ns ++ `Package.mk, br ++ `RequestFamily),
      (ns ++ `Package.mk, `Poincare4D.H2R5.BlueprintR21.core),
      (ns ++ `Package.mk, ns ++ `H3aCertificate),
      (ns ++ `Package.mk, ns ++ `AugmentedNonsingular),
      (ns ++ `Package.mk, ns ++ `HandlePassCertificate),
      (ns ++ `Package.mk, ns ++ `H3dCertificate),
      (ns ++ `H3Target, ns ++ `Hypotheses),
      (ns ++ `H3Target, `Poincare4D.H1.H1Output),
      (ns ++ `H3Target, `Poincare4D.H2R5.BlueprintR21),
      (ns ++ `Hypotheses, `Poincare4D.H2R5.middleLevelRegularTarget),
      (ns ++ `Hypotheses, `Poincare4D.H2R5.classToTailTargetR21),
      (ns ++ `HandlePassCertificate.mk, `Poincare4D.H2R5.PresentationExportR21),
      (ns ++ `HandlePassCertificate.mk, br ++ `PassNormalization.descending),
      (ns ++ `HandlePassCertificate.mk, br ++ `PassNormalization.basis),
      (ns ++ `BSystem.mk, `Poincare4D.Section10SkeletonR2.AmbientIsotopyR2),
      (ns ++ `BSystem.mk, ns ++ `TowerCoverage),
      (ns ++ `BSystem.mk, `Poincare4D.Section10Skeleton.Pi1Negligible),
      (ns ++ `KSystem.mk, `ConnectedComponents),
      (ns ++ `XCertificate.mk, `Poincare4D.Section10Skeleton.Relative23.boundary),
      (ns ++ `H3dCertificate.mk, ns ++ `SheetAttachment),
      (ns ++ `Package.exchangePort, `Poincare4D.H2R5PortH6.oneChunkExchangeTarget),
      (ns ++ `Package.towers_target, br ++ `postPassTowerTarget),
      (ns ++ `Package.request_target, br ++ `requestFamilyTarget),
      (ns ++ `Package.bridge_target, br ++ `requestBridgeTarget),
      (ns ++ `Package.h3TargetR3, `Poincare4D.H2R5Port.H3TargetR3),
      (ns ++ `Package.handlePassTargetR3, `Poincare4D.H2R5Port.HandlePassTargetR3),
      (ns ++ `h3_assembly, ns ++ `H3aTarget),
      (ns ++ `h3_assembly, ns ++ `H3bTarget),
      (ns ++ `h3_assembly, ns ++ `H3cTarget),
      (ns ++ `h3_assembly, ns ++ `H3dTarget)] do
    unless ← uses a b do throwError "Shape pin failed: {a} does not use {b}"
  for (a,b) in #[
      (ns ++ `Package.mk, ns ++ `ExchangedComplex),
      (ns ++ `Package.mk, ns ++ `Provenance),
      (ns ++ `H3Target, ns ++ `Provenance),
      (ns ++ `H3aCertificate.mk, ns ++ `AugmentedNonsingular),
      (ns ++ `HandlePassCertificate.mk, `Poincare4D.H2R5.ExchangedBoundaryIdentificationTargetR21),
      (ns ++ `H3bTarget, ns ++ `ExchangedComplex)] do
    if ← uses a b then throwError "Separation pin failed: {a} uses {b}"
  liftIO <| IO.println "SHAPE_AND_SEPARATION_PINS PASS"
  let ownedModules : Array Name := #[`H3Target,`H3Assembly,`H3Sanity]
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

#print axioms Poincare4D.H3.h3_assembly
#print axioms Poincare4D.H3.h3TargetAt_iff
#print axioms Poincare4D.H3.passNormalForm_iff
#print axioms Poincare4D.H3.exchangedComplex_iff
#print axioms Poincare4D.H3.count_identity
#print axioms Poincare4D.H3.TowerCoverage.card_events
#print axioms Poincare4D.H3.Sanity.emptyCoverage
#print axioms Poincare4D.H3.Sanity.passNormalForm_slide
#print axioms Poincare4D.H3.H3Target
