import H3SanityR2
import Lean

/-! LEAD-CL-H3-DESIGN, revision 2: throwing audit. Exact types of the rejected variants
and reductions, open statements are unproved definitions of `H3TargetR2`, shape and
separation pins for R1–R7, and a closure walk over every owned declaration (revision 1
and 2 modules) that throws on an unknown constant, an unsafe/partial/implemented_by
declaration or a nonstandard axiom. -/
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabTerm stx none
      let expected ← instantiateMVars expected
      let info ← getConstInfo n
      unless ← Meta.isDefEq info.type expected do throwError "exact type mismatch: {n}"
    check `Poincare4D.H3.Sanity.sign_flip_rejected_standard
      (← `(Poincare4D.Thm51Rows34.R2.intersectionSign Poincare4D.Thm51Rows34.R2.firstPlaneImmersion
        Poincare4D.Thm51Rows34.R2.secondPlaneImmersion 0 0 ≠ -1))
    check `Poincare4D.H3.Sanity.dir_succ
      (← `(∀ i : ℕ, Poincare4D.H3.dir (i+1) = - Poincare4D.H3.dir i))
  liftIO <| IO.println "EXACT_TYPES PASS"
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.H3
  let uses (a b : Name) : CommandElabM Bool := do
    let some ci := env.find? a | throwError "Missing constant {a}"
    let used := ci.type.getUsedConstants ++
      (match ci.value? (allowOpaque := true) with | some v => v.getUsedConstants | none => #[])
    return used.contains b
  let openNames : Array Name := #[`H3aTargetR2, `H3bTargetR2, `H3cTargetR2, `H3dTargetR2,
    `H3TargetAtR2, `H3TargetR2, `exchangedChainTarget]
  for short in openNames do
    let n := ns ++ short
    match env.find? n with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Frozen statement is not a definition: {n}"
    let some idx := env.getModuleIdxFor? n | throwError "No module for {n}"
    unless env.header.moduleNames[idx.toNat]! == `H3TargetR2 do throwError "Wrong module {n}"
  -- theorems allowed to CONCLUDE an open R2 statement: conditional reductions only
  let allowedConclusions : Array Name := #[ns ++ `h3_assemblyR2, ns ++ `h3TargetR2_of_subtargets,
    ns ++ `h3b_of_exchangedChain, ns ++ `PackageR2.h3a]
  for (_,ci) in env.constants.toList do
    if let .thmInfo v := ci then
      match v.type.getForallBody.getAppFn with
      | .const c _ =>
        if openNames.any (fun s => c == ns ++ s) then
          unless allowedConclusions.contains v.name do
            throwError "A theorem concludes an open statement: {v.name}"
      | _ => pure ()
  for n in allowedConclusions do
    let some ci := env.find? n | throwError "Missing reduction {n}"
    unless ci.type.isForall do throwError "Unconditional proof of an open statement: {n}"
  liftIO <| IO.println "OPEN_STATEMENTS_ARE_UNPROVED_DEFINITIONS PASS"
  let br := `Poincare4D.H2R5PortBridge
  let or2 := `Poincare4D.Thm51Rows34.R2
  for (a,b) in #[
      (ns ++ `PackageR2.mk, ns ++ `G0middle),
      (ns ++ `PackageR2.mk, ns ++ `G0pass),
      (ns ++ `PackageR2.mk, ns ++ `H3aCertificateR2),
      (ns ++ `PackageR2.mk, ns ++ `HandlePassCertificateR2),
      (ns ++ `PackageR2.mk, ns ++ `H3dCertificateR2),
      (ns ++ `PackageR2.mk, br ++ `RequestFamily),
      (ns ++ `H3TargetR2, ns ++ `Hypotheses),
      (ns ++ `H3TargetR2, ns ++ `H3TargetAtR2),
      (ns ++ `H3aTargetR2, ns ++ `G0middle),
      (ns ++ `H3bTargetR2, ns ++ `G0middle),
      (ns ++ `H3cTargetR2, ns ++ `G0pass),
      (ns ++ `H3dTargetR2, ns ++ `G0pass),
      (ns ++ `G0middle, ns ++ `EvenConvention),
      (ns ++ `G0middle, ns ++ `KIsSurgery),
      (ns ++ `G0middle, ns ++ `KFlow),
      (ns ++ `G0middle, ns ++ `XFlow),
      (ns ++ `G0middle, ns ++ `AugmentedOrientation.Agrees),
      (ns ++ `AugmentedOrientation.Agrees, or2 ++ `intersectionSign),
      (ns ++ `G0pass, or2 ++ `intersectionSign),
      (ns ++ `OrientedSheets.sign, or2 ++ `intersectionSign),
      (ns ++ `OrientedSheets.mk, or2 ++ `ImmersedSurface),
      (ns ++ `OrientedSheets.mk, or2 ++ `TransverseAt),
      (ns ++ `BSystemR2.mk, ns ++ `OrientedSheets),
      (ns ++ `BSystemR2.mk, ns ++ `sheetUnion),
      (ns ++ `BSystemR2.mk, `Poincare4D.Section10SkeletonR2.AmbientIsotopyR2.support),
      (ns ++ `SlabLevelsR2.mk, `Function.Injective),
      (ns ++ `XFlow.mk, ns ++ `AlongFlow),
      (ns ++ `XFlow.mk, ns ++ `MinusThreads.thread),
      (ns ++ `XFlow.mk, ns ++ `dir),
      (ns ++ `KFlow.mk, ns ++ `AlongFlow),
      (ns ++ `EvenConvention, ns ++ `dir),
      (ns ++ `AlongFlow.mk, `Poincare4D.ThreadingContract.LocalMorseFlow.map),
      (ns ++ `XCertificateR2.mk, ns ++ `AugmentedOrientation),
      (ns ++ `XCertificateR2.mk, ns ++ `MinusThreads.thread),
      (ns ++ `H3dCertificateR2.mk, ns ++ `CleanAttachment),
      (ns ++ `H3dCertificateR2.mk, ns ++ `PushedCollar),
      (ns ++ `H3dCertificateR2.mk, `Poincare4D.H2R5Port.ThreadingRequestR3),
      (ns ++ `H3dCertificateR2.mk, ns ++ `MinusThreads.thread),
      (ns ++ `BsupportR2, ns ++ `MinusReturned.chosen),
      (ns ++ `BsupportR2, ns ++ `BSystemR2.casson),
      (ns ++ `exchangedChainTarget, ns ++ `ExchangedChain.Identified),
      (ns ++ `exchangedChainTarget, ns ++ `ExchangedChain.Excision),
      (ns ++ `ExchangedChain.Identified, ns ++ `G0middle),
      (ns ++ `ExchangedChain.Identified, ns ++ `aIndexEquiv),
      (ns ++ `PackageR2.exchangePort, `Poincare4D.H2R5PortH6.oneChunkExchangeTarget),
      (ns ++ `PackageR2.towers_target, br ++ `postPassTowerTarget),
      (ns ++ `PackageR2.request_target, br ++ `requestFamilyTarget),
      (ns ++ `PackageR2.bridge_target, br ++ `requestBridgeTarget),
      (ns ++ `PackageR2.h3TargetR3, `Poincare4D.H2R5Port.H3TargetR3),
      (ns ++ `PackageR2.handlePassTargetR3, `Poincare4D.H2R5Port.HandlePassTargetR3),
      (ns ++ `h3_assemblyR2, ns ++ `H3aTargetR2),
      (ns ++ `h3_assemblyR2, ns ++ `H3bTargetR2),
      (ns ++ `h3_assemblyR2, ns ++ `H3cTargetR2),
      (ns ++ `h3_assemblyR2, ns ++ `H3dTargetR2)] do
    unless ← uses a b do throwError "Shape pin failed: {a} does not use {b}"
  for (a,b) in #[
      (ns ++ `OrientedSheets.mk, `Int),
      (ns ++ `PackageR2.mk, ns ++ `Provenance),
      (ns ++ `H3TargetR2, ns ++ `Provenance),
      (ns ++ `G0middle, ns ++ `AugmentedNonsingular),
      (ns ++ `G0middle, br ++ `PassNormalization),
      (ns ++ `G0middle, br ++ `PostPassTowers),
      (ns ++ `G0middle, `Poincare4D.Section10SkeletonR2.SignedIntersectionsR2.Nonsingular),
      (ns ++ `G0pass, ns ++ `AugmentedNonsingular),
      (ns ++ `G0pass, br ++ `PostPassTowers),
      (ns ++ `H3aCertificateR2.mk, ns ++ `AugmentedNonsingular),
      (ns ++ `ExchangedChain.mk, br ++ `RawMiddle),
      (ns ++ `H3bTargetR2, ns ++ `ExchangedChain),
      (ns ++ `PackageR2.mk, ns ++ `ExchangedChain),
      (ns ++ `XCertificateR2.mk, ns ++ `KSystem)] do
    if ← uses a b then throwError "Separation pin failed: {a} uses {b}"
  liftIO <| IO.println "SHAPE_AND_SEPARATION_PINS PASS"
  let ownedModules : Array Name := #[`H3Target,`H3Assembly,`H3Sanity,`H3TargetR2,`H3AssemblyR2,`H3SanityR2]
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

#print axioms Poincare4D.H3.h3_assemblyR2
#print axioms Poincare4D.H3.resign_rejected
#print axioms Poincare4D.H3.AugmentedOrientation.agrees_unique
#print axioms Poincare4D.H3.honest_block_iff_entry
#print axioms Poincare4D.H3.nonsingular_of_exchangedChain
#print axioms Poincare4D.H3.bsupportR2_of_port
#print axioms Poincare4D.H3.m8_subset_m2
#print axioms Poincare4D.H3.Sanity.emptyCoverageR2
#print axioms Poincare4D.H3.Sanity.sign_flip_rejected_standard
#print axioms Poincare4D.H3.H3TargetR2
