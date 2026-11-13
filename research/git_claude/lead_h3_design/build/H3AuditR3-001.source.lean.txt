import H3SanityR3
import Lean

/-! LEAD-CL-H3-DESIGN, revision 3: throwing audit. The compiled checks exist and are
theorems; open statements are unproved definitions of `H3TargetR3`; shape and separation
pins for D-RR1..D-RR4; closure walk over every owned declaration (revisions 1, 2, 3)
that throws on an unknown constant, an unsafe/partial/implemented_by declaration or a
nonstandard axiom. -/
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.H3
  for n in #[ns ++ `Sanity.zeroFlow_not_export, ns ++ `Sanity.zeroFlow_no_package,
      ns ++ `Sanity.constHeight_rejected, ns ++ `Sanity.oneMove_trivial,
      ns ++ `two_returns_same_towerR3, ns ++ `hB3_succ_not_is3, ns ++ `h3_assemblyR3,
      ns ++ `nonsingular_of_cellular, ns ++ `g0middle_of_R3] do
    match env.find? n with
    | some (.thmInfo _) => pure ()
    | _ => throwError "Compiled check missing or not a theorem: {n}"
  liftIO <| IO.println "COMPILED_CHECKS_PRESENT PASS"
  let uses (a b : Name) : CommandElabM Bool := do
    let some ci := env.find? a | throwError "Missing constant {a}"
    let used := ci.type.getUsedConstants ++
      (match ci.value? (allowOpaque := true) with | some v => v.getUsedConstants | none => #[])
    return used.contains b
  let openNames : Array Name := #[`H3aTargetR3, `H3bTargetR3, `H3cTargetR3, `H3dTargetR3,
    `H3TargetAtR3, `H3StatementR3, `exchangedChainTargetR3, `excisionTargetR3]
  for short in openNames do
    let n := ns ++ short
    match env.find? n with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Frozen statement is not a definition: {n}"
    let some idx := env.getModuleIdxFor? n | throwError "No module for {n}"
    unless env.header.moduleNames[idx.toNat]! == `H3TargetR3 do throwError "Wrong module {n}"
  let allowedConclusions : Array Name := #[ns ++ `h3_assemblyR3,
    ns ++ `h3StatementR3_of_subtargets, ns ++ `h3b_of_cellular, ns ++ `PackageR3.h3a]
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
  -- `Excision` and `Identified` are Props, never structure fields
  for n in #[ns ++ `CellularExportR3.Excision, ns ++ `CellularExportR3.Identified] do
    if (env.getProjectionFnInfo? n).isSome then throwError "Became a field: {n}"
    match env.find? n with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Expected a definition: {n}"
  liftIO <| IO.println "OPEN_STATEMENTS_ARE_UNPROVED_DEFINITIONS PASS"
  let br := `Poincare4D.H2R5PortBridge
  for (a,b) in #[
      (ns ++ `PackageR3.mk, ns ++ `G0middleR3),
      (ns ++ `PackageR3.mk, ns ++ `FlowExportR3.flow),
      (ns ++ `PackageR3.mk, ns ++ `H3dCertificateR3),
      (ns ++ `PackageR3.mk, ns ++ `G0pass),
      (ns ++ `H3StatementR3, ns ++ `FlowExportR3),
      (ns ++ `H3StatementR3, ns ++ `Hypotheses),
      (ns ++ `H3aTargetR3, ns ++ `FlowExportR3.flow),
      (ns ++ `H3bTargetR3, ns ++ `FlowExportR3.flow),
      (ns ++ `FlowExportR3.mk, ns ++ `EvenConvention),
      (ns ++ `FlowExportR3.mk, ns ++ `criticalSet),
      (ns ++ `FlowExportR3.mk, ns ++ `dir),
      (ns ++ `criticalSet, `Poincare4D.H2R5.CanonicalPresentationR5.threeCenter),
      (ns ++ `G0middleR3, ns ++ `KIsSurgery),
      (ns ++ `G0middleR3, ns ++ `KFlow),
      (ns ++ `G0middleR3, ns ++ `XFlow),
      (ns ++ `G0middleR3, ns ++ `DirectFlowR3),
      (ns ++ `G0middleR3, ns ++ `AugmentedOrientation.Agrees),
      (ns ++ `H3aCertificateR3.mk, ns ++ `XDisjointR3),
      (ns ++ `XDisjointR3.mk, ns ++ `MinusThreads.thread),
      (ns ++ `H3dCertificateR3.mk, ns ++ `CollarOff),
      (ns ++ `H3dCertificateR3.mk, ns ++ `H3dCertificateR2),
      (ns ++ `OneMoveActionR3.mk, ns ++ `BsupportR2),
      (ns ++ `OneMoveActionR3.mk, ns ++ `firstHalf),
      (ns ++ `OneMoveActionR3.mk, ns ++ `secondHalf),
      (ns ++ `OneMoveActionR3.mk, ns ++ `AlongFlow),
      (ns ++ `OneMoveActionR3.mk, ns ++ `MinusReturned.chosen),
      (ns ++ `OneMoveActionR3.mk, ns ++ `BSystemR2.casson),
      (ns ++ `CellularExportR3.matrix, ns ++ `CellularExportR3.chunkInc),
      (ns ++ `CellularExportR3.boundary, ns ++ `CellularExportR3.matrix),
      (ns ++ `CellularExportR3.Identified, ns ++ `G0middleR3),
      (ns ++ `CellularExportR3.Identified, ns ++ `CellularExportR3.boundary),
      (ns ++ `CellularExportR3.Excision, ns ++ `CellularExportR3.boundary),
      (ns ++ `exchangedChainTargetR3, ns ++ `CellularExportR3.Identified),
      (ns ++ `excisionTargetR3, ns ++ `CellularExportR3.Excision),
      (ns ++ `PackageR3.toR2, ns ++ `PackageR2.mk),
      (ns ++ `PackageR3.exchangePort, `Poincare4D.H2R5PortH6.oneChunkExchangeTarget),
      (ns ++ `h3_assemblyR3, ns ++ `H3aTargetR3),
      (ns ++ `h3_assemblyR3, ns ++ `H3bTargetR3),
      (ns ++ `h3_assemblyR3, ns ++ `H3cTargetR3),
      (ns ++ `h3_assemblyR3, ns ++ `H3dTargetR3)] do
    unless ← uses a b do throwError "Shape pin failed: {a} does not use {b}"
  for (a,b) in #[
      (ns ++ `H3aCertificateR3.mk, `Poincare4D.ThreadingContract.LocalMorseFlow),
      (ns ++ `G0middleR3, ns ++ `EvenConvention),
      (ns ++ `G0middleR3, ns ++ `AugmentedNonsingular),
      (ns ++ `G0middleR3, br ++ `PassNormalization),
      (ns ++ `G0middleR3, br ++ `PostPassTowers),
      (ns ++ `CellularExportR3.mk, br ++ `RawMiddle),
      (ns ++ `CellularExportR3.mk, `Function.Bijective),
      (ns ++ `CellularExportR3.mk, `Poincare4D.ThreadingContract.LocalMorseFlow),
      (ns ++ `H3bTargetR3, ns ++ `CellularExportR3),
      (ns ++ `PackageR3.mk, ns ++ `CellularExportR3),
      (ns ++ `PackageR3.mk, ns ++ `OneMoveActionR3),
      (ns ++ `OneMoveActionR3.mk, `Poincare4D.H2R5Port.PrescribedMotionR3),
      (ns ++ `FlowExportR3.mk, br ++ `RawMiddle)] do
    if ← uses a b then throwError "Separation pin failed: {a} uses {b}"
  liftIO <| IO.println "SHAPE_AND_SEPARATION_PINS PASS"
  let ownedModules : Array Name := #[`H3Target,`H3Assembly,`H3Sanity,`H3TargetR2,`H3AssemblyR2,`H3SanityR2,
      `H3TargetR3,`H3AssemblyR3,`H3SanityR3]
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

#print axioms Poincare4D.H3.h3_assemblyR3
#print axioms Poincare4D.H3.nonsingular_of_cellular
#print axioms Poincare4D.H3.hB3_succ_not_is3
#print axioms Poincare4D.H3.PackageR3.toR2
#print axioms Poincare4D.H3.Sanity.zeroFlow_not_export
#print axioms Poincare4D.H3.Sanity.constHeight_rejected
#print axioms Poincare4D.H3.Sanity.oneMove_trivial
#print axioms Poincare4D.H3.H3StatementR3
