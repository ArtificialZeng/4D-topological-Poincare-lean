import H2R5Sanity
import H2R5Reindex
import Lean

/-! LEAD-CL-H2-EXPORT-R5 throwing audit. Exact types of the sanity results, shape pins of
the frozen statements, absence of the old export in the re-indexed skeleton, and a
closure walk over every owned declaration that throws on an unknown constant or on an
axiom other than `propext`, `Classical.choice`, `Quot.sound`. The re-indexed request
bridge and H6 are audited separately in `H2R5PortAudit` (supplier closure defect). -/
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabTerm stx none
      let info ← getConstInfo n
      unless ← Meta.isDefEq info.type expected do throwError "exact type mismatch: {n}"
    check `Poincare4D.H2R5.Sanity.canonicalPresentationR5_nonempty
      (← `(Nonempty (Poincare4D.H2R5.CanonicalPresentationR5
        (⊤ : TopologicalSpace.Opens Poincare4D.TriadContractR5.Cylinder.P))))
    check `Poincare4D.H2R5.Sanity.productChunk_morse
      (← `(Poincare4D.H2R5.ChunkMorse Poincare4D.H2R5.Sanity.productChunk))
    check `Poincare4D.H2R5.Sanity.chunkPresentationR5_nonempty
      (← `(Nonempty (Poincare4D.H2R5.ChunkPresentationR5
        Poincare4D.H2R5.Sanity.productChunk.imageTriad)))
    check `Poincare4D.H2R5.Sanity.literalVariant_false
      (← `(¬ Poincare4D.H2R5.Sanity.literalVariant))
  liftIO <| IO.println "EXACT_TYPES PASS"
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.H2R5
  let uses (a b : Name) : CommandElabM Bool := do
    let some ci := env.find? a | throwError "Missing constant {a}"
    let used := ci.type.getUsedConstants ++
      (match ci.value? (allowOpaque := true) with | some v => v.getUsedConstants | none => #[])
    return used.contains b
  -- Open statements: definitions, never proved.
  for short in #[`chunkExportTarget5, `classToTailTarget5, `chunkMorseProvenanceTarget,
      `inTailTarget5, `slabFacesTarget5, `H2TargetR5At, `H2TargetR5,
      `ExchangedBoundaryIdentificationTargetR5] do
    let n := ns ++ short
    match env.find? n with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Frozen statement is not a definition: {n}"
    if (env.find? (n.appendAfter "_holds")).isSome then
      throwError "Unexpected proof of an open statement: {n}"
    let some idx := env.getModuleIdxFor? n | throwError "No module for {n}"
    unless env.header.moduleNames[idx.toNat]! == `H2R5Target do throwError "Wrong module {n}"
  for (_,ci) in env.constants.toList do
    if let .thmInfo v := ci then
      match v.type.getForallBody.getAppFn with
      | .const c _ =>
        if c == ns ++ `H2TargetR5 || c == ns ++ `H2TargetR5At || c == ns ++ `classToTailTarget5
            || c == ns ++ `chunkMorseProvenanceTarget || c == ns ++ `inTailTarget5
            || c == ns ++ `slabFacesTarget5 || c == ns ++ `chunkExportTarget5 then
          unless v.name == ns ++ `classToTailTarget5_of_literal do
            throwError "A theorem concludes an open statement: {v.name}"
      | _ => pure ()
  liftIO <| IO.println "OPEN_STATEMENTS_ARE_UNPROVED_DEFINITIONS PASS"
  -- Shape pins.
  for n in #[ns ++ `BlueprintR5.BhandleTrace5, ns ++ `PresentationExportR5.boundary,
      ns ++ `CanonicalPresentationR5.threeTrace, ns ++ `BlueprintR5.core] do
    if (env.getProjectionFnInfo? n).isSome then throwError "Derived method became a field {n}"
    match env.find? n with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Expected derived definition {n}"
  for (a,b) in #[
      (ns ++ `BlueprintR5.BhandleTrace5, ns ++ `CanonicalPresentationR5.threeTrace),
      (ns ++ `CanonicalPresentationR5.threeTrace, `Poincare4D.TriadContractR3.Layer.cells),
      (ns ++ `BlueprintR5.core, ns ++ `BlueprintR5.BhandleTrace5),
      (ns ++ `reindexedIncidenceR5, `Poincare4D.TriadContractR51.OneTriad51.boundary),
      (ns ++ `PresentationExportR5.boundary, ns ++ `reindexedIncidenceR5),
      (ns ++ `ExchangedBoundaryIdentificationTargetR5, ns ++ `PresentationExportR5.boundary),
      (ns ++ `PresentationExportR5.mk, ns ++ `SmoothRealizationR5),
      (ns ++ `PresentationExportR5.mk, ns ++ `CollarSlabEquivalence),
      (ns ++ `CanonicalPresentationR5.mk, `Poincare4D.TriadContractR51.OneTriad51),
      (ns ++ `BlueprintR5.mk, `Poincare4D.H1.H1Output),
      (ns ++ `BlueprintR5.mk, ns ++ `PresentationExportR5),
      (ns ++ `H2TargetR5, ns ++ `H2TargetR5At),
      (ns ++ `H2TargetR5At, ns ++ `classToTailTarget5),
      (ns ++ `H2TargetR5At, ns ++ `chunkMorseProvenanceTarget),
      (ns ++ `chunkMorseProvenanceTarget, ns ++ `ChunkMorse),
      (ns ++ `chunkMorseProvenanceTarget, ns ++ `ChunkTailProvenance),
      (ns ++ `classToTailTarget5, `DifferentialGeometry.Topology.integralRelativeHomologyMap),
      (ns ++ `classToTailTarget5, `Function.Bijective),
      (ns ++ `ChunkTailProvenance.level_sandwich, `Poincare4D.H1.H1Output.chunk_between),
      (ns ++ `h2TargetR3_of_h2TargetR5, ns ++ `H2TargetR5),
      (ns ++ `h2TargetR3_of_h2TargetR5, `Poincare4D.H2R5Port.H2TargetR3),
      (`Poincare4D.H2R5Port.WhitneyActionR3.movedTrace, ns ++ `BlueprintCore.BhandleTrace)] do
    unless ← uses a b do throwError "Shape pin failed: {a} does not use {b}"
  for (a,b) in #[
      (ns ++ `H2TargetR5At, ns ++ `inTailTarget5),
      (ns ++ `H2TargetR5At, ns ++ `slabFacesTarget5),
      (ns ++ `BlueprintR5.mk, ns ++ `inTailTarget5),
      (ns ++ `BlueprintR5.mk, ns ++ `slabFacesTarget5),
      (ns ++ `PresentationExportR5.mk, ns ++ `LiteralIdentity)] do
    if ← uses a b then throwError "Separation pin failed: {a} uses {b}"
  liftIO <| IO.println "SHAPE_AND_SEPARATION_PINS PASS"
  let portModules : Array Name := #[`H2R5PortPhases,`H2R5PortAction,`H2R5PortTarget,
    `H2R5PortSkeleton]
  let ownedModules : Array Name :=
    #[`H2R5Target,`H2R5Lemmas,`H2R5Sanity,`H2R5Reindex] ++ portModules
  let oldExport : Array Name := #[`Poincare4D.Section10SkeletonR3.BlueprintR3,
    `Poincare4D.Section10SkeletonR3.PresentationExportR3,
    `Poincare4D.Section10SkeletonR3.CanonicalPresentationR3,
    `Poincare4D.CompactTriadInterface.CompactTriad,
    `Poincare4D.S10R4.BlueprintR4, `Poincare4D.S10R4.CanonicalPresentationR4]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut roots : Array Name := #[]
  let mut counts : Std.HashMap Name Nat := {}
  let mut portDecls := 0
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
      if portModules.contains m || m == `H2R5Target then
        let used := ci.type.getUsedConstants ++
          (match ci.value? (allowOpaque := true) with | some v => v.getUsedConstants | none => #[])
        for o in oldExport do
          if used.contains o then throwError "Old export read by re-indexed declaration {n}: {o}"
        if portModules.contains m then portDecls := portDecls + 1
  for m in ownedModules do
    if counts.getD m 0 == 0 then throwError "Missing owned module: {m}"
    liftIO <| IO.println s!"MODULE {m} {counts.getD m 0}"
  liftIO <| IO.println s!"REINDEXED_CONSUMERS_FREE_OF_OLD_EXPORT PASS ({portDecls} declarations)"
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

#print axioms Poincare4D.H2R5.Sanity.literalVariant_false
#print axioms Poincare4D.H2R5.Sanity.slabEquivalence
#print axioms Poincare4D.H2R5.Sanity.productChunk_morse
#print axioms Poincare4D.H2R5.classToTailTarget5_of_literal
#print axioms Poincare4D.H2R5.ChunkTailProvenance.level_sandwich
#print axioms Poincare4D.H2R5.h2TargetR3_of_h2TargetR5
#print axioms Poincare4D.H2R5.h1_h2_chain
