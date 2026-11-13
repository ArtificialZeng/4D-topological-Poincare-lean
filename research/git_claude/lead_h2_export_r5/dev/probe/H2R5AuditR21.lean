import H2R5SanityR21
import H2R5ReindexR21
import Lean

/-! LEAD-CL-H2-EXPORT-R5, revision 2.1: throwing audit of the R2.1 modules. Exact types
of the sanity results, shape and separation pins, and a closure walk over every owned
declaration that throws on an unknown constant or a nonstandard axiom. The revision-1
modules keep their own audit `H2R5Audit`. -/
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabTerm stx none
      let info ← getConstInfo n
      unless ← Meta.isDefEq info.type expected do throwError "exact type mismatch: {n}"
    check `Poincare4D.H2R5.Sanity.middleLevelRegular_nonempty
      (← `(Nonempty (Poincare4D.H2R5.MiddleLevelRegular Poincare4D.H2R5.Sanity.productChunk)))
    check `Poincare4D.H2R5.Sanity.carvedSlab_nonempty
      (← `(Nonempty (Poincare4D.H2R5.CarvedSlab Poincare4D.H2R5.Sanity.collar
        Poincare4D.H2R5.Sanity.slabTriad)))
    check `Poincare4D.H2R5.Sanity.slab_pushedCore_incidence
      (← `(Poincare4D.H2R5.Sanity.slabTriad.carrier ∩ Poincare4D.H2R5.Sanity.pushedCore.carrier ⊆
        Poincare4D.H2R5.Sanity.slabTriad.upper ∩ Poincare4D.H2R5.Sanity.pushedCore.lower))
    check `Poincare4D.H2R5.Sanity.slab_middleLevel_meets_side
      (← `((Poincare4D.H2R5.Sanity.slabEquivalence.middleLevel ∩
        Poincare4D.H2R5.Sanity.productChunk.imageTriad.side).Nonempty))
  liftIO <| IO.println "EXACT_TYPES PASS"
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.H2R5
  let uses (a b : Name) : CommandElabM Bool := do
    let some ci := env.find? a | throwError "Missing constant {a}"
    let used := ci.type.getUsedConstants ++
      (match ci.value? (allowOpaque := true) with | some v => v.getUsedConstants | none => #[])
    return used.contains b
  let openNames : Array Name := #[`chunkExportTargetR21, `classToTailTargetR21,
    `chunkMorseProvenanceTargetR21, `slabConventionR21, `slabFacesTargetR21, `inTailTarget5R21,
    `middleLevelRegularTarget, `H2TargetR21At, `H2TargetR21,
    `ExchangedBoundaryIdentificationTargetR21]
  for short in openNames do
    let n := ns ++ short
    match env.find? n with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Frozen statement is not a definition: {n}"
    if (env.find? (n.appendAfter "_holds")).isSome then
      throwError "Unexpected proof of an open statement: {n}"
    let some idx := env.getModuleIdxFor? n | throwError "No module for {n}"
    unless env.header.moduleNames[idx.toNat]! == `H2R5TargetR21 do throwError "Wrong module {n}"
  for (_,ci) in env.constants.toList do
    if let .thmInfo v := ci then
      match v.type.getForallBody.getAppFn with
      | .const c _ =>
        if openNames.any (fun s => c == ns ++ s) then
          unless v.name == ns ++ `classToTailTargetR21_of_literal do
            throwError "A theorem concludes an open statement: {v.name}"
      | _ => pure ()
  liftIO <| IO.println "OPEN_STATEMENTS_ARE_UNPROVED_DEFINITIONS PASS"
  for n in #[ns ++ `BlueprintR21.BhandleTrace, ns ++ `PresentationExportR21.boundary,
      ns ++ `BlueprintR21.core, ns ++ `CollarSlabEquivalence.middleLevel] do
    if (env.getProjectionFnInfo? n).isSome then throwError "Derived method became a field {n}"
    match env.find? n with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Expected derived definition {n}"
  for (a,b) in #[
      (ns ++ `PresentationExportR21.mk, ns ++ `CollarSlabEquivalence.middleLevel),
      (ns ++ `CollarSlabEquivalence.middleLevel, ns ++ `CollarSlabEquivalence.push),
      (ns ++ `PresentationExportR21.mk, ns ++ `SmoothRealizationR5),
      (ns ++ `PresentationExportR21.mk, ns ++ `CollarSlabEquivalence),
      (ns ++ `BlueprintR21.mk, `Poincare4D.H1.H1Output),
      (ns ++ `BlueprintR21.mk, ns ++ `PresentationExportR21),
      (ns ++ `BlueprintR21.BhandleTrace, ns ++ `CanonicalPresentationR5.threeTrace),
      (ns ++ `BlueprintR21.core, ns ++ `BlueprintR21.BhandleTrace),
      (ns ++ `PresentationExportR21.boundary, ns ++ `reindexedIncidenceR5),
      (ns ++ `H2TargetR21, ns ++ `H2TargetR21At),
      (ns ++ `H2TargetR21At, ns ++ `classToTailTargetR21),
      (ns ++ `H2TargetR21At, ns ++ `chunkMorseProvenanceTargetR21),
      (ns ++ `classToTailTargetR21, `Function.Bijective),
      (ns ++ `SlabConventionR21.mk, ns ++ `BoundaryCollar),
      (ns ++ `SlabConventionR21.mk, ns ++ `CarvedSlab),
      (ns ++ `inTailTarget5R21, ns ++ `ChunkTailProvenanceR21),
      (ns ++ `inTailTarget5R21, `Poincare4D.Section10Skeleton.Blueprint.tailIndex),
      (ns ++ `middleLevelRegularTarget, ns ++ `MiddleLevelRegular),
      (ns ++ `middleLevelRegularTarget, `Poincare4D.Section10Skeleton.SmoothFourPiece),
      (ns ++ `MiddleLevelRegular.mk, `Poincare4D.TriadContractR51.OneTriad51.boundary),
      (ns ++ `MiddleLevelRegular.mk, `Poincare4D.Section10SkeletonR2.StandardTransversePointR2),
      (ns ++ `h2TargetR3_of_h2TargetR21, ns ++ `H2TargetR21),
      (ns ++ `h2TargetR3_of_h2TargetR21, `Poincare4D.H2R5Port.H2TargetR3)] do
    unless ← uses a b do throwError "Shape pin failed: {a} does not use {b}"
  for (a,b) in #[
      (ns ++ `H2TargetR21At, ns ++ `inTailTarget5R21),
      (ns ++ `H2TargetR21At, ns ++ `slabFacesTargetR21),
      (ns ++ `H2TargetR21At, ns ++ `slabConventionR21),
      (ns ++ `H2TargetR21At, ns ++ `middleLevelRegularTarget),
      (ns ++ `BlueprintR21.mk, ns ++ `MiddleLevelRegular),
      (ns ++ `BlueprintR21.mk, ns ++ `SlabConventionR21),
      (ns ++ `PresentationExportR21.mk, ns ++ `CanonicalPresentationR5.middleUpper),
      (ns ++ `PresentationExportR21.mk, ns ++ `LiteralIdentity)] do
    if ← uses a b then throwError "Separation pin failed: {a} uses {b}"
  liftIO <| IO.println "SHAPE_AND_SEPARATION_PINS PASS"
  let ownedModules : Array Name :=
    #[`H2R5TargetR21,`H2R5LemmasR21,`H2R5SanityR21,`H2R5ReindexR21]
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

#print axioms Poincare4D.H2R5.Sanity.slabCarved
#print axioms Poincare4D.H2R5.Sanity.productChunk_middleLevelRegular
#print axioms Poincare4D.H2R5.Sanity.slab_pushedCore_incidence
#print axioms Poincare4D.H2R5.h2TargetR3_of_h2TargetR21
#print axioms Poincare4D.H2R5.h1_h2_chainR21
#print axioms Poincare4D.H2R5.classToTailTargetR21_of_literal
