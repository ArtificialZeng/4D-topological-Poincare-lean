import S10R4OldExportObstruction
import S10R4Export
import S10R4ExportSanity
import Lean

/-! LEAD-CL-S10-EXPORT-R4 throwing audit: every owned declaration, and a closure walk
over every owned root that throws on an unknown constant. -/
open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabTerm stx none
      let info ← getConstInfo n
      unless ← Meta.isDefEq info.type expected do throwError "exact type mismatch: {n}"
    check `Poincare4D.S10R4.Sanity.allPointTangentVariant_false
      (← `(¬ Poincare4D.S10R4.Sanity.allPointTangentVariant))
    check `Poincare4D.S10R4.Sanity.canonicalPresentationR4_nonempty
      (← `(Nonempty (Poincare4D.S10R4.CanonicalPresentationR4
        (⊤ : TopologicalSpace.Opens Poincare4D.Sphere4))))
  liftIO <| IO.println "EXACT_TYPES PASS"
  let env := (← getEnv).setExporting false
  let ownedModules : Array Name :=
    #[`S10R4OldExportObstruction,`S10R4ExportTarget,`S10R4Export,`S10R4ExportSanity]
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  for n in #[`Poincare4D.S10R4.chunkExportTarget, `Poincare4D.S10R4.chunkProvenanceTarget,
      `Poincare4D.S10R4.emptySideTarget, `Poincare4D.S10R4.classToTailTarget,
      `Poincare4D.S10R4.H2ExportTargetR4,
      `Poincare4D.S10R4.ExchangedBoundaryIdentificationTargetR4] do
    match env.find? n with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Frozen statement is not a definition: {n}"
    if (env.find? (n.appendAfter "_holds")).isSome then
      throwError "Unexpected proof of an open statement: {n}"
  -- The conditional transfer must conclude False and must take a CornerGerm.
  match env.find? `Poincare4D.S10R4.old_export_corner_germ_false with
  | some ci =>
    unless ci.type.getUsedConstants.contains `Poincare4D.S10R4.CornerGerm do
      throwError "transfer theorem lost its CornerGerm hypothesis"
    unless ci.type.getUsedConstants.contains `False do
      throwError "transfer theorem does not conclude False"
  | none => throwError "missing transfer theorem"
  liftIO <| IO.println "FROZEN_DEFINITIONS_OPEN_STATUS_AND_TRANSFER_SHAPE PASS"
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

#print axioms Poincare4D.S10R4.old_export_corner_germ_false
#print axioms Poincare4D.S10R4.Sanity.allPointTangentVariant_false
#print axioms Poincare4D.S10R4.Sanity.noHandlesExport
