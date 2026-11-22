import R11FCanonicalUse
import R11FTransportModel
import R11FReturnedInterior
import R11FXPerimeter
import R11FPerimeter
import Lean

open Lean Elab Command

private def requireOwner (env : Environment) (name module : Name) : CommandElabM Unit := do
  let some idx := env.getModuleIdxFor? name | throwError "Declaration missing: {name}"
  unless env.header.moduleNames[idx.toNat]! == module do
    throwError "{name} must come from {module}"

private def requireBodyDependency (env : Environment) (name dependency : Name) : CommandElabM Unit := do
  let some decl := env.find? name | throwError "Declaration missing: {name}"
  let some body := decl.value? (allowOpaque := true) | throwError "Body missing: {name}"
  unless body.getUsedConstants.contains dependency do
    throwError "{name} must use {dependency}"

run_cmd do
  let env := (← getEnv).setExporting false
  let owners : Array Name := #[`R11FCanonical,`R11FCanonicalH5,`R11FCanonicalUse,
    `R11FActiveModel,`R11FModelLift,`R11FEndpoint,`R11FReferenceGerm,`R11FBoundaryRead,
    `R11FOpenTube,`R11FBTubes,`R11FEdgeGerm,`R11FPerimeter,`R11FMarkedFit,`R11FFitEquiv,
    `R11FXKept,`R11FXTubes,`R11FXPerimeter,`R11FModelFit,`R11FTransportModel,`R11FReturnedInterior]
  let known : Array Name := #[`Classical.choice,`Quot.sound,`propext]
  let mut roots : Array Name := #[]
  for owner in owners do
    let some idx := env.header.moduleNames.idxOf? owner | throwError "Module missing: {owner}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "No declarations in {owner}"
    for name in names do
      let some ci := env.find? name | throwError "Owned declaration missing: {name}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Disallowed owned declaration: {name}"
    roots := roots ++ names
    liftIO <| IO.println s!"MODULE {owner} {names.size}"
  for (name, owner) in #[
    (`Poincare4D.R11F.actualActiveReturns_iff,`R11FCanonical),
    (`Poincare4D.R11F.canonical_h5_of_leaves,`R11FCanonicalH5),
    (`Poincare4D.R11F.activeMarkedModel_nonempty,`R11FActiveModel),
    (`Poincare4D.R11F.activeAmbientModel_nonempty,`R11FModelLift),
    (`Poincare4D.R11F.active_local_and_honest_belt_model,`R11FModelFit),
    (`Poincare4D.R11F.verticalBeltModel_nonempty,`R11FTransportModel),
    (`Poincare4D.R11F.returnedInterior_nonempty,`R11FReturnedInterior),
    (`Poincare4D.R11F.canonicalB_open_returned_product,`R11FReturnedInterior),
    (`Poincare4D.R11F.canonicalX_open_returned_product,`R11FReturnedInterior),
    (`Poincare4D.R11F.canonicalX_descending_edge_germ,`R11FXTubes),
    (`Poincare4D.R11F.canonicalX_outer_finite_germ_cover,`R11FXPerimeter),
    (`Poincare4D.R11F.canonicalX_honest_outer_finite_germ_cover,`R11FXPerimeter),
    (`Poincare4D.R11F.canonicalAtlas,`R11FCanonicalUse),
    (`Poincare4D.R11F.canonicalFrozenBelts_empty,`R11FCanonicalUse),
    (`Poincare4D.R11F.canonicalOriginalBPair_same,`R11FEndpoint),
    (`Poincare4D.R11F.canonicalX_endpoint_signs,`R11FEndpoint),
    (`Poincare4D.R11F.canonicalB_outer_finite_germ_cover,`R11FPerimeter),
    (`Poincare4D.R11F.canonicalB_fit_iff_marked,`R11FFitEquiv),
    (`Poincare4D.R11F.canonicalX_fit_iff_marked,`R11FFitEquiv),
    (`Poincare4D.R11F.canonicalX_kept_off_glued_disk,`R11FXKept)] do
    requireOwner env name owner
  let some h4 := env.find? `Poincare4D.R11F.CanonicalReturns.h4 | throwError "Missing H4 projection"
  unless h4.type.getUsedConstants.contains `Poincare4D.R10F.H4R4.H4Output do
    throwError "Canonical return must use canonical retained R4 H4"
  requireBodyDependency env `Poincare4D.R11F.canonicalB_glued_read `Poincare4D.R11F.bDisk_contacts_of_return
  requireBodyDependency env `Poincare4D.R11F.canonicalX_glued_read `Poincare4D.R11F.xDisk_contacts_of_return
  requireBodyDependency env `Poincare4D.R11F.canonicalFrozenBelts_empty
    `Poincare4D.R11F.frozen_belts_active_b_impossible
  let mut pending := roots.toList
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    unless seen.contains name do
      seen := seen.insert name
      let some ci := env.find? name | throwError "Closure constant missing: {name}"
      pending := ci.type.getUsedConstants.toList ++ pending
      if let some val := ci.value? (allowOpaque := true) then
        pending := val.getUsedConstants.toList ++ pending
      match ci with
      | .inductInfo v => pending := v.all ++ v.ctors ++ pending
      | .recInfo v =>
        for rule in v.rules do
          pending := rule.ctor :: (rule.rhs.getUsedConstants.toList ++ pending)
      | .axiomInfo _ =>
        unless known.contains name do throwError "Disallowed closure axiom: {name}"
        axioms := axioms.insert name
      | _ => pure ()
  liftIO <| IO.println s!"OWNED {roots.size}; CLOSURE {seen.size}; AXIOMS {axioms.toArray}"
  liftIO <| IO.println "R11F_CONTINUATION2_THROWING_PASS"
