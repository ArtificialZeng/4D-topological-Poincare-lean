import R11FSanity
import R11FPort
import Lean

open Lean Elab Command

private def requireDependency (env : Environment) (decl dependency : Name) :
    CommandElabM Unit := do
  let some d := env.find? decl | throwError "Missing required declaration {decl}"
  let some v := d.value? (allowOpaque := true) | throwError "No body available for {decl}"
  unless v.getUsedConstants.contains dependency do
    throwError "Missing direct dependency {dependency} in {decl}"

/-- The compiler can lift proof arguments out of definitions. Check the
same-module closure as well as their direct body references. -/
private def requireOwnedDependency (env : Environment) (root dependency : Name) :
    CommandElabM Unit := do
  let mod := env.getModuleIdxFor? root
  let mut todo : List Name := [root]
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if n == dependency then return
    if env.getModuleIdxFor? n == mod && !seen.contains n then
      seen := seen.insert n
      let some d := env.find? n | throwError "Missing dependency node {n}"
      if let some v := d.value? (allowOpaque := true) then
        todo := v.getUsedConstants.toList ++ todo
  throwError "Missing dependency {dependency} in {root}"

run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Array Name := #[`R11FGeometry, `R11FLocal, `R11FLeaves, `R11FFrame, `R11FModel,
    `R11FAnnulus, `R11FGlue, `R11FActualDisk, `R11FSanity, `R11FRefutation, `R11FLeavesR2,
    `R11FFrameR2, `R11FPort]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut roots : Array Name := #[]
  for mod in owned do
    let some i := env.header.moduleNames.idxOf? mod | throwError "Missing module {mod}"
    let names := env.header.moduleData[i]!.constNames
    if names.isEmpty then throwError "Empty module {mod}"
    for name in names do
      let some ci := env.find? name | throwError "Missing declaration {name}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Disallowed owned declaration {name}"
    roots := roots ++ names
    liftIO <| IO.println s!"MODULE {mod} {names.size}"
  let requiredOwners : Array (Name × Name) := #[
    (`Poincare4D.R11F.bMarkedDiskLeaf, `R11FLeaves),
    (`Poincare4D.R11F.xMarkedDiskLeaf, `R11FLeaves),
    (`Poincare4D.R11F.simultaneousDisksLeaf, `R11FLeaves),
    (`Poincare4D.R11F.compatibleExtensionsLeaf, `R11FLeaves),
    (`Poincare4D.R11F.finalBeltsLeaf, `R11FLeaves),
    (`Poincare4D.R11F.h5TargetAtR4_of_leaves, `R11FFrame),
    (`Poincare4D.R11F.model_marked_disk_embedded, `R11FSanity),
    (`Poincare4D.R11F.model_pair_removed, `R11FSanity),
    (`Poincare4D.R11F.bPair_physical_distinct, `R11FSanity),
    (`Poincare4D.R11F.xPair_physical_distinct, `R11FSanity),
    (`Poincare4D.R11F.actual_returned_mark_nonconstant, `R11FSanity),
    (`Poincare4D.R11F.actualB_disk_embedded, `R11FActualDisk),
    (`Poincare4D.R11F.actualX_disk_embedded, `R11FActualDisk),
    (`Poincare4D.R11F.actualB_disk_contacts, `R11FActualDisk),
    (`Poincare4D.R11F.actualX_disk_contacts, `R11FActualDisk),
    (`Poincare4D.R11F.original_b_extension_moves_hit, `R11FSanity),
    (`Poincare4D.R11F.original_x_extension_moves_hit, `R11FSanity),
    (`Poincare4D.R11F.frozen_belts_active_b_impossible, `R11FRefutation),
    (`Poincare4D.R11F.frozen_h5_active_b_impossible, `R11FRefutation),
    (`Poincare4D.R11F.frozen_h5_forces_b_empty, `R11FRefutation),
    (`Poincare4D.R11F.R2.finalBeltsLeaf, `R11FLeavesR2),
    (`Poincare4D.R11F.R2.h5TargetAt_of_leaves, `R11FFrameR2),
    (`Poincare4D.R11F.R2.H5Output.portH5, `R11FPort)]
  for (decl, mod) in requiredOwners do
    let some i := env.getModuleIdxFor? decl | throwError "Missing expected declaration {decl}"
    unless env.header.moduleNames[i.toNat]! == mod do throwError "Wrong owner of {decl}"
  let frame := `Poincare4D.R11F.h5TargetAtR4_of_leaves
  let some frameDecl := env.find? frame | throwError "Missing frame"
  for n in #[`Poincare4D.R11F.SelectedDisks, `Poincare4D.R11F.CompatibleExtensions,
      `Poincare4D.R11F.finalBeltsLeaf, `Poincare4D.H456.H5TargetAtR4] do
    unless frameDecl.type.getUsedConstants.contains n do throwError "Frame type is missing {n}"
  requireDependency env frame `Poincare4D.H456.h5_assemblyR4
  requireDependency env `Poincare4D.R11F.returnedCore_at_root
    `Poincare4D.ThreadingContract.FramedTower.frame_root
  requireOwnedDependency env `Poincare4D.R11F.actualB_disk_contacts `Poincare4D.R11F.CoreShadowInput.glue_contacts
  requireOwnedDependency env `Poincare4D.R11F.actualX_disk_contacts `Poincare4D.R11F.CoreShadowInput.glue_contacts
  requireDependency env `Poincare4D.R11F.bZeroIndex_isEmpty `Poincare4D.H3.no_B0_towerR4
  requireDependency env `Poincare4D.R11F.returned_full_mark `Poincare4D.ThreadingContract.ReturnedHandle.exact_return_frame
  requireDependency env `Poincare4D.R11F.pairMove_nonempty
    `Poincare4D.ActualCompactChartTopExtension.compactChartTopExtensionTarget_holds
  requireDependency env `Poincare4D.R11F.pairMove_nonempty
    `Poincare4D.CoreReembedding.WhitneyIsotopyDiffeomorph.exists_whitney_diffeomorph
  requireOwnedDependency env `Poincare4D.R11F.makeBMoves `Poincare4D.R11F.pairMove_nonempty
  requireOwnedDependency env `Poincare4D.R11F.makeXMoves `Poincare4D.R11F.pairMove_nonempty
  let repaired := `Poincare4D.R11F.R2.h5TargetAt_of_leaves
  let some repairedDecl := env.find? repaired | throwError "Missing repaired frame"
  for n in #[`Poincare4D.R11F.SelectedDisks, `Poincare4D.R11F.CompatibleExtensions,
      `Poincare4D.R11F.R2.finalBeltsLeaf, `Poincare4D.R11F.R2.H5TargetAt] do
    unless repairedDecl.type.getUsedConstants.contains n do throwError "Repaired frame type is missing {n}"
  requireOwnedDependency env `Poincare4D.R11F.frozen_h5_active_b_impossible
    `Poincare4D.H3.FinalBeltDataR4.whitney_fixes_a
  requireOwnedDependency env `Poincare4D.R11F.frozen_h5_active_b_impossible
    `Poincare4D.H3.OneMoveActionR4.offB
  let mut seen : Std.HashSet Name := {}
  let mut axiomNames : Std.HashSet Name := {}
  let mut todo := roots.toList
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown transitive declaration {n}"
      todo := ci.type.getUsedConstants.toList ++ todo
      if let some val := ci.value? (allowOpaque := true) then
        todo := val.getUsedConstants.toList ++ todo
      match ci with
      | .inductInfo v => todo := v.all ++ v.ctors ++ todo
      | .recInfo v =>
        for rule in v.rules do
          todo := rule.ctor :: (rule.rhs.getUsedConstants.toList ++ todo)
      | .axiomInfo _ =>
        unless allowed.contains n do throwError "Disallowed transitive axiom {n}"
        axiomNames := axiomNames.insert n
      | _ => pure ()
  liftIO <| IO.println s!"OWNED {roots.size}; CLOSURE {seen.size}; AXIOMS {axiomNames.toArray}"
  liftIO <| IO.println "R11F_THROWING_AUDIT_PASS"
