import B7APinnedUnary
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Poincare4D
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex)
open Poincare4D.PlacementContractR3 (GeometricTower correctedCalibration)
open Poincare4D.SmoothStageLead (unaryTree unarySeam)
open Poincare4D.Thm51Rows34.R2 (BlockPin)

#check (B7A.unaryCanonicalTower : GeometricTower unaryTree 1)
#check (fun (d : Fin 2) (v : Vertex unaryTree d.val) => (rfl : unaryTree.kinkCount d.val v = 1))
#check (rfl : B7A.unaryCanonicalTower.calibration = correctedCalibration)
#check (rfl : B7A.unaryCanonicalTower.spines = SpinesR3Assembly.finiteSpines unaryTree 1)
#check (rfl : B7A.unaryCanonicalTower.smoothStage = B7A.unaryCanonicalStage)
#check (B7A.unaryCanonicalTower_blockPin : BlockPin B7A.unaryCanonicalTower)
#check (B7A.not_nonempty_subTower_unaryCanonicalTower :
  ¬ Nonempty (Row4Design.SubTower (m := 0) B7A.unaryCanonicalTower (B7A.seamRootPort unarySeam)))
#check (rfl : Row4Design.subTowerTarget =
  (∀ (Q : LevelTree) (m : ℕ) (G : GeometricTower Q (m + 1)), BlockPin G →
    ∀ a : PortIndex Q 0, Nonempty (Row4Design.SubTower G a)))
#check (B7A.not_subTowerTarget : ¬ Row4Design.subTowerTarget)
#print axioms B7A.not_subTowerTarget

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mod := `B7APinnedUnary
  let some idx := env.header.moduleNames.idxOf? mod
    | throwError "Missing proof module {mod}"
  let owned := env.header.moduleData[idx]!.constNames
  let target := `Poincare4D.B7A.not_subTowerTarget
  let roots := #[`Poincare4D.B7A.unaryCanonicalTower, `Poincare4D.B7A.unaryCanonicalTower_blockPin,
    `Poincare4D.B7A.not_nonempty_subTower_unaryCanonicalTower, target]
  unless roots.all owned.contains do throwError "Missing an owned result in {mod}"
  let some (.thmInfo _) := env.find? target | throwError "Expected frozen target negation as a theorem"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden owned declaration {n}"
    let axioms ← collectAxioms n
    unless axioms.all allowed.contains do throwError "Forbidden transitive axioms for {n}: {axioms}"
    logInfo m!"{n}: {axioms}"
  let provenance := #[
    (`Poincare4D.PlacementContractR3.correctedCalibration, `PlacementSuppliersR3),
    (`Poincare4D.SpinesR3Assembly.finiteSpines, `SpinesR3Instances),
    (`Poincare4D.SpinesR3Assembly.finiteSpines_block, `SpinesR3Instances),
    (`Poincare4D.SmoothStageLead.unaryTree, `SmoothStageSanity),
    (`Poincare4D.SmoothStageLead.unarySeam, `SmoothStageSanity),
    (`Poincare4D.B7A.not_smoothEmbedding4_of_exact_branch_range, `B7ACanonicalRange),
    (`Poincare4D.B7A.unaryCanonicalStage, `B7ACanonicalUnary),
    (`Poincare4D.B7A.unary_not_smoothEmbedding4_of_exact_branch_range, `B7ACanonicalUnary),
    (`Poincare4D.Row4Design.subTowerTarget, `R4DStatements),
    (`Poincare4D.Row4Design.SubTower.range_eq, `R4DStatements),
    (`Poincare4D.Row4Design.SubTower.smooth, `R4DStatements)]
  for (n, supplier) in provenance do
    let some i := env.getModuleIdxFor? n | throwError "Missing supplier declaration {n}"
    unless env.header.moduleNames[i.toNat]! == supplier do
      throwError "Wrong source module for {n}, expected {supplier}"
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Missing dependency {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Forbidden safety flag in dependency {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Forbidden axiom in closure {n}"
        axioms := axioms.insert n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for rule in v.rules do pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  for (n, _) in provenance do
    unless seen.contains n do throwError "Required dependency absent from closure: {n}"
  unless allowed.all axioms.contains do throwError "Unexpected closure axiom set {axioms.toArray}"
  logInfo m!"B7A_PINNED_UNARY_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.size}"
