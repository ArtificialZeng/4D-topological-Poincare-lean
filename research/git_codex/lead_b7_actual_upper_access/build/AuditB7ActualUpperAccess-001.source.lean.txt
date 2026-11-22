import B7ActualUpperAccess
import Lean

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set
open scoped ContinuousMap
open Poincare4D B7UpperAccess
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex rootVertex childCount)
open PlacementContractR3 (Stage GeometricTower blockIn lowerSpine)
open Row4Design (theorem41Strong branchSet)
open SmoothStageLead (StageBase SeamIndex SeamCollar)
open Thm51Rows34 (SpineComplement upperPart linkingCircle one)
open Thm51Rows34.R2 (BlockPin ComponentAccess basedUpperImage)

#check (actualUpperAccess :
  ∀ (h41 : theorem41Strong) (Q : LevelTree) (G : GeometricTower Q 3)
    (pin : BlockPin G) (B : StageBase Q 3) (C : ∀ s : SeamIndex Q 3, SeamCollar B s)
    (lam : PortIndex Q 0 → ℝ) (hpos : ∀ a, 0 < lam a) (hlt : ∀ a, lam a < 1),
    ∃ W : Witness ⟨h41, G, pin, B, C, lam, hpos, hlt⟩,
      (∀ (a : PortIndex Q 0) (γ : Path (W.new.anchor a) (W.new.anchor a)),
        W.newAccess.loopClass a γ = W.oldAccess.loopClass a
          ((γ.map W.comparison.continuous).cast (W.comparison_anchor a) (W.comparison_anchor a))) ∧
      basedUpperImage W.newAccess ≤ basedUpperImage W.oldAccess)

section
variable {Q : LevelTree} (I : Input Q) (a : PortIndex Q 0)

example : oldPiece Q a = branchSet Q 2 a := rfl

example : newUpper I = ⋃ a : PortIndex Q 0,
    range ((B7BBranch.theorem42AdjustedChildFamily I.h41 I.G I.pin I.C I.lam I.hpos I.hlt).child a).map :=
  rfl

example : joint Q a = blockIn Q 3 0 (Nat.zero_le _) a.1
    (CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 a.1)
      (fun k => childCount Q 0 ⟨a.1,k⟩) a.2
      ((FiniteOuterCoordinates.circleCoordinate _).symm (0 : DifferentialGeometry.Topology.loopCircle),
        GlobalPlumbingCore.normalZero)) := rfl

#check (rootBlock_mem_spine_iff I :
  ∀ (v : Vertex Q 0) (z : FiniteKinkPlumbing.Space (Q.sign 0 v)),
    blockIn Q 3 0 (Nat.zero_le _) v z ∈ lowerSpine I.G.spines 0 ↔
      z ∈ FiniteKinkRetraction.coreSet (Q.sign 0 v))

#check (sharedWhisker I a :
  Nonempty (Path (⟨linkingCircle Q 3 0 (Nat.zero_le _) (rootVertex Q) one, rootBase_off I⟩ :
      SpineComplement I.G.spines 0)
    ⟨joint Q a, oldPiece_off I a (joint_mem_oldPiece Q a)⟩))

variable (W : Witness I)
example : W.base.val = linkingCircle Q 3 0 (Nat.zero_le _) (rootVertex Q) one := rfl
example : W.oldAccess.Components = PortIndex Q 0 := rfl
example : W.newAccess.Components = PortIndex Q 0 := rfl
example : (W.oldAccess.anchor a).val = joint Q a := W.old.anchor_eq a
example : (W.newAccess.anchor a).val = joint Q a := W.new.anchor_eq a

example (x : ↥(upperPart Q 3)) : (W.oldMap x).val = x.val := rfl
example (x : ↥(newUpper I)) : (W.newMap x).val = x.val := rfl
example (x : ↥(newUpper I)) : (W.comparison x).val = x.val := rfl

#check (W.whisker_eq a : W.newAccess.whisker a =
  (W.oldAccess.whisker a).cast rfl (W.map_anchor a))

#check (W.comparison_component :
  ∀ x : ↥(newUpper I), W.oldAccess.component (W.comparison x) = W.newAccess.component x)

#check (W.loopClass_eq a :
  ∀ γ : Path (W.newAccess.anchor a) (W.newAccess.anchor a),
    W.newAccess.loopClass a γ = W.oldAccess.loopClass a
      ((γ.map W.comparison.continuous).cast (W.comparison_anchor a) (W.comparison_anchor a)))
end

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut owned := #[]
  for mod in #[`B7UpperAccessTarget, `B7UpperGeometry, `B7UpperComponents, `B7ActualUpperAccess] do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing proof module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  let ns := `Poincare4D.B7UpperAccess
  for n in #[`actualUpperAccessTarget, `actualUpperAccess, `actualWitness, `sharedWhisker,
      `joint_mem_oldPiece, `joint_mem_newPiece, `oldUpper_off, `newUpper_off,
      `portAccessOfPieces, `Witness.loopClass_eq, `Witness.basedUpperImage_le] do
    unless owned.contains (ns ++ n) do throwError "Missing owned result {n}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden owned declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden transitive axioms for {n}: {axs}"
  let provenance := #[
    (`Poincare4D.B7BBranch.theorem42AdjustedChildFamily, `B7AdjustedChildFamily),
    (`Poincare4D.B7BBranch.AdjustedChild.root_eq, `B7AdjustedChild),
    (`Poincare4D.B7A.into_range, `B7AMap),
    (`Poincare4D.B7A.into_rootMark_eq, `B7TopologicalSubTower),
    (`Poincare4D.B7A.into_mem_region, `B7ASpines),
    (`Poincare4D.B7A.root_core_not_region, `B7ASpines),
    (`Poincare4D.ActualLowSpinePi1Proof.block_path_pushoff, `BlockFlatPieces),
    (`Poincare4D.ActualLowSpinePi1Proof.outside_core_iff, `BlockFlatPieces),
    (`Poincare4D.FiniteKinkAttachmentPaths.blockPathConnected, `Poincare4D.FiniteKinkAttachmentPaths),
    (`Poincare4D.CassonDesignRealization.ArbitraryTree.node_trace,
      `Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions),
    (`Poincare4D.Thm51Rows34.R2.ComponentAccess.loopClass, `R34Row4R2),
    (`Poincare4D.Thm51Rows34.R2.basedUpperImage, `R34Row4R2)]
  for (n, supplier) in provenance do
    let some i := env.getModuleIdxFor? n | throwError "Missing supplier {n}"
    unless env.header.moduleNames[i.toNat]! == supplier do
      throwError "Wrong source module for {n}, expected {supplier}"
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axs : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Missing dependency {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Forbidden safety flag in dependency {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Forbidden axiom in closure {n}"
        axs := axs.insert n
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
  unless allowed.all axs.contains do throwError "Unexpected closure axiom set {axs.toArray}"
  logInfo m!"B7_ACTUAL_UPPER_ACCESS_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axs.toArray}"

#print axioms Poincare4D.B7UpperAccess.actualUpperAccess
#print axioms Poincare4D.B7UpperAccess.actualWitness
#print axioms Poincare4D.B7UpperAccess.Witness.loopClass_eq
