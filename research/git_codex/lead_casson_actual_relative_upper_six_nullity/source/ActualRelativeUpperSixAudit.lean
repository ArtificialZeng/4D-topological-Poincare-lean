import ActualRelativeUpperSixNullity
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace Poincare4D.ActualMitosis
open Lean Elab Command Set
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (Stage Spines stageMap blockIn physicalBoundary lowerSpine)
open Thm51Rows34 (InternalTower)
open FiniteKinkMarkedAttachment (parentInclusion childInclusion)
open CassonDesignRealization.ArbitraryTree (region)
open AdjunctionGroupGeneration

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let check (n m : Name) (stx : TSyntax `term) : CommandElabM Unit := do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected declaration origin {n}"
    let some ci := env.find? n | throwError "Missing declaration {n}"
    unless (← liftTermElabM do
      let expected ← Term.elabType stx
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected type for {n}"
      Meta.isDefEq ci.type expected) do
      throwError "Exact type mismatch for {n}: {ci.type}"
    logInfo m!"EXACT_TYPE_PASS {n}"
  check ``branchSet_five `ActualUpperBranch (← `(
    ∀ (T : LevelTree) (v : Vertex T 6), branchSet T v 5 = upperSix T v))
  check ``branch_subset_region `ActualUpperBranch (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (k : ℕ) (x : Branch T v k), x.val.val ∈ region T 6 v))
  check ``branchStep_val `ActualUpperBranch (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (k : ℕ) (x : Branch T v k),
      (branchStep T v k x).val = stageMap T (Nat.le_succ (6+k)) x.val))
  check ``branchRootHomeomorph_apply `ActualUpperBranch (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (p : FiniteKinkPlumbing.Space (T.sign 6 v)),
      branchRootHomeomorph T v p = branchBlock T v (le_refl 0) ⟨v,rfl⟩ p))
  check ``branchSuccessorHomeomorph `ActualUpperBranchAdjunction (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (k : ℕ), BranchAdjunction T v k ≃ₜ Branch T v (k+1)))
  check ``branchSuccessorHomeomorph_parent `ActualUpperBranchAdjunction (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (k : ℕ) (x : Branch T v k),
      branchSuccessorHomeomorph T v k
        (parentInclusion (branchSign T v k) (branchReparamAttach T v k) x) = branchStep T v k x))
  check ``branchSuccessorHomeomorph_child `ActualUpperBranchAdjunction (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (k : ℕ) (w : BranchVertex T v (k+1))
      (p : FiniteKinkPlumbing.Space (branchSign T v k w)),
      branchSuccessorHomeomorph T v k
        (childInclusion (branchSign T v k) (branchReparamAttach T v k) w p) =
        branchBlock T v (le_refl (k+1)) w p))
  check ``branchDisk_val `ActualUpperBranchKill (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) {k : ℕ} (w : BranchVertex T v k)
      (i : Fin (T.kinkCount (6+k) w.val)) (p : ClosedCell 2),
      (branchDisk T v w i p).val = ActualCorrectedFrontier.childDisk T (6+k)
        ((T.children (6+k)).symm ⟨w.val,i⟩) p))
  check ``branchDisk_boundary `ActualUpperBranchKill (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) {k : ℕ} (w : BranchVertex T v k)
      (i : Fin (T.kinkCount (6+k) w.val)) (s : CellBoundary 2),
      branchDisk T v w i (cellBoundaryInclusion 2 s) =
        branchStep T v k (branchBlock T v (le_refl k) w
          (FiniteKinkGeneratorTubes.coreCircle (T.sign (6+k) w.val) i
            (BoundaryTubeMarking.boundaryCircleHomeomorph s)))))
  check ``branchFrontier_nullhomotopic `ActualUpperBranchKill (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) {k : ℕ} (w : BranchVertex T v k),
      ((branchStep T v k).comp (branchBlock T v (le_refl k) w)).Nullhomotopic))
  check ``branchStep_killsPi1 `ActualUpperBranchKill (← `(
    ∀ (T : LevelTree) (v : Vertex T 6) (k : ℕ), KillsPi1 (branchStep T v k)))
  check ``placedUpperSixInclusion_val `ActualRelativeUpperSixNullity (← `(
    ∀ {Q T : LevelTree} (I : InternalTower Q 5 T 12) (S : Spines Q 5) (D : Spines T 12)
      (hA : I.Agreement S D 3 (by decide) (by decide)) (v : Vertex T 6) (x : placedUpperSix I v),
      (placedUpperSixInclusion I S D hA v x).val = x.val))
  check ``placedUpperSix_killsPi1_in_branch `ActualRelativeUpperSixNullity (← `(
    ∀ {Q T : LevelTree} (I : InternalTower Q 5 T 12) (v : Vertex T 6),
      KillsPi1 (placedUpperSixToBranch I v)))
  check ``placedUpperSixInclusion_factor `ActualRelativeUpperSixNullity (← `(
    ∀ {Q T : LevelTree} (I : InternalTower Q 5 T 12) (S : Spines Q 5) (D : Spines T 12)
      (hA : I.Agreement S D 3 (by decide) (by decide)) (v : Vertex T 6),
      placedUpperSixInclusion I S D hA v =
        (branchIntoProtected I S D hA v).comp (placedUpperSixToBranch I v)))
  check ``placedUpperSix_killsPi1 `ActualRelativeUpperSixNullity (← `(
    ∀ {Q T : LevelTree} (I : InternalTower Q 5 T 12) (S : Spines Q 5) (D : Spines T 12)
      (hA : I.Agreement S D 3 (by decide) (by decide)) (v : Vertex T 6),
      KillsPi1 (show C(placedUpperSix I v,↥(physicalBoundary Q 5 ∪ lowerSpine S ⟨3,by decide⟩)ᶜ)
        from placedUpperSixInclusion I S D hA v)))

  let owned := #[`ActualUpperBranch, `ActualUpperBranchAdjunction, `ActualUpperBranchKill, `ActualRelativeUpperSixNullity]
  let mut roots : Array Name := #[]
  for m in owned do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {m}"
    if data.constNames.isEmpty then throwError "Missing owned declarations in {m}"
    for n in data.constNames do
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
        throwError "Unexpected declaration origin {n}"
      let some ci := env.find? n | throwError "Unresolved owned declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Rejected owned declaration {n}"
    roots := roots ++ data.constNames
    logInfo m!"OWNED_MODULE {m} declarations={data.constNames.size}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unresolved closure declaration {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Rejected closure declaration {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Unexpected axiom {n}"
        axioms := axioms.insert n
      let values := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match ci with
        | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all ++ v.rules.map RecursorRule.ctor
        | _ => []
      for d in structural do
        unless seen.contains d do pending := pending.push d
      for e in values.push ci.type do
        for d in e.getUsedConstants do
          unless seen.contains d do pending := pending.push d
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toList}"
  for (m,n) in #[
      (`R34Row4, ``InternalTower),
      (`R34Row4, ``InternalTower.Agreement),
      (`CorrectedStageR3, ``blockIn),
      (`CorrectedStageR3, ``stageMap),
      (`ActualMitosisUpperComponents, ``upperAncestor),
      (`ActualMitosisUpperComponents, ``upperSix),
      (`ActualMitosisUpperComponents, ``placedUpperSix),
      (`ActualMitosisUpperComponents, ``region_subset_upperAncestor),
      (`ActualMitosisUpperComponents, ``rootOuter_not_mem_firstLevel),
      (`ActualMitosisUpperComponents, ``lowerFourSpine_avoids_upperLevel),
      (`ActualCorrectedFrontierNullity, ``ActualCorrectedFrontier.childDisk_at_port_boundary),
      (`ActualCorrectedStageAdjunction, ``ActualCorrectedFrontier.old_eq_child_iff),
      (`ActualCorrectedStageAdjunction, ``ActualCorrectedFrontier.successorHomeomorph_parent),
      (`ActualCorrectedStageAdjunction, ``ActualCorrectedFrontier.successorHomeomorph_child),
      (`Poincare4D.FinitePinchedNullity, ``FinitePinchedNullity.nullhomotopic_of_circle_nullhomotopic),
      (`Poincare4D.FiniteAdjunctionGroupGeneration, ``killsPi1_finiteMarkedAttachment)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  for n in #[`Poincare4D.ActualCorrectedFrontier.stageMap_killsPi1,
      `Poincare4D.ActualCorrectedFrontier.frontierBlock_nullhomotopic,
      `Poincare4D.BranchingWholeStageKill.step_killsPi1] do
    if seen.contains n then throwError "Unexpected ambient-stage contraction {n}"
  logInfo m!"ActualRelativeUpperSixAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms branchSuccessorHomeomorph
#print axioms branchFrontier_nullhomotopic
#print axioms branchStep_killsPi1
#print axioms placedUpperSix_killsPi1

end Poincare4D.ActualMitosis
