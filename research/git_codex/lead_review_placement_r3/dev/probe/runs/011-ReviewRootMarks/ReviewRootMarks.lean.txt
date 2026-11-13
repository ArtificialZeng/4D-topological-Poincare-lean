import PlacementProjectionR3
import Lean
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContinuousMap
namespace PlacementR3ReviewRootMarks
open Poincare4D FiniteBranchingPlumbingTower PlacementContractR3

-- Candidate attaching uses the historical uncorrected outerMark.
theorem raw_root_formula (T : LevelTree) (a : CoreCassonTarget.OpenAttachingRegion T) :
    CoreCassonTarget.rootOpenMark T a =
      InfiniteBranchingPlumbingTower.wholeInclusion T 0
        (FiniteBranchingPlumbingTower.frontierInclusion T 0
          ⟨rootVertex T,FiniteKinkPlumbing.outerMark (T.sign 0 (rootVertex T)) (fullParameter _ a)⟩) := rfl

-- TowerConsumer's historical finite interface instead uses correctedMark.
theorem consumer_root_formula (T : LevelTree) (a : RootTorus T) :
    Consumers.rootAttaching T 5 a =
      Consumers.stepTo T 5 (Consumers.rootInclusion T
        (FiniteKinkPlumbing.outerMark (T.sign 0 (rootVertex T))
          (FiniteCorrectedOuterMark.markingTwist (T.sign 0 (rootVertex T)) a))) := rfl

-- The corrected finite realization has the prescribed standardMark parameters.
theorem defining_root_formula {T : LevelTree} (D : SBDefiningData T) (n : ℕ) (a : RootTorus T) :
    D.finitePoint n (PlacementContractR3.rootMark T n a) = D.closedAttaching a := by
  change D.q (D.finiteModel n (PlacementContractR3.rootMark T n a)).val = D.q (standardMark _ a)
  rw [D.finite_root]
end PlacementR3ReviewRootMarks

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending : Array Name := #[`PlacementR3ReviewRootMarks.raw_root_formula, `PlacementR3ReviewRootMarks.consumer_root_formula, `PlacementR3ReviewRootMarks.defining_root_formula]
  let modules : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let ns := env.header.moduleData[i]!.constNames
        if ns.isEmpty then throwError "Empty gate module {m}"
        pending := pending ++ ns
    unless found do throwError "Missing gate module {m}"
  if pending.isEmpty then throwError "Vacuous closure gate"
  let rootCount := pending.size
  let initialRoots := pending
  let mut seen : Std.HashSet Name := {}
  let mut ax : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "UNKNOWN_CONSTANT_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then
        throwError "Unsafe/partial closure constant {n}"
      if initialRoots.contains n && (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Root has implementedBy {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Nonstandard closure axiom {n}"
        ax := ax.insert n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
      | _ => pure ()
  liftIO <| IO.println s!"REVIEW_CLOSURE_UNKNOWN_CHECK_PASS roots={rootCount} constants={seen.size} axioms={ax.size}"
