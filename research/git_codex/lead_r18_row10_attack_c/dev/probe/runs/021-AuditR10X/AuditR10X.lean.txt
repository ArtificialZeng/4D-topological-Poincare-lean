import R10XRefuteCF
import R10XRefuteJ
import R10XRefuteBind
import R10XSurvivingProbes
import R10XTaperedFrameR2
import R10XRepairsR2
import Lean

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace Poincare4D.R10X.Audit

open Lean Elab Command
open Poincare4D.R10X

-- Explicit `#print axioms` of every finding, surviving probe theorem, and R2 repair
#print axioms pinchedRepairedFramedTower_closedFrame_empty
#print axioms pinchedRepairedFramedTower_row10Target_false
#print axioms unary_pinched_closedFrame_empty
#print axioms unaryPos_pinched_closedFrame_empty
#print axioms binaryMixed_pinched_closedFrame_empty

#print axioms canonical_closedFrame_extra_boundary_point
#print axioms canonical_repairedBallIteration_empty
#print axioms canonical_row10Target_false
#print axioms unary_canonical_repairedBallIteration_empty
#print axioms unaryPos_canonical_repairedBallIteration_empty
#print axioms binaryMixed_canonical_repairedBallIteration_empty

#print axioms exists_narrowed_meeting_fullCollarBinding_empty
#print axioms exists_narrowed_meeting_on_repairedPlacement_empty

#print axioms truncatedAfter5_not_nonterminal
#print axioms placement_and_upper_survive_on_truncatedAfter5
#print axioms switchedPackageOrdered
#print axioms sphereSource_interior_indep
#print axioms singularValues_betaSphereMap_indep
#print axioms sphereResidualOn_iff_of_other_chart
#print axioms row10Target_of_corrected_row10Target

#print axioms unary_collaredFramedTowerR2_nonvacuous
#print axioms unaryPos_collaredFramedTowerR2_nonvacuous
#print axioms binaryMixed_collaredFramedTowerR2_nonvacuous
#print axioms smooth_regular_of_smooth_iteration_R2
#print axioms smooth_retained_of_smooth_iteration_R2
#print axioms row10Target_of_named_leaves_R2
#print axioms canonical_joint_chain_R2
#print axioms unaryPos_joint_chain_R2
#print axioms binaryMixed_joint_chain_R2

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Wrong Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let own := #[
    `R10XRefuteCF, `R10XRefuteJ, `R10XRefuteBind,
    `R10XSurvivingProbes, `R10XTaperedFrameR2, `R10XRepairsR2]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for m in own do
    let some idx := env.getModuleIdx? m | throwError "Missing owned module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {m}"
    if data.constNames.isEmpty then throwError "No owned declarations {m}"
    for n in data.constNames do
      let some ci := env.find? n | throwError "Unresolved owned declaration {n}"
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
        throwError "Bad origin for {n}"
      let ns := n.toString
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || ns.endsWith "_unsafe_rec" ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration {n}"
      let axs ← Lean.collectAxioms n
      unless axs.all allowed.contains do
        throwError "Unexpected axioms for {n}: {axs}"
      count := count + 1
  let roots := #[
    ``pinchedRepairedFramedTower_closedFrame_empty,
    ``pinchedRepairedFramedTower_row10Target_false,
    ``unary_pinched_closedFrame_empty,
    ``unaryPos_pinched_closedFrame_empty,
    ``binaryMixed_pinched_closedFrame_empty,
    ``canonical_closedFrame_extra_boundary_point,
    ``canonical_repairedBallIteration_empty,
    ``canonical_row10Target_false,
    ``unary_canonical_repairedBallIteration_empty,
    ``unaryPos_canonical_repairedBallIteration_empty,
    ``binaryMixed_canonical_repairedBallIteration_empty,
    ``exists_narrowed_meeting_fullCollarBinding_empty,
    ``exists_narrowed_meeting_on_repairedPlacement_empty,
    ``truncatedAfter5_not_nonterminal,
    ``placement_and_upper_survive_on_truncatedAfter5,
    ``switchedPackageOrdered,
    ``sphereSource_interior_indep,
    ``singularValues_betaSphereMap_indep,
    ``sphereResidualOn_iff_of_other_chart,
    ``row10Target_of_corrected_row10Target,
    ``unary_collaredFramedTowerR2_nonvacuous,
    ``unaryPos_collaredFramedTowerR2_nonvacuous,
    ``binaryMixed_collaredFramedTowerR2_nonvacuous,
    ``smooth_regular_of_smooth_iteration_R2,
    ``smooth_retained_of_smooth_iteration_R2,
    ``row10Target_of_named_leaves_R2,
    ``canonical_joint_chain_R2,
    ``unaryPos_joint_chain_R2,
    ``binaryMixed_joint_chain_R2]
  let mut seen : Std.HashSet Name := {}
  let mut todo : Array Name := roots
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unresolved transitive constant {n}"
      if ci.isUnsafe || ci.isPartial || n.toString.endsWith "_unsafe_rec" then
        throwError "Forbidden dependency {n}"
      if ci.isAxiom && !allowed.contains n then
        throwError "Unexpected transitive axiom {n}"
      let val := match ci with
        | .defnInfo v => #[v.value]
        | .thmInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      for e in val.push ci.type do
        for dep in e.getUsedConstants do
          unless seen.contains dep do todo := todo.push dep
  logInfo m!"R10X_AUDIT_PASS own_mods={own.size} owned={count} closure={seen.size}"

end Poincare4D.R10X.Audit
