import H3XReduction
import H3XNonVacuity
import Lean

/-! Throwing meta-level audit of EVERY owned `H3X*` module and full transitive constant closure.
Verifies:
1. All 9 owned `H3X*` modules are present and non-empty.
2. Every key theorem exists as `.thmInfo` and every frozen R5 open target exists as `.defnInfo`.
3. Zero owned declarations are `axiom`, `unsafe`, `partial`, `_unsafe_rec`, or `implemented_by`.
4. Full transitive constant closure uses ONLY `[propext, Classical.choice, Quot.sound]`.
5. `h3Target_of_named_leaves` genuinely uses `H345.R3.h3b_of_export`, `canonicalPassR5_of_c3_leaves`,
   `exists_elemOps_eq`, `exists_positive_hit_of_sum_one`, `packageR3_of_canonicalR5`. -/
open Lean Elab Command in
set_option maxHeartbeats 0 in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let ownedModules : Array Name := #[
    `H3XC2Ops, `H3XC2Gen, `H3XC4Algebra, `H3XStatementsR5, `H3XAuditT1,
    `H3XC3State, `H3XC3Assemble, `H3XReduction, `H3XNonVacuity]
  let requiredThms : Array Name := #[
    `Poincare4D.H3X.C2.exists_elemOps_eq,
    `Poincare4D.H3X.C2.testGL2_generated,
    `Poincare4D.H3X.Passes.exists_positive_hit_of_sum_one,
    `Poincare4D.H3X.Passes.card_eq_two_mul_pos_of_sum_zero,
    `Poincare4D.H3X.Passes.even_card_of_sum_zero,
    `Poincare4D.H3X.Passes.test_exists_pos_three,
    `Poincare4D.H3X.Passes.test_even_two_excess,
    `Poincare4D.H3X.Passes.coefficient_comparison_of_entrywise,
    `Poincare4D.H3X.Passes.postPass_entry_eq_delta,
    `Poincare4D.H3X.Passes.postPass_excess_sum_zero_matched,
    `Poincare4D.H3X.Passes.PassState.applyOps,
    `Poincare4D.H3X.Passes.canonicalPassR5_of_c3_leaves,
    `Poincare4D.H3X.AuditT1.slabLevelsR2_empty_of_lt_five,
    `Poincare4D.H3X.AuditT1.h3aTargetR4_false_of_slabCount_lt_five,
    `Poincare4D.H3X.AuditT1.h3cTargetR4_of_zero_handles,
    `Poincare4D.H3X.AuditT1.h3dTargetR4_of_zero_handles,
    `Poincare4D.H3X.AuditT1.h3d_empty_of_plus_root_hit,
    `Poincare4D.H3X.AuditT1.h3d_empty_of_minus_root_hit,
    `Poincare4D.H3X.AuditT1.h3d_empty_of_nonconstant_N7_height,
    `Poincare4D.H3X.AuditT1.h3d_empty_of_nonconstant_M1_height,
    `Poincare4D.H3X.AuditT1.h3d_empty_of_nonconstant_M2_height,
    `Poincare4D.H3X.AuditT1.h3d_empty_of_unjoined_Btower,
    `Poincare4D.H3X.AuditT1.h3d_empty_of_covered_M2_component,
    `Poincare4D.H3X.AuditT1.no_sphere_crosses_wall_with_finite_hits,
    `Poincare4D.H3X.AuditT1.tilted_slice_no_constant_height,
    `Poincare4D.H3X.AuditT1.packageR4_exposes_same_T,
    `Poincare4D.H3X.R5.packageR3_of_canonicalR5_T,
    `Poincare4D.H3X.R5.slabCount_ge_five_of_canonicalR5,
    `Poincare4D.H3X.Reduction.h3Target_of_named_leaves,
    `Poincare4D.H3X.Reduction.h3TargetR4_of_named_leaves,
    `Poincare4D.H3X.NonVacuity.h3cTargetR5_of_zero_handles,
    `Poincare4D.H3X.NonVacuity.h3dTargetR5_of_zero_handles,
    `Poincare4D.H3X.NonVacuity.packageR3_of_zero_handles_R5,
    `Poincare4D.H3X.NonVacuity.r5_blocks_nonconstant_heights,
    `Poincare4D.H3X.NonVacuity.r5_blocks_plus_root_hit,
    `Poincare4D.H3X.NonVacuity.r5_blocks_minus_root_hit,
    `Poincare4D.H3X.NonVacuity.r5_blocks_unjoined_Btower,
    `Poincare4D.H3X.NonVacuity.r5_blocks_covered_M2_component,
    `Poincare4D.H3X.NonVacuity.minActive4_valid,
    `Poincare4D.H3X.NonVacuity.minActive4_strict_minimum,
    `Poincare4D.H3X.NonVacuity.minSlide6_single_slide]
  for n in requiredThms do
    match env.find? n with
    | some (.thmInfo _) => pure ()
    | _ => throwError "Missing compiled theorem: {n}"
  for n in #[`Poincare4D.H3X.R5.H3aTargetR5, `Poincare4D.H3X.R5.H3cTargetR5,
      `Poincare4D.H3X.R5.H3dTargetR5, `Poincare4D.H3X.R5.packageR3_of_canonicalR5,
      `Poincare4D.H3X.Passes.PassState.applySwap,
      `Poincare4D.H3X.Passes.initialPassState_of_leaves,
      `Poincare4D.H3X.Reduction.canonicalMiddle_of_h3a_leaves,
      `Poincare4D.H3X.Reduction.canonicalTowers_of_h3d_leaves] do
    match env.find? n with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Missing compiled definition: {n}"
  let mut owned : Array Name := #[]
  for mod in ownedModules do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing owned module {mod}"
    let names := env.header.moduleData[idx]!.constNames
    if names.isEmpty then throwError "Empty owned module {mod}"
    liftIO <| IO.println s!"MODULE {mod} {names.size}"
    owned := owned ++ names
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned constant {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Prohibited flag on owned constant {n}"
    if (n.toString.splitOn "_unsafe_rec").length > 1 then
      throwError "Unsafe recursion companion {n}"
  let closure (roots : Array Name) : CommandElabM (Std.HashSet Name) := do
    let mut pending := roots
    let mut seen : Std.HashSet Name := {}
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown kernel dependency {n}"
      if ci.isUnsafe || ci.isPartial || (ci.isAxiom && !allowed.contains n) then
        throwError "Prohibited kernel dependency {n}"
      for d in ci.type.getUsedConstants do
        unless seen.contains d do pending := pending.push d
      if let some value := ci.value? true then
        for d in value.getUsedConstants do
          unless seen.contains d do pending := pending.push d
    return seen
  let mainDeps ← closure #[`Poincare4D.H3X.Reduction.h3Target_of_named_leaves]
  for req in #[`Poincare4D.H345.R3.h3b_of_export,
      `Poincare4D.H3X.Passes.canonicalPassR5_of_c3_leaves,
      `Poincare4D.H3X.C2.exists_elemOps_eq,
      `Poincare4D.H3X.Passes.exists_positive_hit_of_sum_one,
      `Poincare4D.H3X.R5.packageR3_of_canonicalR5] do
    unless mainDeps.contains req do
      throwError "h3Target_of_named_leaves missing expected dependency {req}"
  let allDeps ← closure owned
  let usedAxioms := allowed.filter fun a => allDeps.contains a
  liftIO <| IO.println s!"H3XAuditAll PASS: {owned.size} owned, {allDeps.size} closure, mainDeps {mainDeps.size}, axioms {usedAxioms}"

#print axioms Poincare4D.H3X.C2.exists_elemOps_eq
#print axioms Poincare4D.H3X.C2.testGL2_generated
#print axioms Poincare4D.H3X.Passes.canonicalPassR5_of_c3_leaves
#print axioms Poincare4D.H3X.AuditT1.h3d_empty_of_plus_root_hit
#print axioms Poincare4D.H3X.AuditT1.h3d_empty_of_nonconstant_M2_height
#print axioms Poincare4D.H3X.Reduction.h3Target_of_named_leaves
#print axioms Poincare4D.H3X.NonVacuity.minActive4_strict_minimum
