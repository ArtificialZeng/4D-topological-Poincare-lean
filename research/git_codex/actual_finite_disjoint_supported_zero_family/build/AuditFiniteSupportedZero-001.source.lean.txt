import FiniteSupportedZeroMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteDisjointSupportedZeroFamilyGate
open Poincare4D.ActualFiniteDisjointSupportedZeroFamily
theorem gate_supported_sum : finiteSupportedZeroFamilyTarget := finiteSupportedZeroFamilyTarget_holds
end Poincare4D.ActualFiniteDisjointSupportedZeroFamilyGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`FiniteSupportedZeroTarget, `FiniteSupportedGermCore, `FiniteSupportedZeroMain, `AuditFiniteSupportedZero]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditFiniteSupportedZero
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted declaration {n}"
      count := count+1
      if isPrivateName n then privateCount := privateCount+1
      if n.isInternalDetail then generated := generated+1
      moduleCounts := moduleCounts.insert m (moduleCounts.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if moduleCounts.getD m 0 == 0 then throwError "Missing owned module {m}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[`Poincare4D.ActualFiniteDisjointSupportedZeroFamily.finiteSupportedZeroFamilyTarget_holds]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe in transitive closure: {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualFiniteDisjointSupportedZeroFamily.finiteSupportedAggregate,
    `Poincare4D.ActualFiniteDisjointSupportedZeroFamily.aggregate_eq_one_of_others_identity,
    `Poincare4D.ActualFiniteDisjointSupportedZeroFamily.aggregate_on_source_support,
    `Poincare4D.ActualFiniteDisjointSupportedZeroFamily.aggregate_outside_source_union,
    `Poincare4D.ActualFiniteDisjointSupportedZeroFamily.otherSourceSupports,
    `Poincare4D.ActualFiniteDisjointSupportedZeroFamily.other_source_supports_closed,
    `Poincare4D.ActualFiniteDisjointSupportedZeroFamily.source_avoids_other_supports,
    `Poincare4D.ActualFiniteDisjointSupportedZeroFamily.aggregate_germ_on_source_support,
    `Poincare4D.ActualFiniteDisjointSupportedZeroFamily.aggregate_germ_outside_source_union,
    `Poincare4D.ActualFiniteDisjointSupportedZeroFamily.aggregate_joint_smooth,
    `Poincare4D.ActualFiniteDisjointSupportedZeroFamily.aggregate_zero,
    `Poincare4D.ActualFiniteDisjointSupportedZeroFamily.aggregate_start,
    `Poincare4D.ActualFiniteDisjointSupportedZeroFamily.aggregate_empty,
    `Poincare4D.ActualFiniteDisjointSupportedZeroFamily.aggregate_complete_zero_jet_on_support,
    `Poincare4D.ActualFiniteDisjointSupportedZeroFamily.aggregate_complete_zero_jet_outside,
    `Poincare4D.ActualFiniteDisjointSupportedZeroFamily.aggregate_zero_derivative_invertible,
    `isClosed_iUnion_of_finite,
    `IsOpen.mem_nhds,
    `Filter.EventuallyEq.fderiv_eq,
    `ContDiffOn.sum,
    `Finset.sum_eq_single,
    `fderiv_id]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  let producer := `Poincare4D.ActualFiniteDisjointSupportedZeroFamily.finiteSupportedZeroFamilyTarget_holds
  let raw := `Poincare4D.ActualFiniteDisjointSupportedZeroFamily.finiteSupportedZeroFamilyTarget
  let some ci := env.find? producer | throwError "Missing producer {producer}"
  unless ci.type == mkConst raw do throwError "Frozen type changed: {producer}"
  liftIO <| IO.println s!"SUPPLIED {producer} {raw}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
