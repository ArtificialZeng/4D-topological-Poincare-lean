import GlobalZeroFixedCutoffCore
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualGlobalZeroFixedCutoffFamilyGate
open ActualGlobalZeroFixedCutoffFamily
theorem gate : globalZeroFixedCutoffFamilyTarget := globalZeroFixedCutoffFamilyTarget_holds
end Poincare4D.ActualGlobalZeroFixedCutoffFamilyGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`GlobalZeroFixedCutoffTarget, `GlobalZeroFixedCutoffCore,
    `AuditGlobalZeroFixedCutoff]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditGlobalZeroFixedCutoff
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted declaration {n}"
      count := count + 1
      if isPrivateName n then privateCount := privateCount + 1
      if n.isInternalDetail then generated := generated + 1
      moduleCounts := moduleCounts.insert m (moduleCounts.getD m 0 + 1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if moduleCounts.getD m 0 == 0 then throwError "Missing owned module {m}"
  let mut seen : Std.HashSet Name := {}
  let mut stack : Array Name := #[
    `Poincare4D.ActualGlobalZeroFixedCutoffFamily.globalZeroFixedCutoffFamilyTarget_holds,
    `Poincare4D.ActualGlobalZeroFixedCutoffFamily.cutoff_fderiv_outside_open,
    `Poincare4D.ActualGlobalZeroFixedCutoffFamily.cutoff_finish_eq_K]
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
    `Poincare4D.ActualGlobalZeroFixedCutoffFamily.globalCutoffFamily,
    `Poincare4D.ActualGlobalZeroFixedCutoffFamily.cutoff_time_mem,
    `Poincare4D.ActualGlobalZeroFixedCutoffFamily.cutoff_outside_support,
    `Poincare4D.ActualGlobalZeroFixedCutoffFamily.cutoff_joint_identity_germ,
    `Poincare4D.ActualGlobalZeroFixedCutoffFamily.cutoff_slice_identity_germ,
    `Poincare4D.ActualGlobalZeroFixedCutoffFamily.cutoff_exterior_fderiv,
    `Poincare4D.ActualGlobalZeroFixedCutoffFamily.cutoff_joint_smooth,
    `Poincare4D.ActualGlobalZeroFixedCutoffFamily.cutoff_global_zero,
    `Poincare4D.ActualGlobalZeroFixedCutoffFamily.cutoff_global_start,
    `Poincare4D.ActualGlobalZeroFixedCutoffFamily.cutoff_finish_on_one,
    `Poincare4D.ActualGlobalZeroFixedCutoffFamily.cutoff_fderiv_outside_open,
    `Poincare4D.ActualGlobalZeroFixedCutoffFamily.cutoff_finish_eq_K,
    `Real.smoothTransition.contDiff,
    `Real.smoothTransition.nonneg,
    `Real.smoothTransition.le_one,
    `Real.smoothTransition.zero,
    `Real.smoothTransition.one,
    `notMem_tsupport_iff_eventuallyEq,
    `image_eq_zero_of_notMem_tsupport,
    `ContDiffOn.contDiffAt,
    `ContDiffAt.comp,
    `ContDiffAt.congr_of_eventuallyEq,
    `Filter.EventuallyEq.comp_tendsto,
    `Filter.EventuallyEq.fderiv_eq]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  let p := `Poincare4D.ActualGlobalZeroFixedCutoffFamily.globalZeroFixedCutoffFamilyTarget_holds
  let t := `Poincare4D.ActualGlobalZeroFixedCutoffFamily.globalZeroFixedCutoffFamilyTarget
  let some ci := env.find? p | throwError "Missing producer {p}"
  unless ci.type == mkConst t do throwError "Frozen type changed: {p}"
  liftIO <| IO.println s!"SUPPLIED {p} {t}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
