import KIsotopyNativeMain
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualKIsotopyNativeZeroJetGate
open Poincare4D.ActualKIsotopyNativeZeroJet
theorem gate_k_native : kIsotopyNativeZeroJetTarget := kIsotopyNativeZeroJetTarget_holds
end Poincare4D.ActualKIsotopyNativeZeroJetGate

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`KIsotopyNativeTarget, `KPlateauSmoothCore, `KTriangularJetCore, `KIsotopyNativeMain, `AuditKIsotopyNative]
  let mut count := 0
  let mut privateCount := 0
  let mut generated := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditKIsotopyNative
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
  let mut stack : Array Name := #[
    `Poincare4D.ActualKIsotopyNativeZeroJet.kIsotopyNativeZeroJetTarget_holds,
    `Poincare4D.ActualKIsotopyNativeZeroJet.actual_k_isotopy_native_zero_jet]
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
    `Poincare4D.ActualKIsotopyNativeZeroJet.k_isotopy_joint_smooth,
    `Poincare4D.ActualKIsotopyNativeZeroJet.k_jet_path_joint_smooth,
    `Poincare4D.ActualKIsotopyNativeZeroJet.k_isotopy_zero,
    `Poincare4D.ActualKIsotopyNativeZeroJet.k_isotopy_start,
    `Poincare4D.ActualKIsotopyNativeZeroJet.k_isotopy_finish,
    `Poincare4D.ActualKIsotopyNativeZeroJet.k_isotopy_horizontal,
    `Poincare4D.ActualKIsotopyNativeZeroJet.k_isotopy_early_zero_jet,
    `Poincare4D.ActualKIsotopyNativeZeroJet.k_isotopy_late_zero_jet,
    `Poincare4D.ActualKIsotopyNativeZeroJet.k_isotopy_zero_invertible,
    `Poincare4D.ActualKIsotopyNativeZeroJet.k_jet_path_zero_hasFDeriv,
    `Poincare4D.ActualKIsotopyNativeZeroJet.coefficient_apply_zero_hasFDeriv,
    `Poincare4D.ActualKIsotopyNativeZeroJet.triangularJet_invertible,
    `Poincare4D.ActualKIsotopyNativeZeroJet.k_radial_normal_invertible,
    `Poincare4D.ActualKIsotopyNativeZeroJet.gaugeTime_late,
    `Poincare4D.ActualKIsotopyNativeZeroJet.nonlinearTime_early,
    `Poincare4D.ActualFootProductIsotopy.kNormal,
    `Poincare4D.ActualFootProductIsotopy.kShear,
    `Poincare4D.ActualFootProductIsotopy.kJetPath,
    `Poincare4D.ActualFootProductIsotopy.kIsotopy,
    `Poincare4D.ActualFootProductIsotopy.radialSource,
    `Poincare4D.ActualFootProductIsotopy.gaugeTime,
    `Poincare4D.ActualFootProductIsotopy.nonlinearTime,
    `Poincare4D.ActualFootProductIsotopy.KZeroJetData.normal_formula,
    `Poincare4D.ActualFootProductIsotopy.KZeroJetData.normal_smooth,
    `Poincare4D.ActualFootProductIsotopy.KZeroJetData.shear_smooth,
    `Poincare4D.ActualFootProductIsotopy.KZeroJetData.expanded_in,
    `Poincare4D.ActualFootProductIsotopy.KZeroJetData.radial_in,
    `Poincare4D.ActualFootProductIsotopy.KZeroJetData.center_normal,
    `Poincare4D.ActualFootProductIsotopy.KZeroJetData.invertible,
    `Poincare4D.ActualFootProductIsotopy.produce_k_zero_jet,
    `Poincare4D.ActualFootProductIsotopy.k_normal_formula,
    `Poincare4D.ActualFootProductIsotopy.k_zero_invertible,
    `Poincare4D.ActualFootProductIsotopy.k_normal_smooth,
    `Poincare4D.ActualFootProductIsotopy.k_shear_smooth,
    `Poincare4D.ActualFootProductIsotopy.radial_source_ball,
    `Poincare4D.ActualNativeNormalLinearization.native_interpolation_jet,
    `Poincare4D.ActualNativeNormalLinearization.native_horizontal_jet,
    `ContinuousLinearEquiv.ofBijective,
    `Real.smoothTransition.contDiff,
    `Real.smoothTransition.one_of_one_le,
    `Real.smoothTransition.zero_of_nonpos]
  for n in required do
    unless seen.contains n do throwError "Actual supplier missing from proof closure: {n}"
    liftIO <| IO.println s!"USES {n}"
  let producer := `Poincare4D.ActualKIsotopyNativeZeroJet.kIsotopyNativeZeroJetTarget_holds
  let raw := `Poincare4D.ActualKIsotopyNativeZeroJet.kIsotopyNativeZeroJetTarget
  let some ci := env.find? producer | throwError "Missing producer {producer}"
  unless ci.type == mkConst raw do throwError "Frozen type changed: {producer}"
  liftIO <| IO.println s!"SUPPLIED {producer} {raw}"
  liftIO <| IO.println s!"ALL {count} private {privateCount} generated {generated} CLOSURE {seen.size} STD3 {allowed}"
