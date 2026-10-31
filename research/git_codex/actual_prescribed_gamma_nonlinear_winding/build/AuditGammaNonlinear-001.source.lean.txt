import GammaNonlinearMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPrescribedGammaNonlinearGate
theorem actual_nonlinear_gamma_target : ActualPrescribedGammaNonlinearWinding.prescribedGammaNonlinearTarget :=
  ActualPrescribedGammaNonlinearWinding.prescribedGammaNonlinearTarget_holds
end Poincare4D.ActualPrescribedGammaNonlinearGate
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owned : Array Name := #[`GammaNonlinearTarget, `GammaNormalRoom, `GammaLoopScaling, `GammaNonlinearCore, `GammaNonlinearMain, `AuditGammaNonlinear]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditGammaNonlinear
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"

  let producers : Array Name := #[`Poincare4D.ActualPrescribedGammaNonlinearWinding.prescribedGammaNonlinearTarget_holds]
  let targets : Array Name := #[`Poincare4D.ActualPrescribedGammaNonlinearWinding.prescribedGammaNonlinearTarget]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst (targets[i]!) do throwError "Changed frozen raw"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
  let old := `Poincare4D.ManifoldRelativeCompletion.mem_nativeInteriorChart_source
  let current := `Poincare4D.ActualNativeInteriorPair.nativeInteriorPoint
  let some oi := env.getModuleIdxFor? old | throwError "Missing exact existing completion chart"
  let some ni := env.getModuleIdxFor? current | throwError "Current native chart lost"
  unless env.header.moduleNames[oi.toNat]! == `CapPairingCompletionCharts do
    throwError "Unexpected restored completion chart provider"
  unless env.header.moduleNames[ni.toNat]! == `NativeInteriorCharts do
    throwError "Current native chart provider was replaced"
  if env.header.moduleNames.contains `OriginalCompletionNativeInteriorChartsCompat then
    throwError "Rejected wholesale chart alias"
  liftIO <| IO.println "EXACT_EXISTING_COMPLETION_CHART_ADDITION_CURRENT_NATIVE_CHART_PRESERVED"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe closure {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualPrescribedGammaNonlinearWinding.uniform_normal_nonzero,
    `Poincare4D.ActualPrescribedGammaNonlinearWinding.scalingHomotopy,
    `Poincare4D.ActualPrescribedGammaNonlinearWinding.scaledReading_winding,
    `Poincare4D.ActualPrescribedGammaNonlinearWinding.actualGammaTrace,
    `Poincare4D.ActualPrescribedGammaNonlinearWinding.actualGammaLoop,
    `Poincare4D.ActualPrescribedGammaNonlinearWinding.actualGammaHomotopy,
    `Poincare4D.ActualPrescribedGammaNonlinearWinding.actualGammaLoop_value,
    `Poincare4D.ActualPrescribedGammaNonlinearWinding.actualGammaLoop_winding,
    `Poincare4D.ActualSameGAnnularJetRoom.sameGAnnularJetRoomTarget_holds,
    `Poincare4D.ActualSameGNormalInverseComparison.actual_normal_reading,
    `Poincare4D.ActualUniformZeroFamilyRoom.UniformZeroFamilyRoom.augmented_injective,
    `Poincare4D.ActualSameGAnnularJetRoom.SameGAnnularJetRoom.physical_terminal,
    `Poincare4D.ActualSameGAnnularJetRoom.SameGAnnularJetRoom.physical_in_U,
    `Poincare4D.ActualOriginalSameCapBoundaryFrame.NormalizedMarkedComparison.extension_iff,
    `Poincare4D.ActualIntegerFramingObstruction.integerWinding_homotopy,
    `Poincare4D.ActualIntegerFramingObstruction.IntegerLoopData.value_eq_integerWinding,
    `generalized_tube_lemma]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  liftIO <| IO.println "ACTUAL_NONLINEAR_GAMMA_NORMAL_LOOP_TRUE_NONZERO_HOMOTOPY_SAME_U_BASE_DRIFT_RETAINED_NO_EULER_OR_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} STD3 {allowed}"
