import GeneralPhaseMain
import CapPairingCompletionCharts
import Lean

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualIntegerGeneralPhaseFibersGate
theorem checked_count : ActualIntegerGeneralPhaseFibers.generalPhaseFibreCountTarget :=
  ActualIntegerGeneralPhaseFibers.actual_integer_general_phase_fibre_count
end Poincare4D.ActualIntegerGeneralPhaseFibersGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`GeneralPhaseTarget,`GeneralPhaseAlgebra,`GeneralPhaseClock,
    `GeneralPhaseIndex,`GeneralPhaseEquiv,`GeneralPhaseMain,`AuditGeneralPhase]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditGeneralPhase
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard owned axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"
  let producers : Array Name := #[
    `Poincare4D.ActualIntegerGeneralPhaseFibers.actual_integer_general_phase_fibre_count,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.actual_integer_general_phase_fibre_equiv]
  let targets : Array Name := #[
    `Poincare4D.ActualIntegerGeneralPhaseFibers.generalPhaseFibreCountTarget,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.generalPhaseFibreEquivTarget]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    let some _ := env.find? targets[i]! | throwError "Missing frozen raw"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
  let literals : Array Name := #[
    `Poincare4D.ActualIntegerGeneralPhaseFibers.actual_integer_general_phase_fibre_count_literal,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.actual_integer_general_phase_fibre_equiv_literal]
  for i in [:literals.size] do
    let some li := env.find? literals[i]! | throwError "Missing literal consumer"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw body"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed expanded raw literal"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals ++ #[
    `Poincare4D.ActualIntegerGeneralPhaseFibersGate.checked_count,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.phase_fibre_zero]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe actual closure {n}"
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[
    `Poincare4D.ActualIntegerGeneralPhaseFibers.phase_fraction_bounds,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.circle_phase_level,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.interior_phase_ne_one,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.general_phase_inner,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.phase_fibre_zero,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.fibre_floor_level,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.clock_solution,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.clockInverse,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.clockInverse_spec,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.fin_frequency_ne_zero,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.signed_clock_bounds,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.signed_clock_level,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.fibreLevel,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.fibre_level_bounds,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.fibreIndex,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.fibre_index_level,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.fibre_index_clock,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.signed_level_injective,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.clockParameter,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.fibrePoint,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.fibrePoint_clock,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.fibrePoint_index,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.index_fibrePoint,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.phaseClockEquiv,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.generalPhaseFibreEquivTarget_holds,
    `Poincare4D.ActualIntegerGeneralPhaseFibers.generalPhaseFibreCountTarget_holds,
    `Poincare4D.ActualIntegerFrequencyTwistPatch.angle_m,
    `Poincare4D.EndpointFlatTwistStrip.flatTime,
    `Poincare4D.EndpointFlatTwistStrip.flatTime_smooth,
    `Poincare4D.EndpointFlatTwistStrip.flatTime_left,
    `Poincare4D.EndpointFlatTwistStrip.flatTime_right,
    `Poincare4D.EndpointFlatTwistStrip.flatTime_bounds,
    `Poincare4D.EndpointFlatTwistStrip.flatTime_strict,
    `Poincare4D.EndpointFlatTwistStrip.flatTime_deriv_pos,
    `Circle.exp_eq_exp,
    `Circle.exp_injOn_Ico,
    `Circle.exp_two_pi_mul_int,
    `intermediate_value_Icc,
    `Int.floor_eq_iff,
    `Nat.card_congr,
    `Nat.card_fin]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
  for n in #[`Poincare4D.ActualIntegerFrequencyTwistPatch.added_source_finite,
      `Poincare4D.ActualIntegerFrequencyTwistPatch.sine_integer_level,
      `Poincare4D.ActualIntegerFrequencyTwistPatch.sine_one_frequency_and_clock] do
    if seen.contains n then throwError "Unexpected old sine-one supplier in general-phase proof {n}"
  liftIO <| IO.println "NO_OLD_SINE_ONE_COUNT_OR_LEVEL_SUPPLIER_IN_ACTUAL_CLOSURE"
  liftIO <| IO.println "ACTUAL_GENERAL_INTERIOR_CIRCLE_PHASE_LITERAL_INTEGER_FIBRE_FIN_NATABS_EXPLICIT_IVT_CLOCK_SIGNED_FLOOR_MUTUAL_INVERSES_CARD_INNER_DERIVATIVE_ZERO_FREQUENCY_EMPTY_NO_PHYSICAL_COUNT_CLAIM"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
