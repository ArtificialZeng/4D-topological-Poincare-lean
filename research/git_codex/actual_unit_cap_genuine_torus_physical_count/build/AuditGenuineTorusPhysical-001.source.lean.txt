import GenuineTorusPhysicalMain
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualGenuineTorusPhysicalGate
theorem checked_raw : Poincare4D.ActualUnitCapGenuineTorusCount.genuineTorusModelCountTarget := Poincare4D.ActualUnitCapGenuineTorusCount.actual_unit_cap_genuine_torus_model_count
end Poincare4D.ActualGenuineTorusPhysicalGate

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`GenuineTorusCountTarget,`GenuineTorusAlgebra,`GenuineTorusFinite,`GenuineTorusPhaseJet,`GenuineTorusReadingJet,`GenuineTorusModelCore,`GenuineTorusModelMain,`GenuineTorusPhysicalCore,`GenuineTorusPhysicalMain,`AuditGenuineTorusPhysical]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditGenuineTorusPhysical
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
  let producers : Array Name := #[`Poincare4D.ActualUnitCapGenuineTorusCount.actual_unit_cap_genuine_torus_model_count,`Poincare4D.ActualUnitCapGenuineTorusPhysicalCount.actual_unit_cap_genuine_torus_physical_count]
  let targets : Array Name := #[`Poincare4D.ActualUnitCapGenuineTorusCount.genuineTorusModelCountTarget,`Poincare4D.ActualUnitCapGenuineTorusCount.genuineTorusPhysicalCountTarget]
  let literals : Array Name := #[`Poincare4D.ActualUnitCapGenuineTorusCount.actual_unit_cap_genuine_torus_model_count_literal,`Poincare4D.ActualUnitCapGenuineTorusPhysicalCount.actual_unit_cap_genuine_torus_physical_count_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing literal consumer"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed expanded literal"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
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
  let required : Array Name := #[`Poincare4D.ActualUnitCapGenuineTorusCount.genuineTorusModelCountTarget_holds,`Poincare4D.ActualUnitCapGenuineTorusPhysicalCount.genuineTorusPhysicalCountTarget_holds,`Poincare4D.ActualUnitCapGenuineTorusCount.model_torus_regular,`Poincare4D.ActualUnitCapGenuineTorusCount.torusReading_regular_of_phase,`Poincare4D.ActualUnitCapGenuineTorusCount.torusReading_hasFDerivAt_zero,`Poincare4D.ActualUnitCapGenuineTorusCount.model_torus_finite_count,`Poincare4D.ActualUnitCapGenuineTorusCount.modelPhaseFibreEquiv,`Poincare4D.ActualUnitCapGenuineTorusCount.phaseLift_fderiv_circle_eq,`Poincare4D.ActualUnitCapGenuineTorusCount.sourceClock_hasFDerivAt,`Poincare4D.ActualUnitCapGenuineTorusCount.sourceClock_derivative_isInvertible]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let suffixes : Array String := #["actual_curved_phase_global_root","actual_integer_general_phase_fibre_count","sources_eq_model","actual_unit_cap_torus_source_image","modelImageEquiv","physical_rectangle_injective"]
  for suffix in suffixes do
    let actual := seen.toArray.filter fun n => n.toString.endsWith ("." ++ suffix)
    unless actual.size == 1 do throwError "Required actual supplier ambiguous or missing: {suffix}, {actual}"
    let n := actual[0]!
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  liftIO <| IO.println "TRUE_CURVED_PHYSICAL_SAME_L_SOURCES_IMAGES_CARD_NATABS_AND_NORMAL_READING_JET_NOT_NATIVE_AMBIENT_TORUS_OR_WHOLE_CAP_AVOIDANCE"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size+suffixes.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
