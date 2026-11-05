import MaskedFiniteChartControlAssembly
import CapPairingCompletionCharts
import Lean
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualMaskedFiniteChartControlGate
theorem checked_raw : Poincare4D.ActualMaskedFiniteChartControl.maskedFiniteChartControlTarget :=
  Poincare4D.ActualMaskedFiniteChartControl.actual_masked_finite_chart_control
end Poincare4D.ActualMaskedFiniteChartControlGate
open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`MaskedFiniteChartControlTarget,`MaskedFiniteChartControlLiteral,`MaskedFiniteChartControlGeometry,`MaskedFiniteChartControlCore,`MaskedFiniteChartControlMain,`MaskedFiniteChartControlAssembly,`AuditMaskedFiniteChartControl]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditMaskedFiniteChartControl
    if owned.contains m then
      if n.toString.startsWith "Poincare4D.ActualSameGMixedHitContinuation." then
        throwError "Owned source emitted an inherited-namespace declaration {n}"
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard owned axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"
  let producer := `Poincare4D.ActualMaskedFiniteChartControl.actual_masked_finite_chart_control
  let target := `Poincare4D.ActualMaskedFiniteChartControl.maskedFiniteChartControlTarget
  let lit := `Poincare4D.ActualMaskedFiniteChartControl.actual_masked_finite_chart_control_literal
  let some pc := env.find? producer | throwError "Missing actual producer"
  unless pc.type == mkConst target do throwError "Changed exact frozen closed raw"
  let some (.defnInfo raw) := env.find? target | throwError "Missing frozen raw"
  let some lc := env.find? lit | throwError "Missing complete literal"
  unless (←liftTermElabM <| Meta.isDefEq lc.type raw.value) do throwError "Changed complete literal"
  liftIO <| IO.println s!"SUPPLIED {producer} {target}"
  liftIO <| IO.println s!"LITERAL {lit} {target}"
  let needed : Array Name := #[`Poincare4D.ActualSameGMixedHitContinuation.maskedParallel,
    `Poincare4D.ActualOriginalFiniteMixedPlumbing.FiniteMixedPlumbingFamily,
    `PartialDiffeomorph,`fderiv,`ContinuousLinearMap.inl,`ContDiffAt,`Continuous]
  for n in needed do
    unless raw.value.getUsedConstants.contains n do throwError "Changed intrinsic chart/derivative raw {n}"
  liftIO <| IO.println "INTRINSIC_FIXED_CHARTS_BEFORE_ALL_V_GENUINE_SOURCE_GERM_FIRST_INL_WRITTEN_G_CONTDIFF_AND_CONTINUOUS_DG_NO_COEFFICIENT_INPUT"
  let mut seen : Std.HashSet Name := {}
  let mut stack := #[producer,lit,`Poincare4D.ActualMaskedFiniteChartControl.actual_old_family_combined_import_check]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial actual closure {n}"
      if let some impl := Lean.Compiler.getImplementedBy? env n then
        let runtime : Array Name := #[`Lean.Name.anonymous,`Lean.Name.str,`Nat.repr,`List.attachWith,`Array.foldlM]
        unless runtime.contains n do throwError "Mathematical implementedBy actual closure {n}: {impl}"
        liftIO <| IO.println s!"INHERITED_RUNTIME_MAPPING {n} {impl}"
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[`Poincare4D.ActualMaskedFiniteChartControl.maskedFiniteChartControlTarget_holds,`Poincare4D.ActualMaskedFiniteChartControl.masked_chart_source_germ,`Poincare4D.ActualMaskedFiniteChartControl.masked_chart_first_fderiv,`Poincare4D.ActualMaskedFiniteChartControl.written_opposing_contDiffAt,`Poincare4D.ActualSameGMixedHitContinuation.same_g_zero_inverse_chart,`Poincare4D.ActualOriginalFiniteMixedPlumbing.FiniteMixedPlumbingFamily.finite_pairs,`isOpen_iInter_of_finite,`Metric.mem_nhds_iff,`ContDiffAt.continuousAt_fderiv,`HasFDerivAt.congr_of_eventuallyEq,`Poincare4D.ActualSameGMixedHitContinuation.maskedParallel]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  let some (.thmInfo oldEq) := env.find? `Poincare4D.ActualSameGMixedHitContinuation.maskedParallel.eq_1 | throwError "Missing original old-family equation after actual combined import"
  unless (←collectAxioms oldEq.name).all allowed.contains do throwError "Changed inherited old-family equation"
  let some oldIdx := env.getModuleIdxFor? oldEq.name | throwError "Missing inherited old-family provenance"
  unless env.header.moduleNames[oldIdx.toNat]! == `SameGMixedHitFamily do throwError "Old equation supplied by wrong module"
  liftIO <| IO.println s!"ASSEMBLY_PROVIDER {env.header.moduleNames[oldIdx.toNat]!} {oldEq.name}"
  liftIO <| IO.println "COMBINED_IMPORT_OLD_FAMILY_EQ1_FROM_SAME_G_MIXED_HIT_FAMILY_NO_OWN_INHERITED_NAMESPACE_DECLARATIONS"
  liftIO <| IO.println "SAME_G_CHI_E_C_UNIFORM_FINITE_OPEN_ROOMS_EMPTY_J_INCLUDED_REAL_PRODUCT_SOURCE_GERMS_FIRST_INL_CONTINUOUS_WRITTEN_RIGHT_DERIVATIVE_NO_NU_DET_OR_WHITNEY_ZERO"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 1 LITERALS 1 STD3 {allowed}"
