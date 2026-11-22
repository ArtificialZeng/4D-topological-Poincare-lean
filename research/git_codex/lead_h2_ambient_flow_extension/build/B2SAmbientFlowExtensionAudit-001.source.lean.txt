import B2SAmbientFlowExtension
import Lean

set_option autoImplicit false

open Lean Elab Command
open Set Manifold
open scoped ContDiff Manifold
open Poincare4D.B2S

attribute [local instance] finrank_real_complex_fact'

#check Poincare4D.B2S.b2s5Extend_holds
#print axioms Poincare4D.B2S.b2s5Extend_holds

/-- Apply the supplier to the original manifold, disk and radial disk. -/
example (L : Type) [TopologicalSpace L] [ChartedSpace (ℂ × ℂ) L]
    [IsManifold 𝓘(ℝ,ℂ × ℂ) ∞ L] [T2Space L] [SecondCountableTopology L]
    (D : DiskInput L) (R : RadialDisk D) : Nonempty (AmbientCircle D) :=
  b2s5Extend_holds L D R

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let target := `Poincare4D.B2S.b2s5Extend_holds
  let main := `B2SAmbientFlowExtension
  let suspension := `DifferentialGeometry.Analysis.ODE.TimeDependentFlow.FiniteOrder.Suspension
  let flow := `DifferentialGeometry.Analysis.ODE.TimeDependentFlow.FiniteOrder.CompactSupportFlow
  let origin := fun name =>
    (env.getModuleIdxFor? name).bind fun idx => env.header.moduleNames[idx.toNat]?
  let some (.thmInfo proof) := env.find? target | throwError "Missing target theorem"
  unless origin target == some main && proof.levelParams.isEmpty &&
      proof.type == mkConst `Poincare4D.B2S.B2S5Extend do
    throwError "Target differs from the literal frozen B2S5Extend"
  let expected ← liftTermElabM do
    let type ← Term.elabType (← `(
      ∀ (L : Type) [TopologicalSpace L] [ChartedSpace (ℂ × ℂ) L]
        [IsManifold 𝓘(ℝ,ℂ × ℂ) ∞ L] [T2Space L] [SecondCountableTopology L]
        (D : DiskInput L), RadialDisk D → Nonempty (AmbientCircle D)))
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars type
  let some (.defnInfo frozen) := env.find? `Poincare4D.B2S.B2S5Extend
    | throwError "Missing frozen proposition definition"
  let binderInfos := fun (type : Expr) => Id.run do
    let mut type := type
    let mut infos : Array BinderInfo := #[]
    while let .forallE _ _ body info := type.consumeMData do
      infos := infos.push info
      type := body
    return infos
  unless !expected.hasMVar && binderInfos expected == binderInfos frozen.value &&
      (← liftTermElabM <| Meta.isDefEq proof.type expected) do
    throwError "Target differs from the independently elaborated original proposition"
  for name in #[`Poincare4D.B2S.B2S5Extend, `Poincare4D.B2S.DiskInput,
      `Poincare4D.B2S.RadialDisk, `Poincare4D.B2S.AmbientCircle] do
    unless origin name == some `B2SLocalStatements do
      throwError "Unexpected frozen origin {name}"
  logInfo m!"EXACT_TYPE_PASS {target} : {proof.type}"

  let direct := proof.value.getUsedConstants
  let suppliers : Array (Name × Array Name) := #[
    (`B2SLocalStatements, #[`Poincare4D.B2S.AmbientCircle.mk]),
    (`B2SRadialAmbientVelocity, #[`Poincare4D.B2S.exists_small_physical_radial_ambient_velocity]),
    (`B2SRadialTimeGraph, #[`Poincare4D.B2S.radialMovie_smooth]),
    (`B2SRadialVelocity, #[`Poincare4D.B2S.radialMovieVelocity_eq_time_derivative]),
    (suspension, #[`DifferentialGeometry.Analysis.ODE.contMDiff_one_autonomizedFlowVF_section]),
    (flow, #[`DifferentialGeometry.Analysis.ODE.finiteOrderFlow,
      `DifferentialGeometry.Analysis.ODE.contMDiff_finiteOrderFlow,
      `DifferentialGeometry.Analysis.ODE.finiteOrderFlow_self,
      `DifferentialGeometry.Analysis.ODE.finiteOrderFlow_trans,
      `DifferentialGeometry.Analysis.ODE.finiteOrderFlow_eq_self_of_forall_eq_zero,
      `DifferentialGeometry.Analysis.ODE.eq_finiteOrderFlow_of_hasMFDerivAt])]
  for (supplier, names) in suppliers do
    for name in names do
      unless origin name == some supplier && direct.contains name do
        throwError "Unexpected direct supplier or origin {name}"
    logInfo m!"DIRECT_USE_PASS {supplier} {names}"

  let ownedModules := #[suspension, flow, main]
  let mut owned := #[]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for mod in ownedModules do
    let some idx := env.getModuleIdx? mod | throwError "Missing module {mod}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {mod}"
    for name in data.constNames do
      unless origin name == some mod do
        throwError "Unexpected owned origin {name}"
      let some info := env.find? name | throwError "Missing owned constant {name}"
      if info.isAxiom || info.isUnsafe || info.isPartial ||
          (Lean.Compiler.getImplementedBy? env name).isSome then
        throwError "Unaccepted owned declaration {name}"
      let axioms ← collectAxioms name
      unless axioms.all allowed.contains do
        throwError "Nonstandard transitive axioms for {name}: {axioms}"
      logInfo m!"OWNED_PASS {name} private={isPrivateName name} axioms={axioms}"
    owned := owned ++ data.constNames

  for (label, roots) in #[("target", #[target]), ("owned", owned)] do
    let mut pending := roots
    let mut visited : Std.HashSet Name := {}
    let mut axioms : Std.HashSet Name := {}
    let mut runtimeOverrides : Array Name := #[]
    while !pending.isEmpty do
      let name := pending.back!
      pending := pending.pop
      unless visited.contains name do
        visited := visited.insert name
        let some info := env.find? name | throwError "Missing closure constant {name}"
        if info.isUnsafe || info.isPartial then
          throwError "Unaccepted closure declaration {name}"
        if (Lean.Compiler.getImplementedBy? env name).isSome then
          runtimeOverrides := runtimeOverrides.push name
        if info.isAxiom then
          unless allowed.contains name do
            throwError "Nonstandard closure axiom {name}"
          axioms := axioms.insert name
        let values := match info with
          | .thmInfo value => #[value.value]
          | .defnInfo value => #[value.value]
          | .opaqueInfo value => #[value.value]
          | .recInfo value => value.rules.toArray.map RecursorRule.rhs
          | _ => #[]
        let structural := match info with
          | .inductInfo value => value.all ++ value.ctors
          | .ctorInfo value => [value.induct]
          | .recInfo value => value.all ++ value.rules.map RecursorRule.ctor
          | _ => []
        for dependency in structural do
          unless visited.contains dependency do
            pending := pending.push dependency
        for expression in values.push info.type do
          for dependency in expression.getUsedConstants do
            unless visited.contains dependency do
              pending := pending.push dependency
    unless allowed.all axioms.contains do
      throwError "Unexpected {label} closure axiom set {axioms.toList}"
    if label == "target" then
      let tau := `TauCeti.contMDiffOn_maximalIntegralCurve
      unless origin tau ==
          some `DifferentialGeometry.External.TauCeti.Geometry.Manifold.IntegralCurve.Flow &&
          visited.contains tau do
        throwError "Missing pinned TauCeti flow regularity"
      if visited.contains `DifferentialGeometry.Analysis.ODE.exists_compactSupport_flow_Ck then
        throwError "Unexpected use of the finite-order packaged existence theorem"
      logInfo m!"FLOW_ANCESTRY_PASS {tau}"
    logInfo m!"INHERITED_RUNTIME_OVERRIDES {label} {runtimeOverrides}"
    logInfo m!"CLOSURE_PASS {label} roots={roots.size} constants={visited.size} axioms={axioms.toList}"
