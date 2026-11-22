import B2S5LiteralAssembly
import Lean

set_option autoImplicit false

open Lean Elab Command
open scoped Manifold ContDiff

namespace Poincare4D.B2S

#check b2s5_holds
#check @B2S6
#check @b2s6_apply
#print axioms b2s5_holds
#print axioms b2s6_apply

example : B2S5 =
    ((∀ (L : Type) [TopologicalSpace L] [ChartedSpace (ℂ × ℂ) L]
      [IsManifold 𝓘(ℝ,ℂ × ℂ) ∞ L] [T2Space L] [SecondCountableTopology L]
      (D : DiskInput L), Nonempty (RadialDisk D)) ∧
    (∀ (L : Type) [TopologicalSpace L] [ChartedSpace (ℂ × ℂ) L]
      [IsManifold 𝓘(ℝ,ℂ × ℂ) ∞ L] [T2Space L] [SecondCountableTopology L]
      (D : DiskInput L), RadialDisk D → Nonempty (AmbientCircle D))) := rfl

/-- Feed the actual radial disk of the original input into its ambient extension. -/
example (L : Type) [TopologicalSpace L] [ChartedSpace (ℂ × ℂ) L]
    [IsManifold 𝓘(ℝ,ℂ × ℂ) ∞ L] [T2Space L] [SecondCountableTopology L]
    (D : DiskInput L) : Nonempty (AmbientCircle D) := by
  obtain ⟨R⟩ := b2s5_holds.1 L D
  exact b2s5_holds.2 L D R

section
open Section10Skeleton ProperCobordism TopologicalSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {Z : RelTriad U}

example (D : BoundaryData Z) : B2S6 D =
    (B2S4 → B2S5 → B2S7 D → Pi1Data Z →
      ∀ S : MorseState D, Ordered S → Allowed S {k | 1 ≤ k} →
      ∃ T : MorseState D, Changes S T ∧ Allowed T {k | 2 ≤ k} ∧
        countIndex T 3 = countIndex S 3 + countIndex S 1 ∧
        (∀ k, k ≠ 0 → k ≠ 1 → k ≠ 3 → countIndex T k = countIndex S k)) := rfl

/-- The specialized consumer applies to an actual ordered state on the same boundary data. -/
example (D : BoundaryData Z) (trade : B2S6 D) (cancel : B2S7 D) (pi1 : Pi1Data Z)
    (S : MorseState D) (ordered : Ordered S) (allowed : Allowed S {k | 1 ≤ k}) :
    ∃ T : MorseState D, Changes S T ∧ Allowed T {k | 2 ≤ k} ∧
      countIndex T 3 = countIndex S 3 + countIndex S 1 ∧
      (∀ k, k ≠ 0 → k ≠ 1 → k ≠ 3 → countIndex T k = countIndex S k) :=
  b2s6_apply D trade cancel pi1 S ordered allowed

end
end Poincare4D.B2S

run_cmd do
  unless Lean.versionString == "4.35.0" do throwError "Unexpected Lean version"
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.B2S
  let own := `B2S5LiteralAssembly
  let target := ns ++ `b2s5_holds
  let consumer := ns ++ `b2s6_apply
  let disk := ns ++ `literal_b2s5_disk
  let extend := ns ++ `b2s5Extend_holds
  let birth := ns ++ `literal_b2s4
  let coreFlow := `DifferentialGeometry.Analysis.ODE.TimeDependentFlow.FiniteOrder.CompactSupportFlow
  let suspension := `DifferentialGeometry.Analysis.ODE.TimeDependentFlow.FiniteOrder.Suspension
  let flowNs := `DifferentialGeometry.Analysis.ODE
  let regularity := flowNs ++ `contMDiff_finiteOrderFlow
  let radial := ns ++ `radial_disk_of_manifold_rank_repair
  let boundary := ns ++ `ManifoldRank.BoundaryRankTarget
  let annulus := ns ++ `ManifoldRankAnnulus
  let origin := fun n => (env.getModuleIdxFor? n).bind fun i => env.header.moduleNames[i.toNat]?
  let requireOrigin := fun n m => do
    unless origin n == some m do throwError "Unexpected origin for {n}, expected {m}"
  let names := env.header.moduleNames
  unless (names.filter (· == `B2SLocalStatements)).size == 1 do
    throwError "Frozen module is missing or duplicated"
  for m in #[`B2SManifoldCircleTube, `B2SManifoldRank, `B2SManifoldRankConsumer,
      `B2SManifoldRankAudit] do
    if names.contains m then throwError "Old interior module was loaded: {m}"
  for n in #[`B2S4, `B2S5, `B2S5Disk, `B2S5Extend, `DiskInput, `RadialDisk, `AmbientCircle] do
    requireOrigin (ns ++ n) `B2SLocalStatements
  for n in #[`B2S6, `B2S7, `countIndex] do
    requireOrigin (ns ++ n) `B2SStatements
  requireOrigin (ns ++ `Pi1Data) `B2SData
  for (name, module, literal) in #[
      (target, own, `B2S5), (disk, `B2S5OriginalDisk, `B2S5Disk),
      (extend, `B2SAmbientFlowExtension, `B2S5Extend), (birth, `B2SLiteralLocalBirth, `B2S4)] do
    requireOrigin name module
    let some (.thmInfo ci) := env.find? name | throwError "Missing theorem {name}"
    unless ci.levelParams.isEmpty && ci.type == mkConst (ns ++ literal) do
      throwError "Literal type mismatch {name}: {ci.type}"
  requireOrigin radial `B2SInteriorManifoldRankConsumer
  requireOrigin boundary `B2SManifoldRankTarget
  requireOrigin annulus `B2SInteriorManifoldRankTarget
  requireOrigin regularity coreFlow
  requireOrigin (flowNs ++ `contMDiff_one_autonomizedFlowVF_section) suspension
  requireOrigin (ns ++ `exists_small_physical_radial_ambient_velocity) `B2SRadialAmbientVelocity
  for m in #[`B2SLocalStatements, `B2SManifoldRankTarget, `B2SInteriorManifoldRankTarget,
      `B2S5OriginalDisk, `B2SAmbientFlowExtension, suspension, coreFlow] do
    let path ← liftIO <| findOLean m
    logInfo m!"LOADED_OBJECT {m} {path}"
  logInfo "FROZEN_TYPES_AND_MODULE_OWNERS_PASS"

  for (name, dependencies) in #[
      (target, #[disk, extend]), (consumer, #[birth, target]),
      (disk, #[radial, ns ++ `exists_manifold_disk_avoiding_with_boundary_rank]),
      (extend, #[regularity, ns ++ `exists_small_physical_radial_ambient_velocity,
        ns ++ `radialMovieVelocity_eq_time_derivative, flowNs ++ `finiteOrderFlow,
        flowNs ++ `finiteOrderFlow_self, flowNs ++ `finiteOrderFlow_trans,
        flowNs ++ `finiteOrderFlow_eq_self_of_forall_eq_zero, flowNs ++ `eq_finiteOrderFlow_of_hasMFDerivAt])] do
    let some (.thmInfo ci) := env.find? name | throwError "Missing proof {name}"
    let constants := ci.value.getUsedConstants
    unless dependencies.all constants.contains do throwError "Missing direct application in {name}"
    logInfo m!"DIRECT_USES_PASS {name} {dependencies}"

  let some idx := env.getModuleIdx? own | throwError "Missing owned module"
  let owned := env.header.moduleData[idx.toNat]!.constNames
  unless owned.size == 2 && owned.contains target && owned.contains consumer do
    throwError "Unexpected owned declarations {owned}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in owned do
    let some info := env.find? name | throwError "Missing owned declaration {name}"
    unless origin name == some own && !info.isAxiom && !info.isUnsafe && !info.isPartial &&
        (Lean.Compiler.getImplementedBy? env name).isNone do
      throwError "Unaccepted owned declaration {name}"
    let axioms ← collectAxioms name
    unless axioms.size == 3 && axioms.all allowed.contains do
      throwError "Unexpected owned axiom set {name}: {axioms}"
    logInfo m!"OWNED_PASS {name} axioms={axioms}"

  for (label, roots) in #[("B2S5", #[target]), ("assembly", owned)] do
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
        if info.isUnsafe || info.isPartial then throwError "Unaccepted closure declaration {name}"
        if (Lean.Compiler.getImplementedBy? env name).isSome then
          runtimeOverrides := runtimeOverrides.push name
        if info.isAxiom then
          unless allowed.contains name do throwError "Nonstandard closure axiom {name}"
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
          unless visited.contains dependency do pending := pending.push dependency
        for expression in values.push info.type do
          for dependency in expression.getUsedConstants do
            unless visited.contains dependency do pending := pending.push dependency
    unless allowed.all axioms.contains do throwError "Unexpected closure axiom set {axioms.toList}"
    for name in #[boundary, annulus, regularity, `TauCeti.contMDiffOn_maximalIntegralCurve,
        ns ++ `exists_general_radial_source_shift,
        `Poincare4D.ActualControlledSelfTransversality.controlledSelfTransversality_raw] do
      unless visited.contains name do throwError "Missing real circuit dependency {name}"
    if visited.contains (flowNs ++ `exists_compactSupport_flow_Ck) then
      throwError "Unexpected packaged finite-order flow dependency"
    logInfo m!"INHERITED_RUNTIME_OVERRIDES {label} {runtimeOverrides}"
    logInfo m!"CLOSURE_PASS {label} roots={roots.size} constants={visited.size} axioms={axioms.toList}"
