import B2SBoundaryRank
import Lean

set_option autoImplicit false

open Lean Elab Command
open Set Metric Function
open scoped ContDiff Manifold
open Poincare4D.B2S

example : EuclideanNormalFillingInput =
    (∀ D : DiskInput E4, Nonempty (EuclideanNormalDisk D)) := rfl

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let moduleName := `B2SBoundaryRank
  let some idx := env.getModuleIdx? moduleName | throwError "Missing module {moduleName}"
  let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {moduleName}"
  let contracts : Array (Name × TSyntax `term) := #[
    (`Poincare4D.B2S.boundaryRankPerturbation, ← `(DiskInput E4 → E4 → ℂ → E4)),
    (`Poincare4D.B2S.exists_euclidean_boundary_rank_disk, ← `(
      ∀ (D : DiskInput (ℂ × ℂ)) (ε : ℝ), 0 < ε →
        ∃ (v : ℂ × ℂ) (G : ℂ → ℂ × ℂ) (U : Set ℂ),
          ‖v‖ < ε ∧
          (∀ z : ℂ, G z = D.F z + (Complex.normSq z - 1) • v) ∧
          ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ G ∧
          (∀ z : Metric.sphere (0 : ℂ) 1, G z.val = D.F z.val) ∧
          (∀ z ∈ Metric.closedBall (0 : ℂ) 1, dist (G z) (D.F z) < ε) ∧
          G '' Metric.closedBall (0 : ℂ) 1 ⊆ D.V ∧
          IsOpen U ∧ Metric.sphere (0 : ℂ) 1 ⊆ U ∧
          (∀ z ∈ U, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ, ℂ × ℂ) G z)) ∧
          G '' U ⊆ D.V \ D.A))]
  let binderInfos := fun (type : Expr) => Id.run do
    let mut type := type
    let mut infos : Array BinderInfo := #[]
    while let .forallE _ _ body info := type.consumeMData do
      infos := infos.push info
      type := body
    return infos
  for (name, syntaxType) in contracts do
    unless (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected declaration origin {name}"
    let some info := env.find? name | throwError "Missing declaration {name}"
    let expected ← liftTermElabM do
      let type ← Term.elabType syntaxType
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars type
    unless info.levelParams.isEmpty && !expected.hasMVar &&
        binderInfos info.type == binderInfos expected &&
        (← liftTermElabM <| Meta.isDefEq info.type expected) do
      throwError "Exact type mismatch {name}: {info.type} vs {expected}"
    logInfo m!"EXACT_TYPE_PASS {name}"

  let roots := data.constNames
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in roots do
    unless (env.getModuleIdxFor? name).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected owned origin {name}"
    let some info := env.find? name | throwError "Missing owned constant {name}"
    if info.isAxiom || info.isUnsafe || info.isPartial ||
        (Lean.Compiler.getImplementedBy? env name).isSome then
      throwError "Unaccepted owned declaration {name}"
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Nonstandard transitive axioms for {name}: {axioms}"
    logInfo m!"OWNED_PASS {name} private={isPrivateName name} axioms={axioms}"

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
    throwError "Unexpected closure axiom set {axioms.toList}"

  let suppliers : Array (Name × Array Name × Bool) := #[
    (`B2SLocalStatements, #[`Poincare4D.B2S.DiskInput, `Poincare4D.B2S.DiskInput.smooth,
      `Poincare4D.B2S.DiskInput.boundary_immersion, `Poincare4D.B2S.DiskInput.track_in,
      `Poincare4D.B2S.DiskInput.boundary_avoids, `Poincare4D.B2S.DiskInput.closed,
      `Poincare4D.B2S.DiskInput.open_V], true),
    (`B2SDiskReparam, #[`Poincare4D.B2S.EuclideanNormalDisk,
      `Poincare4D.B2S.EuclideanNormalFillingInput], false),
    (`Mathlib.MeasureTheory.Function.Jacobian,
      #[`MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero], true),
    (`Mathlib.Analysis.SpecialFunctions.Complex.Circle, #[`Circle.exp_surjective], true),
    (`Mathlib.Topology.MetricSpace.Thickening, #[`IsCompact.exists_thickening_subset_open], true)]
  for (supplier, names, used) in suppliers do
    let some supplierIdx := env.getModuleIdx? supplier | throwError "Missing import {supplier}"
    for name in names do
      unless (env.getModuleIdxFor? name).map ModuleIdx.toNat == some supplierIdx.toNat do
        throwError "Unexpected supplier origin {name}"
      unless visited.contains name == used do
        throwError "Unexpected proof-closure use {name}"
    logInfo m!"SUPPLIER_PASS {supplier} proofDependency={used} {names}"

  logInfo m!"INHERITED_RUNTIME_OVERRIDES {runtimeOverrides}"
  logInfo m!"CLOSURE_PASS owned={roots.size} constants={visited.size} axioms={axioms.toList}"
